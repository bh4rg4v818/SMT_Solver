// ============================================================================
// tester.cpp — z3 cross-checker for ./smt_solver (built from main.cpp)
//
// For every fullsmt *.test testcase the tester:
//   1. runs OUR solver on the .test file                 -> ours verdict
//   2. emits a semantically identical .smt2 file
//        var v        -> (declare-fun v () Real)
//        basic b expr -> (assert (= b <expr>))
//        atom a v >= c-> (declare-fun a () Bool) + (assert (= a (>= v c)))
//        atom b       -> (declare-fun b () Bool)              [pure boolean]
//        clause lits  -> (assert (or ...))
//      and runs z3 on it                                -> z3 verdict
//   3. compares the two verdicts on the exact same testcase
//
// Output/log format (old tooling style, extended with the z3 column):
//   [1/12] MATCH   expected=UNKNOWN ours=SAT    z3=SAT    (3.5 ms / z3 12.4 ms) 01_sample.test
//   ...
//   Done: match=12 mismatch=0 timeout=0 skip=0 error=0
//   Results written to z3_compare.csv
// CSV columns: file,expected,ours,z3,ours_ms,z3_ms,status
//
// The tester only does string I/O + two process spawns per testcase, so the
// wall time is dominated by the two solvers, not by the tester.
//
// Build:  g++ -std=c++17 -Wall -Wextra -O2 tester.cpp -o tester
// Run:    ./tester <dir-or-file>... [--solver ./smt_solver] [--z3 z3]
//                [--timeout 5] [--csv z3_compare.csv] [--limit 0]
// ============================================================================

#include <algorithm>
#include <cctype>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <functional>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <sys/wait.h>
#include <unistd.h>
#include <unordered_map>
#include <vector>

namespace fs = std::filesystem;

// ---------------------------------------------------------------------------
// .test mini-parser (mirrors main.cpp's grammar closely enough to emit an
// equivalent .smt2; numbers are kept as verbatim tokens — no float parsing)
// ---------------------------------------------------------------------------

struct Term { std::string coeff; std::string var; };          // coeff token, "1" allowed
struct Atom {
    std::string name, var, op, val;
    bool isBool = false;                                      // 'atom X' with no equation
};
struct Parsed {
    std::vector<std::string> vars;                            // in declaration order
    std::unordered_map<std::string, bool> haveVar;
    std::vector<std::pair<std::string, std::vector<Term>>> basics;
    std::vector<Atom> atoms;
    std::unordered_map<std::string, int> atomIdx;             // name -> atoms[]
    std::vector<std::vector<std::pair<bool, int>>> clauses;   // (negated, atom idx)
    std::string expect = "UNKNOWN";
};

std::string trim(const std::string& s) {
    size_t b = s.find_first_not_of(" \t\r\n");
    if (b == std::string::npos) return "";
    size_t e = s.find_last_not_of(" \t\r\n");
    return s.substr(b, e - b + 1);
}

std::string stripComment(const std::string& line) {
    size_t cut = line.find("//");
    size_t hash = line.find('#');
    if (hash != std::string::npos && (cut == std::string::npos || hash < cut)) cut = hash;
    return trim(cut == std::string::npos ? line : line.substr(0, cut));
}

bool isRel(const std::string& s) {
    return s == "<=" || s == "<" || s == ">=" || s == ">" ||
           s == "="  || s == "==" || s == "!=";
}

struct ParseErr : std::runtime_error {
    ParseErr(int ln, const std::string& m)
        : std::runtime_error("line " + std::to_string(ln) + ": " + m) {}
};

// splits the right-hand side of a 'basic' line into (coeff-token, var) terms
std::vector<Term> parseTerms(const std::string& expr, int ln,
                             const std::function<void(const std::string&)>& addVar) {
    std::vector<Term> out;
    size_t i = 0, n = expr.size();
    if (i < n && expr[i] == '=') ++i;                         // tolerate 'name = expr'
    while (true) {
        while (i < n && std::isspace((unsigned char)expr[i])) ++i;
        if (i >= n) break;
        bool neg = false;
        while (i < n && (expr[i] == '+' || expr[i] == '-' || std::isspace((unsigned char)expr[i]))) {
            if (expr[i] == '-') neg = !neg;
            ++i;
        }
        while (i < n && std::isspace((unsigned char)expr[i])) ++i;
        if (i >= n) throw ParseErr(ln, "dangling '+'/'-' in basic expression");
        std::string coeff = "1";
        if (std::isdigit((unsigned char)expr[i]) || expr[i] == '.') {
            size_t s = i;
            while (i < n && (std::isdigit((unsigned char)expr[i]) ||
                             expr[i] == '.' || expr[i] == '/')) ++i;
            coeff = expr.substr(s, i - s);
            while (i < n && std::isspace((unsigned char)expr[i])) ++i;
            if (i >= n || expr[i] != '*')
                throw ParseErr(ln, "coefficient '" + coeff + "' must be followed by '*<var>'");
            ++i;
            while (i < n && std::isspace((unsigned char)expr[i])) ++i;
        }
        if (i >= n || !(std::isalpha((unsigned char)expr[i]) || expr[i] == '_'))
            throw ParseErr(ln, "expected a variable name in basic expression");
        size_t ns = i;
        while (i < n && (std::isalnum((unsigned char)expr[i]) || expr[i] == '_')) ++i;
        std::string dep = expr.substr(ns, i - ns);
        if (neg) coeff = (coeff[0] == '-') ? coeff.substr(1) : "-" + coeff;
        addVar(dep);
        out.push_back({coeff, dep});
    }
    if (out.empty()) throw ParseErr(ln, "basic variable has no terms");
    return out;
}

Parsed parseTest(const fs::path& path) {
    std::ifstream in(path);
    if (!in) throw std::runtime_error("could not open file");
    Parsed p;
    auto addVar = [&](const std::string& n) {
        if (!p.haveVar[n]) { p.haveVar[n] = true; p.vars.push_back(n); }
    };
    auto addAtom = [&](const Atom& a, int ln) -> int {
        auto it = p.atomIdx.find(a.name);
        if (it != p.atomIdx.end()) {
            const Atom& old = p.atoms[it->second];
            if (old.var == a.var && old.op == a.op && old.val == a.val &&
                old.isBool == a.isBool)
                return it->second;                            // exact duplicate: ignore
            throw ParseErr(ln, "duplicate atom '" + a.name + "' with a different definition");
        }
        int id = (int)p.atoms.size();
        p.atoms.push_back(a);
        p.atomIdx[a.name] = id;
        return id;
    };

    std::string raw;
    int ln = 0;
    while (std::getline(in, raw)) {
        ++ln;
        std::string line = stripComment(raw);
        if (line.empty()) continue;
        std::istringstream iss(line);
        std::string kw;
        iss >> kw;

        if (kw == "var") {
            std::string name;
            if (!(iss >> name)) throw ParseErr(ln, "missing variable name");
            addVar(name);                                     // duplicates ignored
        } else if (kw == "basic") {
            std::string name, rest;
            if (!(iss >> name)) throw ParseErr(ln, "missing basic variable name");
            std::getline(iss, rest);
            addVar(name);
            p.basics.push_back({name, parseTerms(rest, ln, addVar)});
        } else if (kw == "atom") {
            std::vector<std::string> t;
            std::string x;
            while (iss >> x) t.push_back(x);
            Atom a;
            a.name = t[0];
            if (t.size() == 1) {
                a.isBool = true;
                a.var = a.name;
            } else if (t.size() == 3 && isRel(t[1])) {
                a.var = t[0]; a.op = t[1]; a.val = t[2];
            } else if (t.size() == 4) {
                a.var = t[1]; a.op = t[2]; a.val = t[3];
            } else {
                throw ParseErr(ln, "malformed atom line");
            }
            if (!a.isBool) {
                if (!isRel(a.op)) throw ParseErr(ln, "unknown operator '" + a.op + "'");
                addVar(a.var);                                // auto-define (format rule)
            }
            addAtom(a, ln);
        } else if (kw == "clause") {
            std::vector<std::pair<bool, int>> c;
            std::string tok;
            while (iss >> tok) {
                bool neg = false;
                if (tok[0] == '!') { neg = true; tok = tok.substr(1); }
                if (tok.empty()) throw ParseErr(ln, "missing atom name after '!'");
                auto it = p.atomIdx.find(tok);
                int id;
                if (it != p.atomIdx.end()) id = it->second;
                else {
                    Atom a;                                   // unknown name: fresh boolean atom
                    a.name = tok; a.isBool = true; a.var = tok;
                    id = addAtom(a, ln);
                }
                c.push_back({neg, id});
            }
            p.clauses.push_back(std::move(c));
        } else if (kw == "expect") {
            std::string e;
            if (!(iss >> e) || (e != "SAT" && e != "UNSAT"))
                throw ParseErr(ln, "expected 'expect SAT' or 'expect UNSAT'");
            p.expect = e;
        } else {
            throw ParseErr(ln, "unknown keyword '" + kw + "'");
        }
    }
    return p;
}

// ---------------------------------------------------------------------------
// .smt2 emission — semantically identical to the .test file
// ---------------------------------------------------------------------------

std::string valLiteral(const std::string& tok) {              // "3/2" -> "(/ 3 2)"
    size_t slash = tok.find('/');
    if (slash == std::string::npos) return tok;
    return "(/ " + tok.substr(0, slash) + " " + tok.substr(slash + 1) + ")";
}

std::string termExpr(const Term& t) {
    if (t.coeff == "1")  return t.var;
    if (t.coeff == "-1") return "(- " + t.var + ")";
    if (t.coeff.find('/') != std::string::npos) {
        size_t slash = t.coeff.find('/');
        std::string num = t.coeff.substr(0, slash), den = t.coeff.substr(slash + 1);
        return "(* (/ " + num + " " + den + ") " + t.var + ")";
    }
    return "(* " + t.coeff + " " + t.var + ")";
}

std::string sumExpr(const std::vector<Term>& ts) {
    if (ts.size() == 1) return termExpr(ts[0]);
    std::string s = "(+";
    for (const auto& t : ts) { s += " "; s += termExpr(t); }
    s += ")";
    return s;
}

std::string toSmt2(const Parsed& p) {
    std::ostringstream o;
    for (const auto& v : p.vars) o << "(declare-fun " << v << " () Real)\n";
    for (size_t i = 0; i < p.atoms.size(); ++i)
        o << "(declare-fun a!" << i << " () Bool)\n";

    for (const auto& [name, terms] : p.basics)
        o << "(assert (= " << name << " " << sumExpr(terms) << "))\n";

    for (size_t i = 0; i < p.atoms.size(); ++i) {
        const Atom& a = p.atoms[i];
        if (a.isBool) continue;
        std::string op = (a.op == "==") ? "=" : a.op;
        std::string rel = (a.op == "!=") ? "(distinct " + a.var + " " + valLiteral(a.val) + ")"
                                         : "(" + op + " " + a.var + " " + valLiteral(a.val) + ")";
        o << "(assert (= a!" << i << " " << rel << "))\n";
    }

    for (const auto& c : p.clauses) {
        if (c.empty()) { o << "(assert false)\n"; continue; }
        auto lit = [&](const std::pair<bool, int>& l) {
            std::string s = "a!" + std::to_string(l.second);
            return l.first ? "(not " + s + ")" : s;
        };
        if (c.size() == 1) o << "(assert " << lit(c[0]) << ")\n";
        else {
            o << "(assert (or";
            for (const auto& l : c) o << " " << lit(l);
            o << "))\n";
        }
    }
    o << "(check-sat)\n(exit)\n";
    return o.str();
}

// ---------------------------------------------------------------------------
// process plumbing
// ---------------------------------------------------------------------------

struct RunRes { int code = -1; std::string out; double ms = 0; };

RunRes runCmd(const std::string& cmd) {
    RunRes r;
    auto t0 = std::chrono::steady_clock::now();
    FILE* p = popen(cmd.c_str(), "r");
    if (!p) { r.code = -1; return r; }
    char buf[4096];
    size_t n;
    while ((n = fread(buf, 1, sizeof buf, p)) > 0) r.out.append(buf, n);
    int status = pclose(p);
    r.ms = std::chrono::duration<double, std::milli>(
               std::chrono::steady_clock::now() - t0).count();
    if (WIFEXITED(status)) r.code = WEXITSTATUS(status);
    return r;
}

std::string oursVerdict(const std::string& out) {             // bare SAT/UNSAT line
    std::istringstream iss(out);
    std::string l;
    while (std::getline(iss, l)) {
        l = trim(l);
        if (l == "SAT" || l == "UNSAT") return l;
    }
    return "";
}

std::string z3Verdict(const std::string& out) {               // first line: sat/unsat/...
    std::istringstream iss(out);
    std::string l;
    while (std::getline(iss, l)) {
        l = trim(l);
        if (!l.empty()) {
            if (l == "sat") return "SAT";
            if (l == "unsat") return "UNSAT";
            if (l == "unknown") return "UNKNOWN";
            return "ERROR";                                   // (error ...) etc.
        }
    }
    return "";
}

std::string csvEscape(const std::string& s) {
    if (s.find_first_of(",\"\n\r") == std::string::npos) return s;
    std::string e = "\"";
    for (char c : s) { if (c == '"') e += "\"\""; else e += c; }
    return e + "\"";
}

// ---------------------------------------------------------------------------
// driver
// ---------------------------------------------------------------------------

int main(int argc, char** argv) {
    std::string solver = "./smt_solver", z3 = "z3", csvPath = "z3_compare.csv";
    double timeoutSec = 5.0;
    long long limit = 0;
    std::vector<fs::path> files;

    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        auto need = [&](const char* what) -> const char* {
            if (i + 1 >= argc) {
                std::cerr << "error: " << what << " needs a value\n";
                exit(1);
            }
            return argv[++i];
        };
        if (a == "--solver") solver = need("--solver");
        else if (a == "--z3") z3 = need("--z3");
        else if (a == "--timeout") timeoutSec = std::atof(need("--timeout"));
        else if (a == "--csv") csvPath = need("--csv");
        else if (a == "--limit") limit = std::atoll(need("--limit"));
        else {
            fs::path p = argv[i];
            if (fs::is_directory(p)) {
                std::vector<fs::path> batch;
                for (const auto& e : fs::directory_iterator(p))
                    if (e.is_regular_file() && e.path().extension() == ".test")
                        batch.push_back(e.path());
                std::sort(batch.begin(), batch.end());
                files.insert(files.end(), batch.begin(), batch.end());
            } else if (p.extension() == ".test") {
                files.push_back(p);
            } else {
                std::cerr << "[WARN] ignoring " << p << " (not a .test file)\n";
            }
        }
    }
    if (limit > 0 && (long long)files.size() > limit) files.resize(limit);
    if (files.empty()) {
        std::cerr << "usage: tester <dir-or-file.test>... [--solver ./smt_solver] "
                     "[--z3 z3] [--timeout 5] [--csv z3_compare.csv] [--limit 0]\n";
        return 1;
    }

    std::ofstream csv(csvPath);
    if (!csv) { std::cerr << "error: cannot write " << csvPath << "\n"; return 1; }
    csv << "file,expected,ours,z3,ours_ms,z3_ms,status\n";

    long long match = 0, mismatch = 0, timeouts = 0, skips = 0, errors = 0;
    const size_t n = files.size();
    size_t idx = 0;
    fs::path tmpSmt2 = fs::temp_directory_path() / ("tester_z3_" +
                       std::to_string(getpid()) + ".smt2");

    for (const auto& f : files) {
        ++idx;
        const std::string name = f.filename().string();

        Parsed parsed;
        try {
            parsed = parseTest(f);
        } catch (const std::exception& e) {
            ++skips;
            std::cout << "[" << idx << "/" << n << "] SKIP     expected=-       "
                      << "ours=SKIP    z3=-        (0.0 ms / z3 0.0 ms) " << name << "\n";
            csv << csvEscape(f.string()) << ",UNKNOWN,SKIP,,0,0,"
                << csvEscape(e.what()) << "\n";
            continue;
        }

        // 1) our solver on the .test file
        std::ostringstream oursCmd;
        oursCmd << "timeout " << timeoutSec << " " << solver << " " << f << " 2>&1";
        RunRes ours = runCmd(oursCmd.str());
        std::string vo = (ours.code == 124) ? "TIMEOUT" : oursVerdict(ours.out);
        if (ours.code != 124 && vo.empty()) vo = "ERROR";

        // 2) z3 on the equivalent .smt2
        std::string vz = "SKIP";
        double zms = 0;
        if (vo != "ERROR") {
            std::ofstream out(tmpSmt2);
            out << toSmt2(parsed);
            out.close();
            std::ostringstream zCmd;
            zCmd << "timeout " << timeoutSec << " " << z3 << " -T:" << (int)timeoutSec
                 << " -smt2 " << tmpSmt2 << " 2>&1";
            RunRes zr = runCmd(zCmd.str());
            zms = zr.ms;
            vz = (zr.code == 124) ? "TIMEOUT" : z3Verdict(zr.out);
        }

        std::string status;
        if (vo == "ERROR") { ++errors; status = "ERROR"; }
        else if (vo == "TIMEOUT" || vz == "TIMEOUT") { ++timeouts; status = "TIMEOUT"; }
        else if (vo == vz) { ++match; status = "MATCH"; }
        else { ++mismatch; status = "MISMATCH"; }

        std::cout << "[" << idx << "/" << n << "] " << std::left << std::setw(8)
                  << status << " expected=" << std::setw(7) << parsed.expect
                  << " ours=" << std::setw(7) << vo << " z3=" << std::setw(7) << vz
                  << " (" << std::fixed << std::setprecision(1) << ours.ms
                  << " ms / z3 " << zms << " ms) " << name << "\n";
        csv << csvEscape(f.string()) << "," << parsed.expect << "," << vo << ","
            << vz << "," << (long long)ours.ms << "," << (long long)zms << ","
            << status << "\n";
    }
    fs::remove(tmpSmt2);

    std::cout << "\nDone: match=" << match << " mismatch=" << mismatch
              << " timeout=" << timeouts << " skip=" << skips
              << " error=" << errors << "\n";
    std::cout << "Results written to " << csvPath << "\n";
    return mismatch ? 1 : 0;
}
