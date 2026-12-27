// 1_simplex_tester.cpp -- standalone tester for the Simplex theory solver (Theory.h).
// Deliberately includes NOTHING from SAT.h: tests the Simplex class completely on its own.
//
// Test file format (simplex_tests/*.test):
//   # comment until end of line
//   vars <N>                  followed by a line with N variable names (non-basic)
//   basic <name> = c*var +/- c*var ...    declares a basic var as a linear combination
//   atom <name> <var> <op> <val>          op in {<=, >=, <, >, ==, !=}
//   assert <atom> <true|false> <ok|conflict|invalid|any>
//   check <SAT|UNSAT|any>
//   expect_core_nonempty | expect_core_empty | expect_core_size <n>
//   expect_core_contains <atom> <true|false>
//   expect_val <var> <op> <val>
//   checkpoint
//   backtrack <n> <ok|fail>
//   new_solver                reset solver state, keep declarations
//
// Built-in strict verification: after every `check SAT` the returned model is checked
// against a mirror of all active bounds and the declared row equations, so a wrong
// "SAT" answer fails even if the file forgot expect_val directives.
#include "Theory.h"
#include <filesystem>
#include <fstream>
#include <sstream>
#include <iostream>
#include <algorithm>
#include <unordered_map>
#include <map>

namespace fs = std::filesystem;

enum class OpKind : uint8_t {
    Assert, Check, CoreNonEmpty, CoreEmpty, CoreSize, CoreContains,
    ExpectVal, Checkpoint, Backtrack, NewSolver
};

struct Op {
    OpKind kind;
    // assert
    AtomID      atom = 0;
    bool        assertAs = true;
    std::string expectStatus;         // ok | conflict | invalid | any
    // check
    std::string expectCheck;          // SAT | UNSAT | any
    // core expectations
    size_t coreSize = 0;
    AtomID coreAtom = 0;
    bool   coreSign = true;
    // expect_val
    VarID  valVar = 0;
    Rel    valOp = Rel::Invalid;
    Num    valNum = 0;
    // backtrack
    unsigned btLevels = 0;
    bool     btExpectOk = true;
};

struct SimplexCase {
    std::string filename;
    std::vector<std::string> varNames;                 // index = VarID
    std::vector<std::string> atomNames;                // index = AtomID
    std::vector<Op> ops;
};

// mirror of the bound state, used for strict model verification
struct BoundMirror {
    bool hasL = false, hasU = false;
    Num lo = 0, hi = 0;
};

static std::string csvEscape(const std::string& s) {
    if (s.find_first_of(",\"\n\r") == std::string::npos) return s;
    std::string escaped = "\"";
    for (char ch : s) { if (ch == '"') escaped += "\"\""; else escaped += ch; }
    return escaped + "\"";
}

static bool nextCleanLine(std::ifstream& in, std::string& outLine, size_t& lineNum) {
    while (std::getline(in, outLine)) {
        lineNum++;
        size_t hashPos = outLine.find('#');
        if (hashPos != std::string::npos) outLine = outLine.substr(0, hashPos);
        std::istringstream iss(outLine);
        std::string firstTok;
        if (iss >> firstTok) return true;
    }
    return false;
}

static bool parseRel(const std::string& s, Rel& out) {
    if (s == "<=") out = Rel::LE;
    else if (s == ">=") out = Rel::GE;
    else if (s == "<")  out = Rel::LT;
    else if (s == ">")  out = Rel::GT;
    else if (s == "==") out = Rel::EQ;
    else if (s == "!=") out = Rel::NE;
    else return false;
    return true;
}

static const char* relStr(Rel op) {
    switch (op) {
        case Rel::LE: return "<="; case Rel::GE: return ">=";
        case Rel::LT: return "<";  case Rel::GT: return ">";
        case Rel::EQ: return "=="; case Rel::NE: return "!=";
        default: return "??";
    }
}

static const char* statusStr(AssertStatus st) {
    switch (st) {
        case AssertStatus::ok: return "ok";
        case AssertStatus::conflict: return "conflict";
        case AssertStatus::invalid: return "invalid";
    }
    return "??";
}

// parse an exact Num from a test-file token: integer, exact decimal, or "n/d"
static Num parseNum(const std::string& s) {
    if (s.empty()) throw std::invalid_argument("empty number");
    size_t slash = s.find('/');
    if (slash != std::string::npos) {
        long long n = std::stoll(s.substr(0, slash));
        long long d = std::stoll(s.substr(slash + 1));
        return Num(Rat(n, d));
    }
    size_t dot = s.find('.');
    if (dot == std::string::npos)
        return Num(std::stoll(s));
    // decimal -> exact rational (num/10^k)
    std::string ip = s.substr(0, dot);
    std::string fp = s.substr(dot + 1);
    bool neg = false;
    if (!ip.empty() && ip[0] == '-') { neg = true; ip = ip.substr(1); }
    else if (!ip.empty() && ip[0] == '+') { ip = ip.substr(1); }
    long long ipart = ip.empty() ? 0 : std::stoll(ip);
    if (fp.size() > 18) throw std::invalid_argument("too many decimal digits: " + s);
    long long fpart = fp.empty() ? 0 : std::stoll(fp);
    long long scale = 1;
    for (size_t i = 0; i < fp.size(); ++i) scale *= 10;
    long long num = ipart * scale + fpart;
    if (neg) num = -num;
    return Num(Rat(num, scale));
}

static bool parseTestFile(const fs::path& filepath, SimplexCase& tc, std::string& err) {
    std::ifstream in(filepath);
    if (!in.is_open()) { err = "Could not open file"; return false; }

    tc.filename = filepath.filename().string();
    varList.clear();
    atomList.clear();

    std::unordered_map<std::string, VarID> varMap;
    std::unordered_map<std::string, AtomID> atomMap;

    std::string line;
    size_t lineNum = 0;
    bool varsDeclared = false;

    while (nextCleanLine(in, line, lineNum)) {
        std::istringstream iss(line);
        std::string kw;
        iss >> kw;

        auto fail = [&](const std::string& msg) { err = "Line " + std::to_string(lineNum) + ": " + msg; return false; };

        if (kw == "vars") {
            if (varsDeclared) return fail("duplicate 'vars' declaration");
            size_t count = 0;
            if (!(iss >> count)) return fail("missing var count");
            std::string namesLine;
            if (!nextCleanLine(in, namesLine, lineNum)) return fail("unexpected EOF while reading var names");
            std::istringstream ns(namesLine);
            std::string name;
            while (ns >> name) {
                if (varMap.count(name)) return fail("duplicate var '" + name + "'");
                varMap[name] = (VarID)varMap.size();
                tc.varNames.push_back(name);
                varList.push_back({false, {}});
            }
            if (varMap.size() != count) return fail("expected " + std::to_string(count) + " var names, got " + std::to_string(varMap.size()));
            varsDeclared = true;

        } else if (kw == "basic") {
            if (!varsDeclared) return fail("'basic' appeared before 'vars'");
            std::string name, eq;
            if (!(iss >> name >> eq) || eq != "=") return fail("malformed 'basic <name> = ...'");
            if (varMap.count(name)) return fail("duplicate var '" + name + "'");
            std::map<VarID, Num> lc;
            std::string term;
            while (iss >> term) {
                if (term == "+" || term == "-") continue;   // separator tokens are cosmetic
                // term: [+|-]coeff*var
                size_t star = term.find('*');
                if (star == std::string::npos || star == 0 || star + 1 >= term.size())
                    return fail("malformed term '" + term + "' (expected coeff*var)");
                Num c;
                try { c = parseNum(term.substr(0, star)); }
                catch (...) { return fail("bad coefficient in term '" + term + "'"); }
                std::string vname = term.substr(star + 1);
                auto it = varMap.find(vname);
                if (it == varMap.end()) return fail("unknown var '" + vname + "' in basic definition");
                if (c == 0) return fail("zero coefficient in term '" + term + "'");
                lc[it->second] += c;
            }
            VarID id = (VarID)varMap.size();
            varMap[name] = id;
            tc.varNames.push_back(name);
            varList.push_back({true, lc});      // basic var appended after already-declared vars

        } else if (kw == "atom") {
            if (!varsDeclared) return fail("'atom' appeared before 'vars'");
            std::string name, vname, opTok, valTok;
            if (!(iss >> name >> vname >> opTok >> valTok)) return fail("malformed 'atom <name> <var> <op> <val>'");
            if (atomMap.count(name)) return fail("duplicate atom '" + name + "'");
            auto it = varMap.find(vname);
            if (it == varMap.end()) return fail("unknown var '" + vname + "'");
            Rel op;
            if (!parseRel(opTok, op)) return fail("unknown op '" + opTok + "'");
            Num val;
            try { val = parseNum(valTok); }
            catch (...) { return fail("bad number '" + valTok + "'"); }
            AtomID id = (AtomID)atomMap.size();
            atomMap[name] = id;
            tc.atomNames.push_back(name);
            atomList.push_back({it->second, op, val});

        } else if (kw == "assert") {
            std::string aname, polTok, expTok;
            if (!(iss >> aname >> polTok >> expTok)) return fail("malformed 'assert <atom> <true|false> <expect>'");
            auto it = atomMap.find(aname);
            if (it == atomMap.end()) return fail("unknown atom '" + aname + "'");
            if (polTok != "true" && polTok != "false") return fail("assert polarity must be true|false");
            if (expTok != "ok" && expTok != "conflict" && expTok != "invalid" && expTok != "any")
                return fail("assert expectation must be ok|conflict|invalid|any");
            Op op; op.kind = OpKind::Assert;
            op.atom = it->second;
            op.assertAs = (polTok == "true");
            op.expectStatus = expTok;
            tc.ops.push_back(op);

        } else if (kw == "check") {
            std::string exp;
            if (!(iss >> exp) || (exp != "SAT" && exp != "UNSAT" && exp != "any")) return fail("check expectation must be SAT|UNSAT|any");
            Op op; op.kind = OpKind::Check; op.expectCheck = exp;
            tc.ops.push_back(op);

        } else if (kw == "expect_core_nonempty") {
            tc.ops.push_back({OpKind::CoreNonEmpty});
        } else if (kw == "expect_core_empty") {
            tc.ops.push_back({OpKind::CoreEmpty});
        } else if (kw == "expect_core_size") {
            size_t n;
            if (!(iss >> n)) return fail("malformed 'expect_core_size <n>'");
            Op op; op.kind = OpKind::CoreSize; op.coreSize = n;
            tc.ops.push_back(op);
        } else if (kw == "expect_core_contains") {
            std::string aname, polTok;
            if (!(iss >> aname >> polTok) || (polTok != "true" && polTok != "false"))
                return fail("malformed 'expect_core_contains <atom> <true|false>'");
            auto it = atomMap.find(aname);
            if (it == atomMap.end()) return fail("unknown atom '" + aname + "'");
            Op op; op.kind = OpKind::CoreContains;
            op.coreAtom = it->second; op.coreSign = (polTok == "true");
            tc.ops.push_back(op);
        } else if (kw == "expect_val") {
            std::string vname, opTok, valTok;
            if (!(iss >> vname >> opTok >> valTok)) return fail("malformed 'expect_val <var> <op> <val>'");
            auto it = varMap.find(vname);
            if (it == varMap.end()) return fail("unknown var '" + vname + "'");
            Rel op;
            if (!parseRel(opTok, op)) return fail("unknown op '" + opTok + "'");
            Num val;
            try { val = parseNum(valTok); }
            catch (...) { return fail("bad number '" + valTok + "'"); }
            Op o; o.kind = OpKind::ExpectVal; o.valVar = it->second; o.valOp = op; o.valNum = val;
            tc.ops.push_back(o);
        } else if (kw == "checkpoint") {
            tc.ops.push_back({OpKind::Checkpoint});
        } else if (kw == "backtrack") {
            unsigned n; std::string exp;
            if (!(iss >> n >> exp) || (exp != "ok" && exp != "fail")) return fail("malformed 'backtrack <n> <ok|fail>'");
            Op op; op.kind = OpKind::Backtrack; op.btLevels = n; op.btExpectOk = (exp == "ok");
            tc.ops.push_back(op);
        } else if (kw == "new_solver") {
            tc.ops.push_back({OpKind::NewSolver});
        } else {
            return fail("unknown keyword '" + kw + "'");
        }
    }

    if (!varsDeclared) { err = "Missing 'vars <N>' declaration"; return false; }
    return true;
}

// ---- execution with strict built-in verification ----------------------------

static bool valSatisfies(Num v, Rel op, Num b) {
    switch (op) {
        case Rel::LE: return v <= b;
        case Rel::GE: return v >= b;
        case Rel::LT: return v < b;
        case Rel::GT: return v > b;
        case Rel::EQ: return v == b;
        default: return false;
    }
}

static Rel negateRel(Rel op) {
    switch (op) {
        case Rel::EQ: return Rel::NE; case Rel::NE: return Rel::EQ;
        case Rel::LT: return Rel::GE; case Rel::GE: return Rel::LT;
        case Rel::LE: return Rel::GT; case Rel::GT: return Rel::LE;
        default: return Rel::Invalid;
    }
}

// recompute every declared var's value from the declared system; free vars come from
// freeVals, basic vars are evaluated from their rows (deps always precede basics)
static void evalDeclared(const std::vector<Num>& freeVals, std::vector<Num>& out) {
    out.assign(varList.size(), 0);
    for (size_t i = 0; i < varList.size(); ++i) {
        if (!varList[i].isBasic) { out[i] = freeVals[i]; continue; }
        Num s = 0;
        for (auto& [d, c] : varList[i].lc) s += c * out[d];
        out[i] = s;
    }
}

static bool runCase(const SimplexCase& tc, std::string& failWhy) {
    Simplex sx;
    std::vector<BoundMirror> mirror(varList.size());
    std::vector<std::vector<BoundMirror>> snapshots;
    bool sawConflictSinceCheckpoint = false;

    for (const Op& op : tc.ops) {
        switch (op.kind) {
        case OpKind::Assert: {
            AssertStatus st = sx.assertAtom(op.atom, op.assertAs);
            if (op.expectStatus != "any" && std::string(statusStr(st)) != op.expectStatus) {
                failWhy = "assert " + tc.atomNames[op.atom] + " " + (op.assertAs ? "true" : "false") +
                          ": expected " + op.expectStatus + ", got " + statusStr(st);
                return false;
            }
            // update mirror exactly like tightenBound does (also on conflict)
            const Atom& a = atomList[op.atom];
            Rel eff = op.assertAs ? a.op : negateRel(a.op);
            BoundMirror& m = mirror[a.varID];
            if (eff == Rel::LE || eff == Rel::LT) {
                Num v = (eff == Rel::LT) ? a.val - EPS : a.val;
                if (!(m.hasU && v >= m.hi)) { m.hasU = true; m.hi = v; }
            } else if (eff == Rel::GE || eff == Rel::GT) {
                Num v = (eff == Rel::GT) ? a.val + EPS : a.val;
                if (!(m.hasL && v <= m.lo)) { m.hasL = true; m.lo = v; }
            } else if (eff == Rel::EQ) {
                if (!(m.hasU && a.val >= m.hi)) { m.hasU = true; m.hi = a.val; }
                if (!(m.hasL && a.val <= m.lo)) { m.hasL = true; m.lo = a.val; }
            } // eff == NE: no bound change (true split is the top layer's job)
            if (st == AssertStatus::conflict) sawConflictSinceCheckpoint = true;
            break;
        }
        case OpKind::Check: {
            bool sat = sx.check();
            std::string got = sat ? "SAT" : "UNSAT";
            if (op.expectCheck != "any" && got != op.expectCheck) {
                failWhy = "check: expected " + op.expectCheck + ", got " + got;
                return false;
            }
            if (sat && !sawConflictSinceCheckpoint) {
                // strict built-in model verification against the mirror + row equations
                std::vector<Num> vals = sx.getVals();
                for (size_t v = 0; v < mirror.size(); ++v) {
                    if (mirror[v].hasU && vals[v] > mirror[v].hi) {
                        failWhy = "model violates upper bound of " + tc.varNames[v] + " (" +
                                  vals[v].str() + " > " + mirror[v].hi.str() + ")";
                        return false;
                    }
                    if (mirror[v].hasL && vals[v] < mirror[v].lo) {
                        failWhy = "model violates lower bound of " + tc.varNames[v] + " (" +
                                  vals[v].str() + " < " + mirror[v].lo.str() + ")";
                        return false;
                    }
                }
                std::vector<Num> chk;
                evalDeclared(vals, chk);
                for (size_t v = 0; v < varList.size(); ++v) {
                    if (varList[v].isBasic && chk[v] != vals[v]) {
                        failWhy = "model value of " + tc.varNames[v] + " inconsistent with its row (" +
                                  vals[v].str() + " vs " + chk[v].str() + ")";
                        return false;
                    }
                }
            }
            break;
        }
        case OpKind::CoreNonEmpty:
            if (sx.getUnsatCore().empty()) { failWhy = "expected non-empty UNSAT core"; return false; }
            break;
        case OpKind::CoreEmpty:
            if (!sx.getUnsatCore().empty()) { failWhy = "expected empty UNSAT core"; return false; }
            break;
        case OpKind::CoreSize:
            if (sx.getUnsatCore().size() != op.coreSize) {
                failWhy = "expected core size " + std::to_string(op.coreSize) + ", got " +
                          std::to_string(sx.getUnsatCore().size());
                return false;
            }
            break;
        case OpKind::CoreContains: {
            bool found = false;
            for (auto& [sign, atom] : sx.getUnsatCore())
                if (atom == op.coreAtom && sign == op.coreSign) found = true;
            if (!found) {
                failWhy = "core does not contain (" + tc.atomNames[op.coreAtom] + "," +
                          (op.coreSign ? "true" : "false") + ")";
                return false;
            }
            break;
        }
        case OpKind::ExpectVal: {
            std::vector<Num> vals = sx.getVals();
            if (!valSatisfies(vals[op.valVar], op.valOp, op.valNum)) {
                failWhy = "expect_val " + tc.varNames[op.valVar] + " " + relStr(op.valOp) + " " +
                          op.valNum.str() + " failed (model = " + vals[op.valVar].str() + ")";
                return false;
            }
            break;
        }
        case OpKind::Checkpoint:
            sx.saveCheckpoint();
            snapshots.push_back(mirror);
            sawConflictSinceCheckpoint = false;
            break;
        case OpKind::Backtrack: {
            bool ok = sx.backtrack(op.btLevels);
            if (ok != op.btExpectOk) {
                failWhy = std::string("backtrack ") + (op.btExpectOk ? "expected ok" : "expected fail") +
                          ", got " + (ok ? "ok" : "fail");
                return false;
            }
            if (ok) {
                size_t keep = snapshots.size() >= op.btLevels ? snapshots.size() - op.btLevels : 0;
                if (keep < snapshots.size()) { mirror = snapshots[keep]; snapshots.resize(keep); }
                sawConflictSinceCheckpoint = false;
            }
            break;
        }
        case OpKind::NewSolver:
            sx = Simplex();
            mirror.assign(varList.size(), {});
            snapshots.clear();
            sawConflictSinceCheckpoint = false;
            break;
        }
    }
    return true;
}

int main() {
    const fs::path testDir = "simplex_tests";
    const std::string outputTxtName = "_test_outputs.txt";
    const std::string outputCsvName = "_test_results.csv";

    if (!fs::exists(testDir) || !fs::is_directory(testDir)) {
        std::cerr << "Error: directory '" << testDir.string() << "' not found.\n";
        return 1;
    }

    const fs::path outputTxtPath = testDir / outputTxtName;
    const fs::path outputCsvPath = testDir / outputCsvName;

    std::vector<fs::path> testFiles;
    for (const auto& entry : fs::directory_iterator(testDir)) {
        if (!entry.is_regular_file()) continue;
        std::string name = entry.path().filename().string();
        if (name == outputTxtName || name == outputCsvName) continue;
        testFiles.push_back(entry.path());
    }
    std::sort(testFiles.begin(), testFiles.end());

    if (testFiles.empty()) {
        std::cout << "No test files found in " << testDir.string() << ".\n";
        return 0;
    }

    std::ofstream outTxt(outputTxtPath, std::ios::trunc);
    std::ofstream outCsv(outputCsvPath, std::ios::trunc);
    if (!outTxt.is_open() || !outCsv.is_open()) {
        std::cerr << "Error: could not open output files in '" << testDir.string() << "'.\n";
        return 1;
    }

    outCsv << "test_file,expected,actual,status,details\n";

    int passed = 0, failed = 0;

    for (const auto& filepath : testFiles) {
        std::string fname = filepath.filename().string();
        SimplexCase tc;
        std::string err;

        if (!parseTestFile(filepath, tc, err)) {
            std::cout << "[PARSE ERROR] " << fname << " -> " << err << "\n";
            outTxt << "=== " << fname << " ===\nStatus:   PARSE_ERROR\nError:    " << err << "\n\n";
            outCsv << csvEscape(fname) << ",,," << "PARSE_ERROR" << "," << csvEscape(err) << "\n";
            failed++;
            continue;
        }

        std::string failWhy;
        bool ok = runCase(tc, failWhy);
        if (ok) {
            std::cout << "[PASS] " << fname << "\n";
            passed++;
        } else {
            std::cout << "[FAIL] " << fname << " | " << failWhy << "\n";
            failed++;
        }
        outTxt << "=== " << fname << " ===\nStatus: " << (ok ? "PASS" : "FAIL")
               << (ok ? "" : " | " + failWhy) << "\n\n";
        outCsv << csvEscape(fname) << ",,,"
               << csvEscape(ok ? "PASS" : "FAIL") << "," << csvEscape(ok ? "" : failWhy) << "\n";
    }

    std::string summary = "Summary: " + std::to_string(passed) + " passed, " +
                          std::to_string(failed) + " failed (" + std::to_string(testFiles.size()) + " total)";
    std::cout << "\n" << summary << "\n";
    std::cout << "Saved outputs to " << outputTxtPath.string() << " and " << outputCsvPath.string() << "\n";
    outTxt << summary << "\n";

    return failed == 0 ? 0 : 1;
}
