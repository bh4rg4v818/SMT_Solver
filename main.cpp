// main.cpp — full SMT solver (CDCL(T)) for the repo's "fullsmt" *.test format.
//
// Parses a *.test file into the shared structures from atom.h (varList /
// atomList / clauseList) and orchestrates the two solver layers:
//
//   * CDCL    (SAT.h)    -- decisions, watched-literal propagation, 1-UIP learning
//   * Simplex (Theory.h) -- QF_LRA theory: bound assertions, pivoting, check()
//
// Architecture (lazy CDCL(T), one theory checkpoint per decision level):
//   1. every literal the CDCL puts on its trail is asserted into the Simplex;
//      `ok` continues, `conflict` yields an UNSAT core;
//   2. a theory core is turned into a learned clause and both solvers
//      backjump in lockstep (theory checkpoints mirror decision levels);
//   3. CDCL conflicts are analyzed with 1-UIP as usual;
//   4. when every atom is assigned and propagation is clean, Simplex::check()
//      gives the final verdict: SAT prints an exact rational model (strict
//      bounds appear as +/- eps offsets), UNSAT keeps the search going.
//
// Input format (one directive per line, '//' or '#' starts a comment):
//   var <name>                     input (non-basic) variable; duplicates ignored
//   basic <name> <expr>            basic variable, e.g.  basic b1 v1+c2
//                                  (variables appearing in <expr> that were
//                                  never declared are defined automatically)
//   atom <name> <op> <val>         theory atom constraining the variable of the
//                                  same name; op in <= >= < > = != ; values are
//                                  exact (integers, decimals, n/d fractions)
//   atom <name> <var> <op> <val>   long form with an explicit variable
//   atom <name>                    pure boolean atom (true/false only)
//   clause [!]<atom> ...           CNF clause over atom names (unknown names
//                                  become fresh boolean atoms)
//   expect SAT|UNSAT               optional expected verdict
// 'x != c' atoms are lowered at parse time into fresh (x<c) / (x>c) atoms plus
// a boolean definition atom, so the Simplex only ever sees plain bounds.
//
// Build:  g++ -std=c++17 -Wall -Wextra -O2 main.cpp -o smt_solver
// Run:    ./smt_solver file.test [more.test | aDirectory] ...

#include <algorithm>
#include <cctype>
#include <filesystem>
#include <fstream>
#include <functional>
#include <iostream>
#include <limits>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

#include "SAT.h"
#include "Theory.h"

namespace fs = std::filesystem;

namespace {

constexpr long long kMaxConflicts = 10000000;   // per-file search budget
constexpr VarID kNoVar = std::numeric_limits<VarID>::max();

// ---------------------------------------------------------------------------
// small string / parse helpers
// ---------------------------------------------------------------------------

std::runtime_error err(int lineNum, const std::string& msg) {
    return std::runtime_error("line " + std::to_string(lineNum) + ": " + msg);
}

std::string trim(const std::string& s) {
    const char* ws = " \t\r\n";
    size_t b = s.find_first_not_of(ws);
    if (b == std::string::npos) return "";
    size_t e = s.find_last_not_of(ws);
    return s.substr(b, e - b + 1);
}

// '//' and '#' both start comments (this format uses //, the repo testers use #)
std::string stripComment(const std::string& line) {
    size_t cut = line.find("//");
    size_t hash = line.find('#');
    if (hash != std::string::npos && (cut == std::string::npos || hash < cut)) cut = hash;
    return trim(cut == std::string::npos ? line : line.substr(0, cut));
}

bool isRelToken(const std::string& s) {
    return s == "<=" || s == "<" || s == ">=" || s == ">" ||
           s == "="  || s == "==" || s == "!=";
}

Rel parseRel(const std::string& op, int lineNum) {
    if (op == "<=") return Rel::LE;
    if (op == "<")  return Rel::LT;
    if (op == ">=") return Rel::GE;
    if (op == ">")  return Rel::GT;
    if (op == "=" || op == "==") return Rel::EQ;
    if (op == "!=") return Rel::NE;
    throw err(lineNum, "unknown relational operator '" + op + "' (expected <= >= < > = !=)");
}

// exact number: integer | decimal | n/d fraction
Num parseNumExact(const std::string& s, int lineNum) {
    try {
        size_t slash = s.find('/');
        if (slash != std::string::npos)
            return Num(Rat(std::stoll(s.substr(0, slash)), std::stoll(s.substr(slash + 1))));
        size_t dot = s.find('.');
        if (dot == std::string::npos) return Num(std::stoll(s));
        std::string ip = s.substr(0, dot), fp = s.substr(dot + 1);
        bool neg = false;
        if (!ip.empty() && ip[0] == '-') { neg = true; ip = ip.substr(1); }
        if (fp.size() > 15) throw std::runtime_error("too many decimal digits");
        long long ipart = ip.empty() ? 0 : std::stoll(ip);
        long long fpart = fp.empty() ? 0 : std::stoll(fp);
        long long scale = 1;
        for (size_t i = 0; i < fp.size(); ++i) scale *= 10;
        long long num = ipart * scale + fpart;
        if (neg) num = -num;
        return Num(Rat(num, scale));
    } catch (const std::exception& e) {
        throw err(lineNum, "bad number '" + s + "' (" + e.what() + ")");
    }
}

std::string formatCore(const std::vector<std::pair<bool, AtomID>>& core,
                       const std::vector<std::string>& atomNames) {
    std::ostringstream oss;
    oss << '[';
    for (size_t i = 0; i < core.size(); ++i) {
        if (i) oss << ", ";
        AtomID id = core[i].second;
        oss << '(' << (id < atomNames.size() ? atomNames[id] : "atom#" + std::to_string(id))
            << ',' << (core[i].first ? "true" : "false") << ')';
    }
    oss << ']';
    return oss.str();
}

// ---------------------------------------------------------------------------
// the *.test parser
// ---------------------------------------------------------------------------

struct ParsedFile {
    std::vector<std::string> varNames;    // parallel to varList (incl. hidden dummy)
    std::vector<std::string> atomNames;   // parallel to atomList (incl. lowered != helpers)
    VarID boolVar = kNoVar;               // hidden var backing pure boolean atoms
    bool hasExpect = false;
    bool expectSat = false;
};

// Parses the right-hand side of a 'basic' line into lc. Accepts both
//   basic b1 v1+c2             (compact, +/- separated)
//   basic s1 = -1*x 2*y        (repo tester style: whitespace-separated terms)
// where a term is [+|-] [number '*'] name.
void parseBasicExpr(const std::string& expr, int lineNum, const std::string& selfName,
                    std::map<VarID, Num>& lc,
                    const std::function<VarID(const std::string&)>& getOrCreateVar) {
    size_t i = 0, n = expr.size();
    if (i < n && expr[i] == '=') ++i;                       // tolerate 'name = expr'
    bool sawTerm = false;
    while (true) {
        while (i < n && std::isspace(static_cast<unsigned char>(expr[i]))) ++i;
        if (i >= n) break;
        bool neg = false;
        while (i < n && (expr[i] == '+' || expr[i] == '-')) {
            if (expr[i] == '-') neg = !neg;
            ++i;
        }
        while (i < n && std::isspace(static_cast<unsigned char>(expr[i]))) ++i;
        if (i >= n) throw err(lineNum, "dangling '+'/'-' in basic expression");
        Num coeff(Rat(1));
        if (std::isdigit(static_cast<unsigned char>(expr[i])) || expr[i] == '.') {
            size_t start = i;
            while (i < n && (std::isdigit(static_cast<unsigned char>(expr[i])) ||
                             expr[i] == '.' || expr[i] == '/'))
                ++i;
            coeff = parseNumExact(expr.substr(start, i - start), lineNum);
            while (i < n && std::isspace(static_cast<unsigned char>(expr[i]))) ++i;
            if (i >= n || expr[i] != '*')
                throw err(lineNum, "coefficient '" + expr.substr(start, i - start) +
                                   "' must be followed by '*<var>'");
            ++i;
            while (i < n && std::isspace(static_cast<unsigned char>(expr[i]))) ++i;
        }
        if (i >= n || !(std::isalpha(static_cast<unsigned char>(expr[i])) || expr[i] == '_'))
            throw err(lineNum, "expected a variable name in basic expression");
        size_t nameStart = i;
        while (i < n && (std::isalnum(static_cast<unsigned char>(expr[i])) || expr[i] == '_')) ++i;
        std::string dep = expr.substr(nameStart, i - nameStart);
        if (dep == selfName)
            throw err(lineNum, "basic variable '" + selfName + "' cannot reference itself");
        VarID depId = getOrCreateVar(dep);                  // undefined -> auto-declare
        lc[depId] += neg ? Num(Rat(-1)) * coeff : coeff;
        sawTerm = true;
    }
    if (!sawTerm) throw err(lineNum, "basic variable '" + selfName + "' has no terms");
}

ParsedFile parseFullSmt(const fs::path& path) {
    std::ifstream in(path);
    if (!in.is_open()) throw std::runtime_error("could not open file");

    varList.clear();
    atomList.clear();
    clauseList.clear();

    ParsedFile out;
    std::unordered_map<std::string, VarID> varIds;
    std::unordered_map<std::string, AtomID> atomIds;
    std::unordered_map<std::string, std::pair<VarID, Num>> neDefs;

    auto declareInputVar = [&](const std::string& name) -> VarID {
        VarID id = static_cast<VarID>(varList.size());
        varList.push_back({false, {}});
        varIds[name] = id;
        out.varNames.push_back(name);
        return id;
    };

    // undefined variables are declared on the spot (format rule)
    auto getOrCreateVar = [&](const std::string& name) -> VarID {
        auto it = varIds.find(name);
        if (it != varIds.end()) return it->second;
        return declareInputVar(name);
    };

    auto ensureBoolVar = [&]() {
        if (out.boolVar == kNoVar) {
            out.boolVar = static_cast<VarID>(varList.size());
            varList.push_back({false, {}});
            out.varNames.push_back("?bool");
        }
    };

    auto declareBoolAtom = [&](const std::string& name, int lineNum) -> AtomID {
        auto it = atomIds.find(name);
        if (it != atomIds.end()) {
            if (atomList[it->second].op == Rel::Invalid) return it->second;  // duplicate: ignore
            throw err(lineNum, "atom '" + name + "' redefined as a pure boolean atom");
        }
        ensureBoolVar();
        AtomID id = static_cast<AtomID>(atomList.size());
        atomList.push_back({out.boolVar, Rel::Invalid, Num(0)});
        atomIds[name] = id;
        out.atomNames.push_back(name);
        return id;
    };

    auto declareTheoryAtom = [&](const std::string& name, VarID var, Rel rel, const Num& val,
                                 int lineNum) -> AtomID {
        auto it = atomIds.find(name);
        if (it != atomIds.end()) {
            const Atom& a = atomList[it->second];
            if (a.op == rel && a.varID == var && a.val == val) return it->second;  // duplicate: ignore
            throw err(lineNum, "duplicate atom '" + name + "' with a different definition");
        }
        AtomID id = static_cast<AtomID>(atomList.size());
        atomList.push_back({var, rel, val});
        atomIds[name] = id;
        out.atomNames.push_back(name);
        return id;
    };

    // x != c  ->  boolean atom d plus fresh theory atoms p:(x<c), q:(x>c) with
    // definition clauses !d|p|q, !p|d, !q|d — the CDCL case-splits d and the
    // simplex only ever sees the two bounds
    auto lowerNe = [&](const std::string& name, VarID var, const Num& val, int lineNum) {
        auto it = atomIds.find(name);
        if (it != atomIds.end()) {
            auto nit = neDefs.find(name);
            if (nit != neDefs.end() && nit->second.first == var && nit->second.second == val)
                return;                                     // exact duplicate: ignore
            throw err(lineNum, "atom '" + name + "' already declared with a different definition");
        }
        ensureBoolVar();
        AtomID d = static_cast<AtomID>(atomList.size());
        atomList.push_back({out.boolVar, Rel::Invalid, Num(0)});
        atomIds[name] = d;
        out.atomNames.push_back(name);
        neDefs[name] = {var, val};

        AtomID p = static_cast<AtomID>(atomList.size());
        atomList.push_back({var, Rel::LT, val});
        out.atomNames.push_back(name + "$lt");
        AtomID q = static_cast<AtomID>(atomList.size());
        atomList.push_back({var, Rel::GT, val});
        out.atomNames.push_back(name + "$gt");

        clauseList.push_back({makeLit(d, true), makeLit(p, false), makeLit(q, false)});
        clauseList.push_back({makeLit(p, true), makeLit(d, false)});
        clauseList.push_back({makeLit(q, true), makeLit(d, false)});
    };

    std::string raw;
    int lineNum = 0;
    while (std::getline(in, raw)) {
        ++lineNum;
        std::string line = stripComment(raw);
        if (line.empty()) continue;

        std::istringstream iss(line);
        std::string kw;
        iss >> kw;

        if (kw == "var") {
            std::string name;
            if (!(iss >> name)) throw err(lineNum, "missing variable name");
            if (varIds.count(name)) continue;                   // duplicate: ignore
            if (atomIds.count(name))
                throw err(lineNum, "variable '" + name + "' clashes with an existing atom name");
            declareInputVar(name);

        } else if (kw == "basic") {
            std::string name, rest;
            if (!(iss >> name)) throw err(lineNum, "missing basic variable name");
            std::getline(iss, rest);
            if (varIds.count(name) || atomIds.count(name))
                throw err(lineNum, "duplicate name '" + name + "'");
            std::map<VarID, Num> lc;
            parseBasicExpr(rest, lineNum, name, lc, getOrCreateVar);
            VarID id = static_cast<VarID>(varList.size());
            varList.push_back({true, std::move(lc)});
            varIds[name] = id;
            out.varNames.push_back(name);

        } else if (kw == "atom") {
            std::vector<std::string> toks;
            std::string t;
            while (iss >> t) toks.push_back(t);

            if (toks.size() == 1) {
                // pure boolean atom (true/false only)
                declareBoolAtom(toks[0], lineNum);
            } else if (toks.size() == 3 && isRelToken(toks[1])) {
                // atom <name> <op> <val>  over the variable of the same name
                Rel rel = parseRel(toks[1], lineNum);
                Num val = parseNumExact(toks[2], lineNum);
                VarID var = getOrCreateVar(toks[0]);
                if (rel == Rel::NE) lowerNe(toks[0], var, val, lineNum);
                else declareTheoryAtom(toks[0], var, rel, val, lineNum);
            } else if (toks.size() == 4) {
                // long form: atom <name> <var> <op> <val>
                VarID var = getOrCreateVar(toks[1]);
                Rel rel = parseRel(toks[2], lineNum);
                Num val = parseNumExact(toks[3], lineNum);
                if (rel == Rel::NE) lowerNe(toks[0], var, val, lineNum);
                else declareTheoryAtom(toks[0], var, rel, val, lineNum);
            } else if (toks.size() == 3) {
                throw err(lineNum, "unknown operator '" + toks[1] + "'");
            } else {
                throw err(lineNum, "malformed atom line (expected 'atom <name>', "
                                   "'atom <name> <op> <val>' or 'atom <name> <var> <op> <val>')");
            }

        } else if (kw == "clause") {
            Clause c;
            std::string tok;
            while (iss >> tok) {
                bool neg = false;
                if (tok[0] == '!') { neg = true; tok = tok.substr(1); }
                if (tok.empty()) throw err(lineNum, "missing atom name after '!'");
                AtomID id;
                auto it = atomIds.find(tok);
                if (it != atomIds.end()) {
                    id = it->second;
                } else if (varIds.count(tok)) {
                    throw err(lineNum, "'" + tok + "' is a variable but no atom with that name exists");
                } else {
                    id = declareBoolAtom(tok, lineNum);   // unknown name: fresh boolean atom
                }
                c.push_back(makeLit(id, neg));
            }
            clauseList.push_back(std::move(c));           // an empty clause is simply false

        } else if (kw == "expect") {
            std::string e;
            if (!(iss >> e) || (e != "SAT" && e != "UNSAT"))
                throw err(lineNum, "expected 'expect SAT' or 'expect UNSAT'");
            out.hasExpect = true;
            out.expectSat = (e == "SAT");

        } else {
            throw err(lineNum, "unknown keyword '" + kw + "' (expected var/basic/atom/clause/expect)");
        }
    }
    return out;
}

// ---------------------------------------------------------------------------
// the CDCL(T) loop
// ---------------------------------------------------------------------------

struct Stats {
    long long decisions = 0;
    long long cdclConflicts = 0;
    long long theoryConflicts = 0;
};

bool solveLoop(CDCL& sat, Simplex& theory, const std::vector<std::string>& atomNames,
               Stats& stats, std::string& unsatWhy) {
    size_t processed = 0;   // trail prefix already asserted into the theory

    // Theory conflict -> learned clause + lockstep backjump.
    // Returns false when the core already proves UNSAT at level 0.
    auto learnTheoryConflict =
        [&](const std::vector<std::pair<bool, AtomID>>& core) -> bool {
        std::vector<std::pair<bool, AtomID>> uniq = core;
        std::sort(uniq.begin(), uniq.end());
        uniq.erase(std::unique(uniq.begin(), uniq.end()), uniq.end());

        // core entry (sign, a): atom a, asserted with that polarity, took part
        // in the conflict -> the blocking clause carries the opposite literal
        Clause learned;
        std::vector<uint32_t> lvl;
        learned.reserve(uniq.size());
        lvl.reserve(uniq.size());
        for (const auto& [sign, a] : uniq) {
            learned.push_back(makeLit(a, sign));
            lvl.push_back(sat.atomDClevel[a]);
        }

        // clause[0] must be the (ideally unique) highest-level literal
        size_t top = 0;
        for (size_t i = 1; i < learned.size(); ++i)
            if (lvl[i] > lvl[top]) top = i;
        std::swap(learned[0], learned[top]);
        std::swap(lvl[0], lvl[top]);

        if (lvl[0] == 0) {   // conflict exists already among level-0 assertions
            unsatWhy = "theory infeasible on the level-0 assignment; core: " +
                       formatCore(uniq, atomNames);
            return false;
        }

        uint32_t bj = 0;
        if (learned.size() > 1) {
            bj = lvl[1];
            for (size_t i = 2; i < lvl.size(); ++i) bj = std::max(bj, lvl[i]);
            if (bj >= lvl[0]) bj = lvl[0] - 1;   // keep clause[0] unassigned after the jump
        }

        uint32_t cur = sat.decisionLevel();
        if (!theory.backtrack(cur - bj))
            throw std::runtime_error("theory/CDCL trail desync (theory backtrack failed)");
        if (!sat.learnClause(std::move(learned), bj)) {
            unsatWhy = "learned theory clause falsified at level 0";
            return false;
        }
        return true;
    };

    while (true) {
        // -- Phase A: assert every new trail literal into the theory ----------
        std::vector<std::pair<bool, AtomID>> core;
        bool theoryConflict = false;
        while (processed < sat.trail.size()) {
            Lit l = sat.trail[processed++];
            AtomID a = atomOf(l);
            if (atomList[a].op == Rel::Invalid) continue;       // pure boolean atom
            AssertStatus st = theory.assertAtom(a, !isNegated(l));
            if (st == AssertStatus::conflict) {
                core = theory.getUnsatCore();
                theoryConflict = true;
                break;
            }
            if (st == AssertStatus::invalid)
                throw std::runtime_error(
                    "internal: simplex returned 'invalid' "
                    "(an un-encoded '!=' atom reached the theory)");
        }

        if (!theoryConflict) {
            // -- Phase B: boolean propagation ---------------------------------
            ClauseID cid = sat.propagate();
            if (cid != NO_REASON) {
                if (++stats.cdclConflicts > kMaxConflicts)
                    throw std::runtime_error("gave up: CDCL conflict budget exhausted");
                if (sat.decisionLevel() == 0) {
                    unsatWhy = "clause conflict at decision level 0";
                    return false;
                }
                Clause learned;
                uint32_t bj = 0;
                sat.analyzeConflict(cid, learned, bj);
                uint32_t cur = sat.decisionLevel();
                if (!theory.backtrack(cur - bj))
                    throw std::runtime_error("theory/CDCL trail desync (theory backtrack failed)");
                if (!sat.learnClause(std::move(learned), bj)) {
                    unsatWhy = "learned clause falsified at level 0";
                    return false;
                }
                processed = sat.trail.size() - 1;   // the learned unit still needs asserting
                continue;
            }

            // -- Phase C: decide, or run the final theory check ---------------
            if (!sat.makeNewDecision()) {
                // all atoms assigned -- but the theory may still be missing the
                // newest trail assertions (e.g. a propagation that filled in the
                // last atom); sync those first, then give the verdict
                if (processed != sat.trail.size()) continue;
                if (theory.check()) return true;    // full assignment + theory feasible
                core = theory.getUnsatCore();
                theoryConflict = true;
            } else {
                ++stats.decisions;
                theory.saveCheckpoint();            // one theory checkpoint per decision level
                continue;
            }
        }

        // -- shared theory-conflict handling (Phase A or final check) ---------
        if (++stats.theoryConflicts > kMaxConflicts)
            throw std::runtime_error("gave up: theory conflict budget exhausted");
        if (core.empty())
            throw std::runtime_error("internal: theory conflict with empty core");
        if (!learnTheoryConflict(core)) return false;
        processed = sat.trail.size() - 1;           // the learned unit still needs asserting
    }
}

// ---------------------------------------------------------------------------
// per-file driver
// ---------------------------------------------------------------------------

int runFile(const fs::path& path) {
    const std::string name = path.filename().string();

    ParsedFile parsed;
    try {
        parsed = parseFullSmt(path);
    } catch (const std::exception& e) {
        std::cout << "[PARSE ERROR] " << name << ": " << e.what() << "\n";
        return 1;
    }

    CDCL sat;
    Simplex theory;
    Stats stats;
    std::string unsatWhy;
    bool isSat = false;

    try {
        sat.init(atomList.size());
        theory.saveCheckpoint();                    // theory checkpoint for decision level 0

        bool level0Conflict = false;
        for (const Clause& c : clauseList) {
            if (!sat.registerClause(c)) {           // empty clause / already-false unit
                unsatWhy = "empty or immediately-falsified clause at level 0";
                level0Conflict = true;
                break;
            }
        }
        if (!level0Conflict)
            isSat = solveLoop(sat, theory, parsed.atomNames, stats, unsatWhy);
    } catch (const std::exception& e) {
        std::cout << "[RUN ERROR] " << name << ": " << e.what() << "\n";
        return 1;
    }

    bool ok = true;
    std::string verErr;
    std::cout << "=== " << name << " ===\n" << (isSat ? "SAT" : "UNSAT") << "\n";

    if (isSat) {
        std::vector<Num> vals = theory.getVals();

        // defensive verification, mirroring the repo's testers: every clause
        // satisfied, every basic var equal to its definition, every asserted
        // atom consistent with the variable values
        for (const Clause& c : clauseList) {
            bool satc = false;
            for (Lit l : c)
                if (sat.evalLit(l) == AssignedTo::True) { satc = true; break; }
            if (!satc) { verErr = "a clause is not satisfied by the model"; break; }
        }
        if (verErr.empty())
            for (VarID v = 0; v < varList.size(); ++v) {
                if (!varList[v].isBasic) continue;
                Num def(0);
                for (const auto& [dep, coeff] : varList[v].lc) def += coeff * vals[dep];
                if (!(vals[v] == def)) {
                    verErr = "basic variable '" + parsed.varNames[v] +
                             "' disagrees with its definition";
                    break;
                }
            }
        if (verErr.empty())
            for (AtomID a = 0; a < atomList.size(); ++a) {
                const Atom& at = atomList[a];
                if (at.op == Rel::Invalid) continue;            // boolean atom
                if (sat.atomAssignState[a] == AssignedTo::Unassigned) {
                    verErr = "atom '" + parsed.atomNames[a] + "' left unassigned";
                    break;
                }
                bool wantTrue = (sat.atomAssignState[a] == AssignedTo::True);
                const Num& x = vals[at.varID];
                bool holds = false;
                switch (at.op) {
                    case Rel::LE: holds = wantTrue ? (x <= at.val) : (x >  at.val); break;
                    case Rel::LT: holds = wantTrue ? (x <  at.val) : (x >= at.val); break;
                    case Rel::GE: holds = wantTrue ? (x >= at.val) : (x <  at.val); break;
                    case Rel::GT: holds = wantTrue ? (x >  at.val) : (x <= at.val); break;
                    case Rel::EQ: holds = wantTrue ? (x == at.val) : (x != at.val); break;
                    default:      verErr = "unexpected relation in atom list";     break;
                }
                if (!verErr.empty()) break;
                if (!holds) {
                    verErr = "atom '" + parsed.atomNames[a] + "' disagrees with the variable values";
                    break;
                }
            }

        std::cout << "  vars : ";
        {
            bool first = true;
            for (VarID v = 0; v < varList.size(); ++v) {
                if (v == parsed.boolVar) continue;  // hidden boolean-atom dummy
                if (!first) std::cout << ", ";
                first = false;
                std::cout << parsed.varNames[v] << " = " << vals[v].str();
            }
        }
        std::cout << "\n  atoms: ";
        {
            bool first = true;
            for (AtomID a = 0; a < atomList.size(); ++a) {
                if (!first) std::cout << ", ";
                first = false;
                std::cout << parsed.atomNames[a] << " = "
                          << (sat.atomAssignState[a] == AssignedTo::True ? "true" : "false");
            }
        }
        std::cout << "\n";
    } else {
        std::cout << "  reason: " << unsatWhy << "\n";
    }

    std::cout << "  stats: decisions " << stats.decisions
              << ", cdcl conflicts " << stats.cdclConflicts
              << ", theory conflicts " << stats.theoryConflicts << "\n";

    if (parsed.hasExpect) {
        bool match = (parsed.expectSat == isSat);
        std::cout << "  expect " << (parsed.expectSat ? "SAT" : "UNSAT")
                  << " -> " << (match ? "PASS" : "FAIL") << "\n";
        if (!match) ok = false;
    }
    if (!verErr.empty()) {
        std::cout << "  MODEL VERIFICATION FAILED: " << verErr << "\n";
        ok = false;
    }
    return ok ? 0 : 1;
}

}  // namespace

int main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "usage: " << (argc > 0 ? argv[0] : "smt_solver")
                  << " <file.test> [more.test | directory]...\n\n"
                  << "Parses fullsmt *.test files (var / basic / atom / clause / expect)\n"
                  << "and runs the full SMT loop: CDCL (SAT.h) + Simplex (Theory.h).\n"
                  << "A directory argument expands to its *.test files.\n";
        return 1;
    }

    std::vector<fs::path> files;
    try {
        for (int i = 1; i < argc; ++i) {
            fs::path p = argv[i];
            if (fs::is_directory(p)) {
                std::vector<fs::path> batch;
                for (const auto& e : fs::directory_iterator(p))
                    if (e.is_regular_file() && e.path().extension() == ".test")
                        batch.push_back(e.path());
                std::sort(batch.begin(), batch.end());
                files.insert(files.end(), batch.begin(), batch.end());
            } else {
                files.push_back(p);
            }
        }
    } catch (const std::exception& e) {
        std::cerr << "error: " << e.what() << "\n";
        return 1;
    }

    if (files.empty()) {
        std::cerr << "error: no input files\n";
        return 1;
    }

    int failed = 0;
    for (const auto& f : files)
        if (runFile(f) != 0) ++failed;

    std::cout << "\nsummary: " << (files.size() - static_cast<size_t>(failed)) << '/'
              << files.size() << " files OK\n";
    return failed == 0 ? 0 : 1;
}
