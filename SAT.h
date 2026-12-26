#pragma once
#include "imports.h"
#include "atom.h"
#include "Theory.h"

using Lit  = int;
using CRef = int;

static constexpr Lit  LIT_UNDEF   = -1;
static constexpr CRef NO_CONFLICT = -1;
static constexpr CRef NO_REASON   = -1;

enum class LBool : int8_t { UNDEF = 0, TRUE = 1, FALSE = -1 };

class CDCL_SAT {

    static Lit mkLit(AtomID var, bool sign){
        return static_cast<Lit>((var << 1) | (sign ? 0 : 1)); 
    }
    static AtomID litVar(Lit l){
        return static_cast<AtomID>(l >> 1); 
    }
    static bool litSign(Lit l){
        return (l & 1) == 0; 
    }
    static Lit negLit(Lit l){
        return l ^ 1;
    }

    size_t numVars = 0;
    bool unsatAtRoot = false;

    std::vector<std::vector<Lit>> clauses;
    std::vector<std::vector<CRef>> watches;   // watches[l]: clauses watching literal l

    std::vector<LBool>  assigns;
    std::vector<int>    level;
    std::vector<CRef>   reason;
    std::vector<double> activity;

    double varInc   = 1.0;
    double varDecay = 0.95;

    std::vector<Lit> trail;
    std::vector<int> trailLim;
    size_t qhead       = 0;   // Next trail index for Boolean BCP
    size_t theoryQhead = 0;   // Next trail index for Simplex assertAtom

    Simplex theory;

    int decisionLevel() const {
        return static_cast<int>(trailLim.size());
    }

    LBool litValue(Lit l) const {
        LBool v = assigns[litVar(l)];
        if (v == LBool::UNDEF) return LBool::UNDEF;
        return litSign(l) ? v : (v == LBool::TRUE ? LBool::FALSE : LBool::TRUE);
    }

    void bumpVarActivity(AtomID v) {
        activity[v] += varInc;
        if (activity[v] > 1e100) {
            for (double& a : activity) a *= 1e-100;
            varInc *= 1e-100;
        }
    }

    void decayVarActivity() {
        varInc /= varDecay;
    }

    void newDecisionLevel() {
        trailLim.push_back(static_cast<int>(trail.size()));
        theory.saveCheckpoint();
    }

    bool enqueue(Lit p, CRef fromClause) {
        LBool cur = litValue(p);
        if (cur != LBool::UNDEF) {
            return cur == LBool::TRUE;
        }
        AtomID v = litVar(p);
        assigns[v] = litSign(p) ? LBool::TRUE : LBool::FALSE;
        level[v]   = decisionLevel();
        reason[v]  = fromClause;
        trail.push_back(p);
        return true;
    }

    void attachClause(CRef cr) {
        const auto& c = clauses[cr];
        if (c.size() >= 2) {
            watches[negLit(c[0])].push_back(cr);
            watches[negLit(c[1])].push_back(cr);
        }
    }

    // Adds an input clause during initialization (simplifies tautologies & duplicates)
    void addInputClause(std::vector<Lit> lits) {
        if (unsatAtRoot) return;

        std::sort(lits.begin(), lits.end());
        std::vector<Lit> clean;
        clean.reserve(lits.size());

        for (Lit l : lits) {
            if (!clean.empty() && clean.back() == l) continue;          // duplicate
            if (!clean.empty() && clean.back() == negLit(l)) return;    // tautology
            LBool val = litValue(l);
            if (val == LBool::TRUE)  return;                            // already satisfied
            if (val == LBool::FALSE) continue;                          // already falsified
            clean.push_back(l);
        }

        if (clean.empty()) {
            unsatAtRoot = true;
            return;
        }
        if (clean.size() == 1) {
            if (!enqueue(clean[0], NO_REASON)) {
                unsatAtRoot = true;
            }
            return;
        }

        CRef cr = static_cast<CRef>(clauses.size());
        clauses.push_back(std::move(clean));
        attachClause(cr);
    }

    // Two-watched-literal Boolean Constraint Propagation (BCP)
    CRef propagate() {
        while (qhead < trail.size()) {
            Lit p = trail[qhead++];
            auto& ws = watches[p];
            size_t i = 0, j = 0;

            while (i < ws.size()) {
                CRef cr = ws[i++];
                auto& c = clauses[cr];
                Lit falseLit = negLit(p);

                // Ensure c[1] is the falsified watched literal
                if (c[0] == falseLit) {
                    std::swap(c[0], c[1]);
                }

                // If the other watch is already TRUE, clause is satisfied
                if (litValue(c[0]) == LBool::TRUE) {
                    ws[j++] = cr;
                    continue;
                }

                // Search for a new non-false literal to watch
                bool foundNewWatch = false;
                for (size_t k = 2; k < c.size(); ++k) {
                    if (litValue(c[k]) != LBool::FALSE) {
                        std::swap(c[1], c[k]);
                        watches[negLit(c[1])].push_back(cr);
                        foundNewWatch = true;
                        break;
                    }
                }
                if (foundNewWatch) continue;

                // No replacement watch found: keep watching and check c[0]
                ws[j++] = cr;
                if (litValue(c[0]) == LBool::FALSE) {
                    // Conflict: copy remaining watches and return conflicting clause
                    while (i < ws.size()) ws[j++] = ws[i++];
                    ws.resize(j);
                    qhead = trail.size();
                    return cr;
                } else {
                    // Unit propagation
                    enqueue(c[0], cr);
                }
            }
            ws.resize(j);
        }
        return NO_CONFLICT;
    }

    // Converts a Simplex UNSAT core into a falsified blocking clause for 1-UIP analysis
    CRef buildTheoryConflictClause() {
        auto core = theory.getUnsatCore();
        std::vector<Lit> blocking;
        blocking.reserve(core.size());

        for (const auto& [sign, atomID] : core) {
            // Core says all (atomID, sign) cannot hold simultaneously -> negate each literal
            blocking.push_back(mkLit(atomID, !sign));
        }

        // Deduplicate literals
        std::sort(blocking.begin(), blocking.end());
        blocking.erase(std::unique(blocking.begin(), blocking.end()), blocking.end());

        if (blocking.empty()) {
            unsatAtRoot = true;
            return NO_CONFLICT;
        }

        // Place the highest-level literals in positions 0 and 1 for watch invariants
        if (blocking.size() >= 2) {
            std::sort(blocking.begin(), blocking.end(), [&](Lit a, Lit b) {
                return level[litVar(a)] > level[litVar(b)];
            });
        }

        CRef cr = static_cast<CRef>(clauses.size());
        clauses.push_back(std::move(blocking));
        attachClause(cr);
        return cr;
    }

    // Eager theory propagation: asserts newly assigned atoms and runs Simplex::check()
    CRef propagateTheory() {
        while (theoryQhead < trail.size()) {
            Lit p = trail[theoryQhead++];
            AssertStatus status = theory.assertAtom(litVar(p), litSign(p));
            if (status == AssertStatus::conflict) {
                return buildTheoryConflictClause();
            }
        }

        if (!theory.check()) {
            return buildTheoryConflictClause();
        }

        return NO_CONFLICT;
    }

    // 1-UIP conflict analysis: produces a learned clause and backjump decision level
    void analyze(CRef confl, std::vector<Lit>& outLearnt, int& outBtLevel) {
        outLearnt.clear();
        outLearnt.push_back(LIT_UNDEF);  // Placeholder for the asserting 1-UIP literal

        std::vector<bool> seen(numVars, false);
        int curLevel = decisionLevel();
        int pathC = 0;
        Lit p = LIT_UNDEF;
        int trailIdx = static_cast<int>(trail.size()) - 1;

        CRef curConfl = confl;
        do {
            const auto& c = clauses[curConfl];
            size_t start = (p == LIT_UNDEF) ? 0 : 1;

            for (size_t i = start; i < c.size(); ++i) {
                Lit q = c[i];
                AtomID v = litVar(q);
                if (!seen[v] && level[v] > 0) {
                    bumpVarActivity(v);
                    seen[v] = true;
                    if (level[v] == curLevel) {
                        ++pathC;
                    } else {
                        outLearnt.push_back(q);
                    }
                }
            }

            // Walk backwards along the trail to find the next seen literal at curLevel
            while (trailIdx >= 0 && !seen[litVar(trail[trailIdx])]) {
                --trailIdx;
            }
            if (trailIdx < 0) break;

            p = trail[trailIdx--];
            curConfl = reason[litVar(p)];
            seen[litVar(p)] = false;
            --pathC;
        } while (pathC > 0 && curConfl != NO_REASON);

        outLearnt[0] = negLit(p);

        // Compute backjump level (second-highest decision level in outLearnt)
        if (outLearnt.size() == 1) {
            outBtLevel = 0;
        } else {
            size_t maxIdx = 1;
            for (size_t i = 2; i < outLearnt.size(); ++i) {
                if (level[litVar(outLearnt[i])] > level[litVar(outLearnt[maxIdx])]) {
                    maxIdx = i;
                }
            }
            std::swap(outLearnt[1], outLearnt[maxIdx]);
            outBtLevel = level[litVar(outLearnt[1])];
        }
    }

    // Backtracks both the SAT trail and the Simplex theory solver to targetLevel
    void backtrack(int targetLevel) {
        int curLevel = decisionLevel();
        if (curLevel <= targetLevel) return;

        unsigned numLevels = static_cast<unsigned>(curLevel - targetLevel);
        int targetTrailSize = trailLim[targetLevel];

        while (static_cast<int>(trail.size()) > targetTrailSize) {
            Lit p = trail.back();
            trail.pop_back();
            AtomID v = litVar(p);
            assigns[v] = LBool::UNDEF;
            level[v]   = -1;
            reason[v]  = NO_REASON;
        }

        trailLim.resize(targetLevel);
        qhead       = trail.size();
        theoryQhead = trail.size();

        theory.backtrack(numLevels);
    }

    // VSIDS branching heuristic: picks unassigned variable with highest activity
    Lit pickBranchLit() const {
        AtomID bestVar = 0;
        double bestAct = -1.0;
        bool found = false;

        for (AtomID v = 0; v < numVars; ++v) {
            if (assigns[v] == LBool::UNDEF) {
                if (!found || activity[v] > bestAct) {
                    bestVar = v;
                    bestAct = activity[v];
                    found = true;
                }
            }
        }
        return found ? mkLit(bestVar, true) : LIT_UNDEF;
    }

    void initFromGlobals() {
        numVars = atomList.size();
        unsatAtRoot = false;

        clauses.clear();
        watches.assign(2 * numVars, {});
        assigns.assign(numVars, LBool::UNDEF);
        level.assign(numVars, -1);
        reason.assign(numVars, NO_REASON);
        activity.assign(numVars, 0.0);

        trail.clear();
        trailLim.clear();
        qhead = 0;
        theoryQhead = 0;
        theory = Simplex();

        for (const auto& cl : clauseList) {
            std::vector<Lit> lits;
            lits.reserve(cl.size());
            for (const auto& [sign, atomID] : cl) {
                lits.push_back(mkLit(atomID, sign));
            }
            addInputClause(std::move(lits));
        }
    }

public:
    // Solves the formula in global atomList & clauseList; returns true if SAT, false if UNSAT
    bool solve() {
        initFromGlobals();
        if (unsatAtRoot) return false;

        std::vector<Lit> learnt;
        int btLevel = 0;

        while (true) {
            CRef confl = propagate();
            if (confl == NO_CONFLICT) {
                confl = propagateTheory();
                if (unsatAtRoot) return false;
            }

            if (confl != NO_CONFLICT) {
                if (decisionLevel() == 0) {
                    return false;
                }

                analyze(confl, learnt, btLevel);
                backtrack(btLevel);

                if (learnt.size() == 1) {
                    enqueue(learnt[0], NO_REASON);
                } else {
                    CRef cr = static_cast<CRef>(clauses.size());
                    clauses.push_back(learnt);
                    attachClause(cr);
                    enqueue(learnt[0], cr);
                }

                decayVarActivity();
            } else {
                Lit next = pickBranchLit();
                if (next == LIT_UNDEF) {
                    return true;  // All atoms assigned and theory-consistent -> SAT
                }
                newDecisionLevel();
                enqueue(next, NO_REASON);
            }
        }
    }

    // Returns the Simplex variable values after solve() returns true
    std::vector<Num> getModel() {
        return theory.getVals();
    }

    // Returns the Boolean truth assignment for each AtomID after solve() returns true
    std::vector<bool> getBoolModel() const {
        std::vector<bool> res(numVars, false);
        for (size_t i = 0; i < numVars; ++i) {
            res[i] = (assigns[i] == LBool::TRUE);
        }
        return res;
    }
};
