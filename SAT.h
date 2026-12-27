#pragma once
#include "imports.h"
#include "atom.h"

enum class AssignedTo : uint8_t { False = 0, True = 1, Unassigned = 2 };

class CDCL {
public:
    std::vector<AssignedTo> atomAssignState;        //index is same as index in AtomList
    std::vector<uint32_t>   atomDClevel;       //decisionlevels  at which atom a was assigned at
    std::vector<ClauseID>   atomAssignReason;       //reason why it was assigned at that stage.
    std::vector<Clause>     clauses;            //local copy of the clauses so the the conflict clauses dont mutate the original list
    std::vector<Lit>    trail;    
    std::vector<size_t> trailLim;
    uint32_t propagationHead; 

    std::vector<std::vector<ClauseID>> watchList; // Size: 2 * numAtoms, indexed by Lit

    void init(size_t numAtoms) {
        atomAssignState.assign(numAtoms, AssignedTo::Unassigned);
        atomDClevel.assign(numAtoms, 0);
        atomAssignReason.assign(numAtoms, NO_REASON);
        trail.clear();
        trailLim.clear();
        propagationHead = 0;
        watchList.assign(2 * numAtoms, {});
        clauses.clear();
    }

    uint32_t decisionLevel() const {            //returns current decision level
        return static_cast<uint32_t>(trailLim.size());
    }

    AssignedTo evalLit(Lit l) const {           //returns assigned of a literal
        AssignedTo v = atomAssignState[atomOf(l)];
        if (v == AssignedTo::Unassigned) return AssignedTo::Unassigned;
        bool isTrue = (v == AssignedTo::True) ^ isNegated(l);
        return isTrue ? AssignedTo::True : AssignedTo::False;
    }

    void assignLit(Lit l, ClauseID r) {         //assign a literal to true during unit propagation
        AtomID a = atomOf(l);
        atomAssignState[a] = isNegated(l) ? AssignedTo::False : AssignedTo::True;
        atomDClevel[a] = decisionLevel();
        atomAssignReason[a] = r;
        trail.push_back(l);
    }

    bool registerClause(Clause c) {
        if (c.empty()) return false;
        ClauseID newClauseid = static_cast<ClauseID>(clauses.size());
        clauses.push_back(std::move(c));
        if (clauses[newClauseid].size() == 1) {
            AssignedTo val = evalLit(clauses[newClauseid][0]);
            if (val == AssignedTo::False) return false;
            if (val == AssignedTo::Unassigned) assignLit(clauses[newClauseid][0], newClauseid);
            return true;
        }
        watchList[clauses[newClauseid][0]].push_back(newClauseid);
        watchList[clauses[newClauseid][1]].push_back(newClauseid);
        return true;
    }

    bool makeNewDecision() {
        for (AtomID a = 0; a < atomAssignState.size(); ++a) {
            if (atomAssignState[a] == AssignedTo::Unassigned) {
                trailLim.push_back(trail.size());       
                assignLit(makeLit(a, false), NO_REASON);
                return true;
            }
        }
        return false; // All atoms assigned -> SAT/UNSAT
    }

    ClauseID propagate() {

        while (propagationHead < trail.size()) {

            Lit p = trail[propagationHead];
            propagationHead++;
            Lit notLit = negateLit(p);
            auto& watchClauses = watchList[notLit];
            size_t i = 0;
            while (i < watchClauses.size()) {
                ClauseID cid = watchClauses[i];
                Clause& c = clauses[cid];

                if (c[0] == notLit)
                    std::swap(c[0], c[1]);

                if (evalLit(c[0]) == AssignedTo::True) {
                    ++i;
                    continue;
                }

                bool foundReplacement = false;

                for (size_t j = 2; j < c.size(); ++j) {
                    if (evalLit(c[j]) != AssignedTo::False) {
                        std::swap(c[1], c[j]);
                        watchList[c[1]].push_back(cid);
                        watchClauses[i] = watchClauses.back();
                        watchClauses.pop_back();
                        foundReplacement = true;
                        break;
                    }
                }

                if (foundReplacement)
                    continue;

                if (evalLit(c[0]) == AssignedTo::False)
                    return cid;
                else {
                    assignLit(c[0], cid);
                    ++i;
                }
            }
        }
        return NO_REASON;
    }
    
    void analyzeConflict(ClauseID conflictCid, Clause& learnedClause, uint32_t& backjumpLevel) {
        learnedClause.clear();
        learnedClause.push_back(0);

        uint32_t currentLevel = decisionLevel();
        std::vector<bool> seen(atomAssignState.size(), false);

        int pathCount = 0;
        Lit p = 0;
        ClauseID currCid = conflictCid;
        size_t trailIdx = trail.size();

        do {
            const Clause& c = clauses[currCid];
            for (Lit q : c) {
                if (currCid != conflictCid && q == p) continue;

                AtomID a = atomOf(q);
                if (!seen[a] && atomDClevel[a] > 0) {
                    seen[a] = true;
                    if (atomDClevel[a] == currentLevel)
                        pathCount++;
                    else
                        learnedClause.push_back(q);
                }
            }

            while (!seen[atomOf(trail[--trailIdx])]);

            p = trail[trailIdx];
            currCid = atomAssignReason[atomOf(p)];
            seen[atomOf(p)] = false;
            pathCount--;

        } while(pathCount > 0);

        learnedClause[0] = negateLit(p);

        if (learnedClause.size() == 1)
            backjumpLevel = 0;
        else {
            size_t maxIdx = 1;
            for (size_t i = 2; i < learnedClause.size(); ++i)
                if (atomDClevel[atomOf(learnedClause[i])] > atomDClevel[atomOf(learnedClause[maxIdx])])
                    maxIdx = i;
            std::swap(learnedClause[1], learnedClause[maxIdx]);
            backjumpLevel = atomDClevel[atomOf(learnedClause[1])];
        }
    }

    void backtrack(uint32_t targetLevel) {
        if (decisionLevel() <= targetLevel) return;

        size_t targetTrailSize = trailLim[targetLevel];
        while (trail.size() > targetTrailSize) {
            AtomID a = atomOf(trail.back());
            atomAssignState[a] = AssignedTo::Unassigned;
            atomAssignReason[a] = NO_REASON;
            trail.pop_back();
        }
        trailLim.resize(targetLevel);
        propagationHead = static_cast<uint32_t>(trail.size());
    }

    bool learnClause(Clause learnedClause, uint32_t backjumpLevel) {
        backtrack(backjumpLevel);

        ClauseID learnedCid = static_cast<ClauseID>(clauses.size());
        if (!registerClause(std::move(learnedClause))) {
            return false;
        }

        if (clauses[learnedCid].size() > 1) {
            assignLit(clauses[learnedCid][0], learnedCid);
        }
        return true;
}
};