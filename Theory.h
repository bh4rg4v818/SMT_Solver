#pragma once
#include "imports.h"
#include "atom.h"

struct VarState {
    Num val = 0;
    bool hasUpper = false;
    Num upperLimit = 0;
    AtomID upperReason = 0;
    bool upperSign = true;

    bool hasLower = false;
    Num lowerLimit = 0;
    AtomID lowerReason = 0;
    bool lowerSign = true;

    int rowIdx = -1;
};

struct TableRow {
    VarID basicVar;
    std::map<VarID, Num> lc;
};

struct BoundUndo {
    VarID var;
    bool backtrackUpper;    //true implies we need to change upper, false implies change lower
    bool prevHasBound;
    Num prevLimit;
    AtomID prevReason;
    bool prevSign;
};

class Simplex {
    std::unordered_map<VarID, VarState> vars;  
    std::vector<TableRow> Table; 
    std::unordered_map<VarID, std::unordered_set<int>> colRows;     //map of vareID to thr rowIds which it is used in

    bool dirty = false;
    std::vector<std::pair<bool, AtomID>> conflictCore;

    std::vector<BoundUndo> trail;     
    std::vector<unsigned> trailLim;


    Rel negateOp(Rel op) {
        switch (op) {
            case Rel::EQ: return Rel::NE;
            case Rel::NE: return Rel::EQ;
            case Rel::LT: return Rel::GE;
            case Rel::LE: return Rel::GT;
            case Rel::GT: return Rel::LE;
            case Rel::GE: return Rel::LT;
            default:      return Rel::Invalid;
        }
    }

    void updateNonBasic(VarID nb, Num newVal) {
        vars[nb].val = newVal;
        dirty = true;           //implies we need to update the basic variables at a later stage
    }

    AssertStatus tightenBound(bool updateUpper, VarID varID, Num value, AtomID atomId, bool sign) {

        VarState& v = vars[varID];

        bool&   hasBound  = updateUpper ? v.hasUpper    : v.hasLower;
        Num&    limit     = updateUpper ? v.upperLimit  : v.lowerLimit;
        AtomID& reason    = updateUpper ? v.upperReason : v.lowerReason;
        bool&   boundSign = updateUpper ? v.upperSign   : v.lowerSign;

        if (hasBound && (updateUpper ? (value >= limit) : (value <= limit))) {  //existing bound stronger do ntg
            return AssertStatus::ok;
        }

        trail.push_back({varID, updateUpper, hasBound, limit, reason, boundSign});  //save to trail

        hasBound  = true;
        limit     = value;
        reason    = atomId;
        boundSign = sign;

        if (v.hasLower && v.hasUpper && v.lowerLimit > v.upperLimit) {      //trivial conflict check
            conflictCore = {{v.lowerSign, v.lowerReason}, {v.upperSign, v.upperReason}};    
            return AssertStatus::conflict;                                          
        }

        if (v.rowIdx == -1 && (updateUpper ? (v.val > limit) : (v.val < limit)))
            updateNonBasic(varID, limit);

        return AssertStatus::ok;
    }

    bool loadVar(VarID varID){
        if(vars.count(varID) == 1)    return true;     //already exists

        vars[varID] = {};   //insert in in the default state

        if(varList[varID].isBasic){   // if it is basic we need a new row in the table
            
            // ensuring it only contains non-basic variable only and load all the variables it is dependent on
            std::map<VarID, Num> newlc;
            for(auto [v, n]: varList[varID].lc){
                if(!loadVar(v))
                    return false;
                if(vars[v].rowIdx != -1){
                    for(auto [v2,n2] : Table[vars[v].rowIdx].lc){
                        newlc[v2] += n*n2;
                        if (newlc[v2] == 0)
                            newlc.erase(v2);
                        vars[varID].val += vars[v2].val*n*n2;
                    }
                }
                else{
                    newlc[v] += n;
                    if (newlc[v] == 0)
                        newlc.erase(v);
                    vars[varID].val += vars[v].val*n;
                }
            }
            Table.push_back({varID, std::move(newlc)});
            int newRowIdx = static_cast<int>(Table.size() - 1);
            for (const auto& [nb, coeff] : Table[newRowIdx].lc) 
                colRows[nb].insert(newRowIdx);
            vars[varID].rowIdx = newRowIdx;
        }
        return true;
    }

    void flushUpdates(){
        if(!dirty)  return;
        for (const auto& row : Table) {
            Num sum = 0;
            for (const auto& [nb, coeff] : row.lc) {
                sum += coeff * vars[nb].val;
            }
            vars[row.basicVar].val = sum;
        }
        dirty = false;
        return;
    }

// returns false if UNSAT
// returns true if SAT and if no basic variable is voilated keeps rowIdx == -1 , else fills the variables
    bool findPivot(int& rowIdx, VarID& lever, bool& tooHigh) const {

        rowIdx = -1;
        tooHigh = false;

        for(int r = 0; r < static_cast<int>(Table.size()); r++){
            VarID var = Table[r].basicVar;
            const VarState& vs = vars.at(var);

            bool isBoundUpper = !(vs.hasUpper && vs.val > vs.upperLimit);
            bool isBoundLower = !(vs.hasLower && vs.val < vs.lowerLimit);

            if ((!isBoundUpper || !isBoundLower) && (rowIdx == -1 || var < Table[rowIdx].basicVar)) {
                rowIdx = r;
                tooHigh = !isBoundUpper;
            }
        }

        if (rowIdx == -1) return true; 

        for (const auto& [nb, coeff] : Table[rowIdx].lc) {
            const VarState& ns = vars.at(nb);
            bool needInc = (tooHigh != (coeff > 0));    // if coeff is negative, is is increase if tooHigh is false and decrease if tooHigh is true

            bool canMove = needInc ? (!ns.hasUpper || ns.upperLimit > ns.val)
                                   : (!ns.hasLower || ns.val > ns.lowerLimit);
            if (canMove) {
                lever = nb;
                return true;
            }
        }

        return false;
    }

    void recordConflict(const TableRow& row, bool tooHigh) {
        
        const VarState& stateOfBasic = vars.at(row.basicVar);
        conflictCore.push_back(tooHigh ? std::make_pair(stateOfBasic.upperSign, stateOfBasic.upperReason) : std::make_pair(stateOfBasic.lowerSign, stateOfBasic.lowerReason));

        for(const auto& [nb, coeff] : row.lc) {
            const VarState& ns = vars.at(nb);
            bool blockedByUpper = (tooHigh != (coeff > 0));
            conflictCore.push_back(blockedByUpper ?
                    std::make_pair(ns.upperSign, ns.upperReason) : std::make_pair(ns.lowerSign, ns.lowerReason));
        }
    }

    void pivot(int rowIdx, VarID leverID, Num closestBasicBound) {
        
        auto& row = Table[rowIdx];
        VarID prevBasicID = row.basicVar;

        Num leverCoeff = row.lc[leverID];
        Num deltaForLever = (closestBasicBound - vars[prevBasicID].val) / leverCoeff;

        // updating the lever and basic values
        vars[prevBasicID].val = closestBasicBound;      
        vars[leverID].val += deltaForLever;

        // updating coeffs of row lc
        row.lc.erase(leverID);
        colRows[leverID].erase(rowIdx);     //removing the lever from lc and erasing it from it's colRows list

        for (auto& [v, coeff] : row.lc)
            coeff = -coeff / leverCoeff;    //updating remaining coeff based on lever's coeff
        
        row.lc[prevBasicID] = Num(Rat(1)) / leverCoeff;     //inserting the old basic var as a new non-basic dependent
        colRows[prevBasicID].insert(rowIdx);

        row.basicVar = leverID;
        vars[prevBasicID].rowIdx = -1;
        vars[leverID].rowIdx = rowIdx;

        auto affectedRows = std::move(colRows[leverID]);
        colRows.erase(leverID);

        for (int r : affectedRows) {
            TableRow& other_row = Table[r];
            Num c = other_row.lc[leverID];
            other_row.lc.erase(leverID);

            for (const auto& [v, pCoeff] : row.lc) {
                other_row.lc[v] += c * pCoeff;
                if (other_row.lc[v] == 0) {
                    other_row.lc.erase(v);
                    colRows[v].erase(r);
                }
                else
                    colRows[v].insert(r);
            }
            vars[other_row.basicVar].val += c * deltaForLever;
        }
    }

// public functions available to the SAT-Solver
public:
    AssertStatus assertAtom(AtomID atomID, bool assertAs) {
        const Atom& atom = atomList[atomID];
        Rel op = assertAs ? atom.op : negateOp(atom.op);

        if (op == Rel::Invalid)
            return AssertStatus::invalid;

        // x != c asserted true is not a single bound: it is (x < c) OR (x > c).
        // Trivial cases are settled here; a genuine split is reported as invalid so
        // the top layer (SAT+Theory manager) can check Rel == NE and case-split on
        // the two fresh atoms (x < c) / (x > c) with a Tseitin/OR encoding.
        // NOTE: NOT(x != c) == x == c never reaches this block (negateOp maps it to EQ).
        if (op == Rel::NE) {
            if (!loadVar(atom.varID))
                return AssertStatus::invalid;

            const VarState& v = vars[atom.varID];

            // x pinned to exactly c by both bounds -> contradiction with x != c
            if (v.hasLower && v.hasUpper && v.lowerLimit == v.upperLimit && v.lowerLimit == atom.val) {
                conflictCore = {{v.lowerSign, v.lowerReason}};
                if (v.upperReason != v.lowerReason || v.upperSign != v.lowerSign)   // skip duplicate (e.g. both from one EQ atom)
                    conflictCore.push_back({v.upperSign, v.upperReason});
                conflictCore.push_back({assertAs, atomID});
                return AssertStatus::conflict;
            }

            // already implied by an existing bound -> nothing to tighten
            if ((v.hasUpper && v.upperLimit < atom.val) ||
                (v.hasLower && v.lowerLimit > atom.val))
                return AssertStatus::ok;

            // both (x < c) and (x > c) still open -> needs a case split at the top layer
            return AssertStatus::invalid;
        }

        if (!loadVar(atom.varID))
            return AssertStatus::invalid;

        switch (op) {
            case Rel::LE:
                return tightenBound(true, atom.varID, atom.val, atomID, assertAs);
            case Rel::LT:
                return tightenBound(true, atom.varID, atom.val - EPS, atomID, assertAs);
            case Rel::GE:
                return tightenBound(false, atom.varID, atom.val, atomID, assertAs);
            case Rel::GT:
                return tightenBound(false, atom.varID, atom.val + EPS, atomID, assertAs);
            case Rel::EQ:
                if (tightenBound(true, atom.varID, atom.val, atomID, assertAs) == AssertStatus::conflict)
                    return AssertStatus::conflict;
                return tightenBound(false, atom.varID, atom.val, atomID, assertAs);
            default:
                return AssertStatus::invalid;
        }
    }
    
    bool check() {
        // defensive scan: a variable whose bounds cross (lower > upper) makes the
        // system trivially infeasible. This can happen when the caller keeps
        // asserting after a conflict instead of backtracking first.
        for (const auto& [id, vs] : vars) {
            if (vs.hasLower && vs.hasUpper && vs.lowerLimit > vs.upperLimit) {
                conflictCore = {{vs.lowerSign, vs.lowerReason}, {vs.upperSign, vs.upperReason}};
                return false;
            }
        }
        flushUpdates();

        while (true) {
            int rowIdx = -1;
            VarID leverIdx = 0;
            bool isBasicTooHigh = false;

            if (!findPivot(rowIdx, leverIdx, isBasicTooHigh)) {
                recordConflict(Table[rowIdx], isBasicTooHigh);
                return false;
            }
            if (rowIdx == -1) return true;

            const VarState& basicState = vars[Table[rowIdx].basicVar];
            pivot(rowIdx, leverIdx, isBasicTooHigh ? basicState.upperLimit : basicState.lowerLimit);
        }
    }

    bool saveCheckpoint(){
        trailLim.push_back(static_cast<unsigned>(trail.size()));
        return true;
    }

    bool backtrack(unsigned numLevels) {
        
        if (numLevels == 0) return true;
        if (numLevels > trailLim.size()) return false;

        unsigned targetSize = trailLim[trailLim.size() - numLevels];    //expected target size of undo stack

        trailLim.resize(trailLim.size() - numLevels);   // reducing the size of the checkpoints list

        while (trail.size() > targetSize) {
            const BoundUndo& u = trail.back();
            VarState& v = vars[u.var];

            if (u.backtrackUpper) {
                v.hasUpper    = u.prevHasBound;
                v.upperLimit  = u.prevLimit;
                v.upperReason = u.prevReason;
                v.upperSign   = u.prevSign;
            } else {
                v.hasLower    = u.prevHasBound;
                v.lowerLimit  = u.prevLimit;
                v.lowerReason = u.prevReason;
                v.lowerSign   = u.prevSign;
            }
            trail.pop_back();
        }

        conflictCore.clear();
        return true;
    }

    std::vector<std::pair<bool, AtomID>> getUnsatCore(){
        return conflictCore;
    }

    std::vector<Num> getVals() {
        // materialize rows for declared vars that were never asserted, so the
        // returned model covers the full declared system (not just touched vars)
        for (VarID id = 0; id < static_cast<VarID>(varList.size()); ++id)
            loadVar(id);
        flushUpdates();
        std::vector<Num> res(varList.size(), 0);
        for (const auto& [id, state] : vars) {
            res[id] = state.val;
        }
        return res;
    }

};