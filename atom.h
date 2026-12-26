#pragma once
#include "imports.h"

enum class Rel : uint8_t {
    Invalid,
    EQ,
    NE,
    LT,
    LE,
    GT,
    GE
};

enum class AssertStatus : uint8_t { ok, conflict, invalid };

struct Atom {
    VarID varID;
    Rel op = Rel::Invalid;
    Num val;
};

struct Var{
    bool isBasic = false;
    std::map<VarID, Num> lc;
};

std::vector<Atom> atomList;
std::vector<Var> varList;