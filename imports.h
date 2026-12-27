#pragma once
#include <bits/stdc++.h>

using Num      = double;
using VarID    = uint32_t;
using AtomID   = uint32_t;
using ClauseID = uint32_t;
using Lit      = uint32_t;  // using 31 bits for atomId and the last bit to check if it is true or false

constexpr ClauseID NO_REASON = std::numeric_limits<ClauseID>::max();

inline Lit    makeLit(AtomID atom, bool negated = false) { return (atom << 1) | static_cast<uint32_t>(negated); }
inline AtomID atomOf(Lit l)                              { return l >> 1; }
inline bool   isNegated(Lit l)                           { return l & 1u; }
inline Lit    negateLit(Lit l)                           { return l ^ 1u; }