#pragma once
#include <cstdint>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
#include <map>
#include <unordered_map>
#include <unordered_set>

using VarID    = uint32_t;
using AtomID   = uint32_t;
using ClauseID = uint32_t;
using Lit      = uint32_t;  // using 31 bits for atomId and the last bit to check if it is true or false

constexpr ClauseID NO_REASON = std::numeric_limits<ClauseID>::max();

inline Lit    makeLit(AtomID atom, bool negated = false) { return (atom << 1) | static_cast<uint32_t>(negated); }
inline AtomID atomOf(Lit l)                               { return l >> 1; }
inline bool   isNegated(Lit l)                            { return l & 1u; }
inline Lit    negateLit(Lit l)                            { return l ^ 1u; }

// ---------------------------------------------------------------------------
// Exact rational arithmetic. num/den with den > 0, always kept in lowest terms.
// Intermediates use 128-bit so products of int64 coefficients don't overflow;
// if a result no longer fits in int64 we fail loudly instead of silently
// corrupting the simplex.
// ---------------------------------------------------------------------------
using i128 = __int128;

inline i128 igcd(i128 a, i128 b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b) { i128 t = a % b; a = b; b = t; }
    return a;
}

struct Rat {
    long long num = 0;
    long long den = 1;

    Rat() = default;
    Rat(long long n) : num(n), den(1) {}
    Rat(long long n, long long d) {
        if (d == 0) throw std::domain_error("Rat: zero denominator");
        if (d < 0) { n = -n; d = -d; }
        long long g = std::gcd(n, d);   // std::gcd is |gcd|, handles negative n
        if (g > 1) { n /= g; d /= g; }
        num = n; den = d;
    }

    static Rat from128(i128 n, i128 d) {
        if (d == 0) throw std::domain_error("Rat: zero denominator");
        if (d < 0) { n = -n; d = -d; }
        i128 g = igcd(n, d);
        if (g > 1) { n /= g; d /= g; }
        constexpr i128 MAXV = std::numeric_limits<long long>::max();
        if (n > MAXV || n < -MAXV || d > MAXV)
            throw std::overflow_error("Rat: value exceeds int64 range");
        Rat r; r.num = static_cast<long long>(n); r.den = static_cast<long long>(d);
        return r;
    }

    friend Rat operator+(const Rat& x, const Rat& y) {
        return from128((i128)x.num * y.den + (i128)y.num * x.den, (i128)x.den * y.den);
    }
    friend Rat operator-(const Rat& x, const Rat& y) {
        return from128((i128)x.num * y.den - (i128)y.num * x.den, (i128)x.den * y.den);
    }
    friend Rat operator*(const Rat& x, const Rat& y) {
        return from128((i128)x.num * y.num, (i128)x.den * y.den);
    }
    friend Rat operator/(const Rat& x, const Rat& y) {
        if (y.num == 0) throw std::domain_error("Rat: division by zero");
        return from128((i128)x.num * y.den, (i128)x.den * y.num);
    }
    friend Rat operator-(const Rat& x) { Rat r; r.num = -x.num; r.den = x.den; return r; }

    friend bool operator<(const Rat& x, const Rat& y)  { return (i128)x.num * y.den <  (i128)y.num * x.den; }
    friend bool operator>(const Rat& x, const Rat& y)  { return y < x; }
    friend bool operator<=(const Rat& x, const Rat& y) { return !(y < x); }
    friend bool operator>=(const Rat& x, const Rat& y) { return !(x < y); }
    friend bool operator==(const Rat& x, const Rat& y) { return x.num == y.num && x.den == y.den; }
    friend bool operator!=(const Rat& x, const Rat& y) { return !(x == y); }

    std::string str() const {
        if (den == 1) return std::to_string(num);
        return std::to_string(num) + "/" + std::to_string(den);
    }
};

// ---------------------------------------------------------------------------
// Num: an exact number a + b*eps where eps is a positive infinitesimal.
// This is the standard EPA trick: a strict bound like x < c is stored as the
// exact bound c - eps, so the simplex works with exact comparisons everywhere
// (no epsilon tolerances, no NEGL/NOISE heuristics).
// In this solver the eps part only ever comes from strict bounds; coefficient
// arithmetic keeps b == 0, so eps^2 terms can never occur (and are guarded).
// ---------------------------------------------------------------------------
struct Num {
    Rat a{0, 1};   // rational part
    Rat b{0, 1};   // infinitesimal coefficient

    Num() = default;
    Num(Rat ra, Rat rb) : a(ra), b(rb) {}
    explicit Num(Rat ra) : a(ra), b(0) {}
    Num(long long n) : a(n), b(0) {}

    friend Num operator+(const Num& x, const Num& y) { return Num(x.a + y.a, x.b + y.b); }
    friend Num operator+(const Num& x) { return x; }
    friend Num operator-(const Num& x, const Num& y) { return Num(x.a - y.a, x.b - y.b); }
    friend Num operator-(const Num& x) { return Num(-x.a, -x.b); }

    Num& operator+=(const Num& y) { return *this = *this + y; }
    Num& operator-=(const Num& y) { return *this = *this - y; }
    Num& operator*=(const Num& y) { return *this = *this * y; }
    Num& operator/=(const Num& y) { return *this = *this / y; }

    friend Num operator*(const Num& x, const Num& y) {
        if (x.b != 0 && y.b != 0)
            throw std::domain_error("Num: eps^2 product");
        return Num(x.a * y.a, x.a * y.b + x.b * y.a);
    }
    friend Num operator/(const Num& x, const Num& y) {
        if (y.b != 0)
            throw std::domain_error("Num: division by value with eps part");
        if (y.a == 0)
            throw std::domain_error("Num: division by zero");
        return Num(x.a / y.a, x.b / y.a);
    }

    friend bool operator<(const Num& x, const Num& y) {
        if (x.a != y.a) return x.a < y.a;
        return x.b < y.b;
    }
    friend bool operator>(const Num& x, const Num& y)  { return y < x; }
    friend bool operator<=(const Num& x, const Num& y) { return !(y < x); }
    friend bool operator>=(const Num& x, const Num& y) { return !(x < y); }
    friend bool operator==(const Num& x, const Num& y) { return x.a == y.a && x.b == y.b; }
    friend bool operator!=(const Num& x, const Num& y) { return !(x == y); }

    std::string str() const {
        if (b == 0) return a.str();
        if (a == 0) return (b == Rat(1) ? "eps" : (b == Rat(-1) ? "-eps" : b.str() + "*eps"));
        return a.str() + (b < 0 ? " - " : " + ") +
               ((b == Rat(1) || b == Rat(-1)) ? std::string("eps") : ((b < 0 ? -b : b).str() + "*eps"));
    }
};

// the infinitesimal: strict bounds are offset by exactly +/- EPS
inline const Num EPS = Num(Rat(0), Rat(1));
