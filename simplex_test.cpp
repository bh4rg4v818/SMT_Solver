// ============================================================================
// simplex_test.cpp
//
// Unit test suite for the CDCL(T) Simplex Theory Solver (Theory_4.h).
// Executes each test case independently, prints a summary to stdout, and
// writes structured results to "simple_test_results.csv".
//
// Compile & run:
//   g++ -std=c++17 -Wall -Wextra -g simplex_test.cpp -o simplex_test
//   ./simplex_test
// ============================================================================

#include <chrono>
#include <cmath>
#include <fstream>
#include <functional>
#include <initializer_list>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

#include "Theory.h"

namespace {

// Tolerance used when verifying floating-point model values returned by getVals()
constexpr double TOL = 1e-6;

// Output CSV filename for structured test results
const std::string RESULTS_CSV = "simple_test_results.csv";

// Record representing the outcome of a single test case
struct TestResult {
    std::string name;
    bool passed;
    long long durationUs;
    std::string details;
};

// Lightweight assertion helper: throws on failure so the runner can catch it,
// record the failure in the CSV, and continue executing remaining tests.
void expect(bool condition, const std::string& message) {
    if (!condition) {
        throw std::runtime_error(message);
    }
}

// Floating-point equality check within tolerance
bool approxEq(Num a, Num b, Num eps = TOL) {
    return std::abs(a - b) <= eps;
}

// Registers a new non-basic (decision) variable in the global varList
VarID addNonBasicVar() {
    VarID id = static_cast<VarID>(varList.size());
    varList.emplace_back();
    varList.back().isBasic = false;
    return id;
}

// Registers a new basic (slack/linear combination) variable in the global varList
VarID addBasicVar(std::initializer_list<std::pair<VarID, Num>> terms) {
    VarID id = static_cast<VarID>(varList.size());
    varList.emplace_back();
    varList.back().isBasic = true;
    varList.back().lc = {terms.begin(), terms.end()};
    return id;
}

// Registers a new relational atom (varID <op> val) in the global atomList
AtomID addAtom(VarID varID, Rel op, Num val) {
    AtomID id = static_cast<AtomID>(atomList.size());
    atomList.emplace_back();
    atomList.back().varID = varID;
    atomList.back().op = op;
    atomList.back().val = val;
    return id;
}

// Clears global variable and atom tables between isolated test cases
void resetGlobals() {
    varList.clear();
    atomList.clear();
}

// Escapes a string field for safe RFC-4180 CSV output
std::string escapeCsv(const std::string& field) {
    bool needsQuotes = field.find_first_of(",\"\n\r") != std::string::npos;
    if (!needsQuotes) return field;

    std::string escaped = "\"";
    for (char c : field) {
        if (c == '"') escaped += "\"\"";
        else escaped += c;
    }
    escaped += "\"";
    return escaped;
}

// Writes all collected test results to simple_test_results.csv
bool writeResultsToCsv(const std::vector<TestResult>& results, const std::string& filename) {
    std::ofstream out(filename);
    if (!out.is_open()) {
        std::cerr << "[ERROR] Failed to open " << filename << " for writing.\n";
        return false;
    }

    out << "test_name,status,duration_us,details\n";
    for (const auto& r : results) {
        out << escapeCsv(r.name) << ","
            << (r.passed ? "PASS" : "FAIL") << ","
            << r.durationUs << ","
            << escapeCsv(r.details) << "\n";
    }
    return true;
}

// Executes a single test function, measures runtime, and records PASS/FAIL
void runTest(const std::string& name, const std::function<void()>& testFn, std::vector<TestResult>& results) {
    auto start = std::chrono::steady_clock::now();
    try {
        testFn();
        auto end = std::chrono::steady_clock::now();
        long long us = std::chrono::duration_cast<std::chrono::microseconds>(end - start).count();
        results.push_back({name, true, us, "OK"});
        std::cout << "[PASS] " << name << " (" << us << " us)\n";
    } catch (const std::exception& ex) {
        auto end = std::chrono::steady_clock::now();
        long long us = std::chrono::duration_cast<std::chrono::microseconds>(end - start).count();
        results.push_back({name, false, us, ex.what()});
        std::cout << "[FAIL] " << name << " (" << us << " us): " << ex.what() << "\n";
    } catch (...) {
        auto end = std::chrono::steady_clock::now();
        long long us = std::chrono::duration_cast<std::chrono::microseconds>(end - start).count();
        results.push_back({name, false, us, "Unknown exception"});
        std::cout << "[FAIL] " << name << " (" << us << " us): Unknown exception\n";
    }
}

// ============================================================================
// Test 1: Basic SAT system requiring Simplex pivots
// System:
//   x >= 0, y >= 0
//   s1 = x + y >= 5
//   -1 <= s2 = 2x - y <= 1
// Verifies that check() converges via pivoting and getVals() returns a model
// satisfying all constraints and linear definitions.
// ============================================================================
void testBasicSatWithPivots() {
    resetGlobals();
    VarID x  = addNonBasicVar();
    VarID y  = addNonBasicVar();
    VarID s1 = addBasicVar({{x, 1.0}, {y, 1.0}});   // s1 = x + y
    VarID s2 = addBasicVar({{x, 2.0}, {y, -1.0}});  // s2 = 2x - y

    AtomID a0 = addAtom(x,  Rel::GE,  0.0);
    AtomID a1 = addAtom(y,  Rel::GE,  0.0);
    AtomID a2 = addAtom(s1, Rel::GE,  5.0);
    AtomID a3 = addAtom(s2, Rel::LE,  1.0);
    AtomID a4 = addAtom(s2, Rel::GE, -1.0);

    Simplex solver;
    expect(solver.assertAtom(a0, true) == AssertStatus::ok, "a0 assert failed");
    expect(solver.assertAtom(a1, true) == AssertStatus::ok, "a1 assert failed");
    expect(solver.assertAtom(a2, true) == AssertStatus::ok, "a2 assert failed");
    expect(solver.assertAtom(a3, true) == AssertStatus::ok, "a3 assert failed");
    expect(solver.assertAtom(a4, true) == AssertStatus::ok, "a4 assert failed");

    expect(solver.check() == true, "Expected SAT from check()");

    auto vals = solver.getVals();
    expect(vals[x] >= -TOL, "x violated x >= 0");
    expect(vals[y] >= -TOL, "y violated y >= 0");
    expect(approxEq(vals[s1], vals[x] + vals[y]), "s1 != x + y");
    expect(approxEq(vals[s2], 2.0 * vals[x] - vals[y]), "s2 != 2x - y");
    expect(vals[s1] >= 5.0 - TOL, "s1 violated s1 >= 5");
    expect(vals[s2] <= 1.0 + TOL && vals[s2] >= -1.0 - TOL, "s2 violated -1 <= s2 <= 1");
}

// ============================================================================
// Test 2: Immediate trivial bound conflict in assertAtom()
// System:
//   x >= 10, x <= 5
// Verifies that tightenBound() catches lowerLimit > upperLimit immediately
// without waiting for check(), and populates a 2-atom UNSAT core.
// ============================================================================
void testTrivialConflict() {
    resetGlobals();
    VarID x = addNonBasicVar();

    AtomID a0 = addAtom(x, Rel::GE, 10.0);
    AtomID a1 = addAtom(x, Rel::LE,  5.0);

    Simplex solver;
    expect(solver.assertAtom(a0, true) == AssertStatus::ok, "a0 should succeed");
    expect(solver.assertAtom(a1, true) == AssertStatus::conflict, "a1 should trigger conflict");

    auto core = solver.getUnsatCore();
    expect(core.size() == 2, "Expected 2 atoms in trivial conflict core");
}

// ============================================================================
// Test 3: Multi-row UNSAT detected during check() + UNSAT core extraction
// System:
//   x >= 0, y >= 0
//   s1 = x + y <= 3
//   s2 = x + 2y >= 7
// Since x >= 0 and x + y <= 3 imply x + 2y <= 6, the system is UNSAT.
// Verifies that check() returns false and recordConflict() populates the core.
// ============================================================================
void testSimplexUnsatAndCore() {
    resetGlobals();
    VarID x  = addNonBasicVar();
    VarID y  = addNonBasicVar();
    VarID s1 = addBasicVar({{x, 1.0}, {y, 1.0}});  // x + y
    VarID s2 = addBasicVar({{x, 1.0}, {y, 2.0}});  // x + 2y

    AtomID a0 = addAtom(x,  Rel::GE, 0.0);
    AtomID a1 = addAtom(y,  Rel::GE, 0.0);
    AtomID a2 = addAtom(s1, Rel::LE, 3.0);
    AtomID a3 = addAtom(s2, Rel::GE, 7.0);

    Simplex solver;
    expect(solver.assertAtom(a0, true) == AssertStatus::ok, "a0 assert failed");
    expect(solver.assertAtom(a1, true) == AssertStatus::ok, "a1 assert failed");
    expect(solver.assertAtom(a2, true) == AssertStatus::ok, "a2 assert failed");
    expect(solver.assertAtom(a3, true) == AssertStatus::ok, "a3 assert failed");

    expect(solver.check() == false, "Expected UNSAT from check()");

    auto core = solver.getUnsatCore();
    expect(!core.empty(), "Expected non-empty UNSAT core");
}

// ============================================================================
// Test 4: Strict inequalities (<, >) handled via NEGL offset
// Part A: x >= 2 and x < 2 -> immediate conflict
// Part B: x > 2 and x < 3  -> SAT with 2 < x < 3
// Verifies that NEGL (1e-9) separates strict bounds from non-strict bounds
// while remaining distinct from floating-point NOISE (1e-12).
// ============================================================================
void testStrictInequalities() {
    resetGlobals();
    VarID x = addNonBasicVar();

    AtomID aGe2 = addAtom(x, Rel::GE, 2.0);
    AtomID aLt2 = addAtom(x, Rel::LT, 2.0);
    AtomID aGt2 = addAtom(x, Rel::GT, 2.0);
    AtomID aLt3 = addAtom(x, Rel::LT, 3.0);

    // Part A: x >= 2 AND x < 2 -> conflict
    {
        Simplex solver;
        expect(solver.assertAtom(aGe2, true) == AssertStatus::ok, "x >= 2 should succeed");
        expect(solver.assertAtom(aLt2, true) == AssertStatus::conflict, "x < 2 should conflict with x >= 2");
    }

    // Part B: x > 2 AND x < 3 -> SAT
    {
        Simplex solver;
        expect(solver.assertAtom(aGt2, true) == AssertStatus::ok, "x > 2 should succeed");
        expect(solver.assertAtom(aLt3, true) == AssertStatus::ok, "x < 3 should succeed");
        expect(solver.check() == true, "Expected SAT for 2 < x < 3");

        auto vals = solver.getVals();
        expect(vals[x] > 2.0 && vals[x] < 3.0, "x not strictly between 2 and 3");
    }
}

// ============================================================================
// Test 5: Negated atoms (assertAs = false)
// System:
//   NOT(x <= 5)  ==>  x > 5
//   x <= 4
// Verifies negateOp() translation and checks that the conflict core records
// the negated atom with sign == false.
// ============================================================================
void testNegatedAtoms() {
    resetGlobals();
    VarID x = addNonBasicVar();

    AtomID aLe5 = addAtom(x, Rel::LE, 5.0);  // negated => x > 5
    AtomID aLe4 = addAtom(x, Rel::LE, 4.0);

    Simplex solver;
    expect(solver.assertAtom(aLe5, false) == AssertStatus::ok, "NOT(x <= 5) should succeed");
    expect(solver.assertAtom(aLe4, true) == AssertStatus::conflict, "x <= 4 should conflict with x > 5");

    auto core = solver.getUnsatCore();
    expect(core.size() == 2, "Expected 2 atoms in conflict core");

    bool sawNegatedA0 = false;
    for (const auto& [sign, id] : core) {
        if (id == aLe5 && sign == false) sawNegatedA0 = true;
    }
    expect(sawNegatedA0, "Negated atom sign (false) not preserved in conflict core");
}

// ============================================================================
// Test 6: Checkpointing and backtracking (single-level & multi-level)
// Level 0: x >= 0, y >= 0, x + y >= 2         (SAT)
// Level 1: x <= 1                             (SAT)
// Level 2: y <= 0.5                           (UNSAT)
// Backtrack 1 level -> assert y >= 1          (SAT, x <= 1 still active)
// Backtrack 1 level -> assert x >= 5          (SAT, x <= 1 undone)
// Extra backtrack past Level 0                (returns false)
// ============================================================================
void testCheckpointsAndBacktrack() {
    resetGlobals();
    VarID x  = addNonBasicVar();
    VarID y  = addNonBasicVar();
    VarID s1 = addBasicVar({{x, 1.0}, {y, 1.0}});

    AtomID aXGe0  = addAtom(x,  Rel::GE, 0.0);
    AtomID aYGe0  = addAtom(y,  Rel::GE, 0.0);
    AtomID aS1Ge2 = addAtom(s1, Rel::GE, 2.0);
    AtomID aXLe1  = addAtom(x,  Rel::LE, 1.0);
    AtomID aYLe05 = addAtom(y,  Rel::LE, 0.5);
    AtomID aYGe1  = addAtom(y,  Rel::GE, 1.0);
    AtomID aXGe5  = addAtom(x,  Rel::GE, 5.0);

    Simplex solver;
    // Level 0 assertions
    expect(solver.assertAtom(aXGe0, true) == AssertStatus::ok, "L0 x >= 0 failed");
    expect(solver.assertAtom(aYGe0, true) == AssertStatus::ok, "L0 y >= 0 failed");
    expect(solver.assertAtom(aS1Ge2, true) == AssertStatus::ok, "L0 s1 >= 2 failed");
    expect(solver.check() == true, "L0 expected SAT");

    // Level 1 decision: x <= 1
    expect(solver.saveCheckpoint(), "saveCheckpoint L1 failed");
    expect(solver.assertAtom(aXLe1, true) == AssertStatus::ok, "L1 x <= 1 failed");
    expect(solver.check() == true, "L1 expected SAT");

    // Level 2 decision: y <= 0.5 (causes conflict with x <= 1 and x + y >= 2)
    expect(solver.saveCheckpoint(), "saveCheckpoint L2 failed");
    expect(solver.assertAtom(aYLe05, true) == AssertStatus::ok, "L2 y <= 0.5 failed");
    expect(solver.check() == false, "L2 expected UNSAT");
    expect(!solver.getUnsatCore().empty(), "L2 expected non-empty UNSAT core");

    // Backtrack 1 level (removes y <= 0.5, retains x <= 1, clears conflictCore)
    expect(solver.backtrack(1), "backtrack(1) to L1 failed");
    expect(solver.getUnsatCore().empty(), "conflictCore should be cleared after backtrack");
    expect(solver.assertAtom(aYGe1, true) == AssertStatus::ok, "L1 y >= 1 failed");
    expect(solver.check() == true, "L1 after backtrack expected SAT");

    auto vals = solver.getVals();
    expect(vals[x] <= 1.0 + TOL, "x <= 1 should still hold at L1");
    expect(vals[y] >= 1.0 - TOL, "y >= 1 should hold at L1");
    expect(vals[x] + vals[y] >= 2.0 - TOL, "x + y >= 2 should hold at L1");

    // Backtrack 1 more level to Level 0 (removes x <= 1 and y >= 1)
    expect(solver.backtrack(1), "backtrack(1) to L0 failed");
    expect(solver.assertAtom(aXGe5, true) == AssertStatus::ok, "L0 x >= 5 failed");
    expect(solver.check() == true, "L0 with x >= 5 expected SAT");

    vals = solver.getVals();
    expect(vals[x] >= 5.0 - TOL, "x >= 5 should hold at L0");

    // Backtracking past Level 0 must fail cleanly
    expect(solver.backtrack(1) == false, "backtrack past Level 0 should return false");
}

// ============================================================================
// Test 7: Equality (Rel::EQ) and nested basic variable definitions
// System:
//   s1 = x + y      = 4
//   s2 = s1 + x     = 7   (expanded by loadVar() to 2x + y = 7)
// Unique solution: x = 3, y = 1, s1 = 4, s2 = 7.
// Verifies Rel::EQ dual-bound tightening and recursive substitution in loadVar().
// ============================================================================
void testEqualityAndNestedBasicVars() {
    resetGlobals();
    VarID x  = addNonBasicVar();
    VarID y  = addNonBasicVar();
    VarID s1 = addBasicVar({{x, 1.0}, {y, 1.0}});   // s1 = x + y
    VarID s2 = addBasicVar({{s1, 1.0}, {x, 1.0}});  // s2 = s1 + x = 2x + y

    AtomID a0 = addAtom(s1, Rel::EQ, 4.0);
    AtomID a1 = addAtom(s2, Rel::EQ, 7.0);

    Simplex solver;
    expect(solver.assertAtom(a0, true) == AssertStatus::ok, "s1 == 4 failed");
    expect(solver.assertAtom(a1, true) == AssertStatus::ok, "s2 == 7 failed");
    expect(solver.check() == true, "Expected SAT for unique linear system");

    auto vals = solver.getVals();
    expect(approxEq(vals[x],  3.0), "Expected x == 3");
    expect(approxEq(vals[y],  1.0), "Expected y == 1");
    expect(approxEq(vals[s1], 4.0), "Expected s1 == 4");
    expect(approxEq(vals[s2], 7.0), "Expected s2 == 7");
}

}  // namespace

int main() {
    std::vector<TestResult> results;

    // Run all test cases; failures are captured per test so every test executes
    runTest("testBasicSatWithPivots",         testBasicSatWithPivots,         results);
    runTest("testTrivialConflict",            testTrivialConflict,            results);
    runTest("testSimplexUnsatAndCore",        testSimplexUnsatAndCore,        results);
    runTest("testStrictInequalities",         testStrictInequalities,         results);
    runTest("testNegatedAtoms",               testNegatedAtoms,               results);
    runTest("testCheckpointsAndBacktrack",    testCheckpointsAndBacktrack,    results);
    runTest("testEqualityAndNestedBasicVars", testEqualityAndNestedBasicVars, results);

    // Export results to CSV
    bool wroteCsv = writeResultsToCsv(results, RESULTS_CSV);

    int passedCount = 0;
    for (const auto& r : results) {
        if (r.passed) ++passedCount;
    }

    std::cout << "\nSummary: " << passedCount << "/" << results.size() << " tests passed.";
    if (wroteCsv) {
        std::cout << " Results written to " << RESULTS_CSV << ".";
    }
    std::cout << "\n";

    return (passedCount == static_cast<int>(results.size()) && wroteCsv) ? 0 : 1;
}
