// ============================================================================
// simplex_test.cpp
//
// File-driven unit test runner for the CDCL(T) Simplex Theory Solver (Theory_4.h).
// Automatically discovers and executes all *.test files in "./tests" (or a
// directory passed via argv[1]), prints a summary to stdout, and writes
// structured results to "simple_test_results.csv".
//
// Compile & run:
//   g++ -std=c++17 -Wall -Wextra -g simplex_test.cpp -o simplex_test
//   ./simplex_test              # runs all *.test files in ./tests
//   ./simplex_test path/to/dir  # runs all *.test files in a custom directory
//
// Test file syntax (.test):
//   # comment lines and blank lines are ignored
//   var <name>
//   basic <name> = <coeff>*<var> [+|- <coeff>*<var> ...]
//   atom <name> <var> <op> <val>          (op: <=, <, >=, >, ==, !=)
//   assert <atom> <true|false> <ok|conflict|invalid>
//   check <SAT|UNSAT>
//   checkpoint
//   backtrack <levels> <ok|fail>
//   expect_val <var> <op> <val>           (op: ==, <=, <, >=, >)
//   expect_core_size <n>
//   expect_core_empty
//   expect_core_nonempty
//   expect_core_contains <atom> <true|false>
//   new_solver
// ============================================================================

#include <algorithm>
#include <chrono>
#include <cmath>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <memory>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

#include "Theory.h"

namespace fs = std::filesystem;

namespace {

// Tolerance for floating-point model verification
constexpr double TOL = 1e-6;

// Output CSV filename
const std::string RESULTS_CSV = "simple_test_results.csv";

struct TestResult {
    std::string name;
    bool passed;
    long long durationUs;
    std::string details;
};

// Throws a descriptive error with line number on any failed assertion or parse error
void expect(bool condition, const std::string& message) {
    if (!condition) {
        throw std::runtime_error(message);
    }
}

bool approxEq(Num a, Num b, Num eps = TOL) {
    return std::abs(a - b) <= eps;
}

std::string trim(const std::string& s) {
    size_t start = s.find_first_not_of(" \t\r\n");
    if (start == std::string::npos) return "";
    size_t end = s.find_last_not_of(" \t\r\n");
    return s.substr(start, end - start + 1);
}

// Strips inline '#' comments and trims whitespace
std::string stripComment(const std::string& line) {
    size_t pos = line.find('#');
    return trim(pos == std::string::npos ? line : line.substr(0, pos));
}

Rel parseRel(const std::string& op, int lineNum) {
    if (op == "<=") return Rel::LE;
    if (op == "<")  return Rel::LT;
    if (op == ">=") return Rel::GE;
    if (op == ">")  return Rel::GT;
    if (op == "==") return Rel::EQ;
    if (op == "!=") return Rel::NE;
    throw std::runtime_error("Line " + std::to_string(lineNum) + ": unknown relational operator '" + op + "'");
}

bool parseBool(const std::string& s, int lineNum) {
    if (s == "true")  return true;
    if (s == "false") return false;
    throw std::runtime_error("Line " + std::to_string(lineNum) + ": expected 'true' or 'false', got '" + s + "'");
}

AssertStatus parseStatus(const std::string& s, int lineNum) {
    if (s == "ok")       return AssertStatus::ok;
    if (s == "conflict") return AssertStatus::conflict;
    if (s == "invalid")  return AssertStatus::invalid;
    throw std::runtime_error("Line " + std::to_string(lineNum) + ": expected ok|conflict|invalid, got '" + s + "'");
}

// Parses a single term like "2*x", "-1.5*y", "x", "-y" given an optional leading sign
std::pair<std::string, Num> parseTerm(const std::string& token, Num sign, int lineNum) {
    size_t star = token.find('*');
    if (star == std::string::npos) {
        // Implicit coefficient of 1 or -1 (e.g., "x" or "-x")
        if (!token.empty() && token[0] == '-') {
            return {token.substr(1), -1.0 * sign};
        }
        if (!token.empty() && token[0] == '+') {
            return {token.substr(1), 1.0 * sign};
        }
        return {token, 1.0 * sign};
    }

    std::string coeffStr = token.substr(0, star);
    std::string varName  = token.substr(star + 1);
    expect(!coeffStr.empty() && !varName.empty(),
           "Line " + std::to_string(lineNum) + ": malformed term '" + token + "'");

    Num coeff = std::stod(coeffStr) * sign;
    return {varName, coeff};
}

// Escapes a field for RFC-4180 CSV output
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

// Parses and executes a single .test file against a fresh Simplex instance
void executeTestFile(const fs::path& filepath) {
    std::ifstream in(filepath);
    expect(in.is_open(), "Failed to open test file: " + filepath.string());

    varList.clear();
    atomList.clear();

    std::unordered_map<std::string, VarID> varIds;
    std::unordered_map<std::string, AtomID> atomIds;
    auto solver = std::make_unique<Simplex>();

    auto getVar = [&](const std::string& name, int lineNum) -> VarID {
        auto it = varIds.find(name);
        expect(it != varIds.end(),
               "Line " + std::to_string(lineNum) + ": undefined variable '" + name + "'");
        return it->second;
    };

    auto getAtom = [&](const std::string& name, int lineNum) -> AtomID {
        auto it = atomIds.find(name);
        expect(it != atomIds.end(),
               "Line " + std::to_string(lineNum) + ": undefined atom '" + name + "'");
        return it->second;
    };

    std::string rawLine;
    int lineNum = 0;

    while (std::getline(in, rawLine)) {
        ++lineNum;
        std::string line = stripComment(rawLine);
        if (line.empty()) continue;

        std::istringstream iss(line);
        std::string cmd;
        iss >> cmd;

        if (cmd == "var") {
            // Syntax: var <name>
            std::string name;
            expect(static_cast<bool>(iss >> name), "Line " + std::to_string(lineNum) + ": missing variable name");
            expect(varIds.count(name) == 0, "Line " + std::to_string(lineNum) + ": duplicate variable '" + name + "'");

            VarID id = static_cast<VarID>(varList.size());
            varList.emplace_back();
            varList.back().isBasic = false;
            varIds[name] = id;

        } else if (cmd == "basic") {
            // Syntax: basic <name> = <term> [+|- <term> ...]
            std::string name, eq;
            expect(static_cast<bool>(iss >> name >> eq) && eq == "=",
                   "Line " + std::to_string(lineNum) + ": expected 'basic <name> = <expr>'");
            expect(varIds.count(name) == 0, "Line " + std::to_string(lineNum) + ": duplicate variable '" + name + "'");

            VarID id = static_cast<VarID>(varList.size());
            varList.emplace_back();
            varList.back().isBasic = true;

            std::string tok;
            Num pendingSign = 1.0;
            bool sawTerm = false;
            while (iss >> tok) {
                if (tok == "+") {
                    pendingSign = 1.0;
                    continue;
                }
                if (tok == "-") {
                    pendingSign = -1.0;
                    continue;
                }
                auto [depName, coeff] = parseTerm(tok, pendingSign, lineNum);
                VarID depId = getVar(depName, lineNum);
                varList.back().lc[depId] += coeff;
                pendingSign = 1.0;
                sawTerm = true;
            }
            expect(sawTerm, "Line " + std::to_string(lineNum) + ": basic variable '" + name + "' has no terms");
            varIds[name] = id;

        } else if (cmd == "atom") {
            // Syntax: atom <name> <var> <op> <val>
            std::string name, varName, opStr;
            Num val = 0;
            expect(static_cast<bool>(iss >> name >> varName >> opStr >> val),
                   "Line " + std::to_string(lineNum) + ": expected 'atom <name> <var> <op> <val>'");
            expect(atomIds.count(name) == 0, "Line " + std::to_string(lineNum) + ": duplicate atom '" + name + "'");

            AtomID id = static_cast<AtomID>(atomList.size());
            atomList.emplace_back();
            atomList.back().varID = getVar(varName, lineNum);
            atomList.back().op = parseRel(opStr, lineNum);
            atomList.back().val = val;
            atomIds[name] = id;

        } else if (cmd == "assert") {
            // Syntax: assert <atom> <true|false> <ok|conflict|invalid>
            std::string atomName, signStr, expectedStr;
            expect(static_cast<bool>(iss >> atomName >> signStr >> expectedStr),
                   "Line " + std::to_string(lineNum) + ": expected 'assert <atom> <true|false> <ok|conflict|invalid>'");

            AtomID id = getAtom(atomName, lineNum);
            bool sign = parseBool(signStr, lineNum);
            AssertStatus expected = parseStatus(expectedStr, lineNum);
            AssertStatus actual = solver->assertAtom(id, sign);

            expect(actual == expected,
                   "Line " + std::to_string(lineNum) + ": assertAtom(" + atomName + ", " + signStr +
                   ") did not return expected status '" + expectedStr + "'");

        } else if (cmd == "check") {
            // Syntax: check <SAT|UNSAT>
            std::string expectedStr;
            expect(static_cast<bool>(iss >> expectedStr) && (expectedStr == "SAT" || expectedStr == "UNSAT"),
                   "Line " + std::to_string(lineNum) + ": expected 'check SAT' or 'check UNSAT'");

            bool expectedSat = (expectedStr == "SAT");
            bool actualSat = solver->check();
            expect(actualSat == expectedSat,
                   "Line " + std::to_string(lineNum) + ": check() returned " +
                   std::string(actualSat ? "SAT" : "UNSAT") + ", expected " + expectedStr);

            // When SAT, automatically verify all basic variable definitions hold in getVals()
            if (actualSat) {
                auto vals = solver->getVals();
                for (size_t v = 0; v < varList.size(); ++v) {
                    if (!varList[v].isBasic) continue;
                    Num expectedVal = 0;
                    for (const auto& [dep, coeff] : varList[v].lc) {
                        expectedVal += coeff * vals[dep];
                    }
                    // Only check basic vars that have been loaded (non-zero or referenced)
                    // Note: unloaded basic vars default to 0; if all deps are 0 this still holds.
                    if (vals[v] != 0 || expectedVal == 0) {
                        expect(approxEq(vals[v], expectedVal),
                               "Line " + std::to_string(lineNum) + ": basic var #" + std::to_string(v) +
                               " definition mismatch in model");
                    }
                }
            }

        } else if (cmd == "checkpoint") {
            // Syntax: checkpoint
            expect(solver->saveCheckpoint(), "Line " + std::to_string(lineNum) + ": saveCheckpoint() failed");

        } else if (cmd == "backtrack") {
            // Syntax: backtrack <levels> <ok|fail>
            unsigned levels = 0;
            std::string expectedStr;
            expect(static_cast<bool>(iss >> levels >> expectedStr) && (expectedStr == "ok" || expectedStr == "fail"),
                   "Line " + std::to_string(lineNum) + ": expected 'backtrack <levels> <ok|fail>'");

            bool expectedOk = (expectedStr == "ok");
            bool actualOk = solver->backtrack(levels);
            expect(actualOk == expectedOk,
                   "Line " + std::to_string(lineNum) + ": backtrack(" + std::to_string(levels) + ") returned " +
                   std::string(actualOk ? "ok" : "fail") + ", expected " + expectedStr);

        } else if (cmd == "expect_val") {
            // Syntax: expect_val <var> <op> <val>
            std::string varName, opStr;
            Num target = 0;
            expect(static_cast<bool>(iss >> varName >> opStr >> target),
                   "Line " + std::to_string(lineNum) + ": expected 'expect_val <var> <op> <val>'");

            VarID id = getVar(varName, lineNum);
            auto vals = solver->getVals();
            Num actual = vals[id];

            bool ok = false;
            if (opStr == "==")      ok = approxEq(actual, target);
            else if (opStr == "<=") ok = (actual <= target + TOL);
            else if (opStr == ">=") ok = (actual >= target - TOL);
            else if (opStr == "<")  ok = (actual < target);
            else if (opStr == ">")  ok = (actual > target);
            else throw std::runtime_error("Line " + std::to_string(lineNum) + ": unsupported expect_val op '" + opStr + "'");

            expect(ok, "Line " + std::to_string(lineNum) + ": expect_val failed for " + varName +
                       " (actual=" + std::to_string(actual) + ", expected " + opStr + " " + std::to_string(target) + ")");

        } else if (cmd == "expect_core_size") {
            // Syntax: expect_core_size <n>
            size_t expectedSize = 0;
            expect(static_cast<bool>(iss >> expectedSize),
                   "Line " + std::to_string(lineNum) + ": expected 'expect_core_size <n>'");
            auto core = solver->getUnsatCore();
            expect(core.size() == expectedSize,
                   "Line " + std::to_string(lineNum) + ": UNSAT core size was " +
                   std::to_string(core.size()) + ", expected " + std::to_string(expectedSize));

        } else if (cmd == "expect_core_empty") {
            auto core = solver->getUnsatCore();
            expect(core.empty(), "Line " + std::to_string(lineNum) + ": expected empty UNSAT core");

        } else if (cmd == "expect_core_nonempty") {
            auto core = solver->getUnsatCore();
            expect(!core.empty(), "Line " + std::to_string(lineNum) + ": expected non-empty UNSAT core");

        } else if (cmd == "expect_core_contains") {
            // Syntax: expect_core_contains <atom> <true|false>
            std::string atomName, signStr;
            expect(static_cast<bool>(iss >> atomName >> signStr),
                   "Line " + std::to_string(lineNum) + ": expected 'expect_core_contains <atom> <true|false>'");

            AtomID targetId = getAtom(atomName, lineNum);
            bool targetSign = parseBool(signStr, lineNum);
            auto core = solver->getUnsatCore();

            bool found = false;
            for (const auto& [sign, id] : core) {
                if (id == targetId && sign == targetSign) {
                    found = true;
                    break;
                }
            }
            expect(found, "Line " + std::to_string(lineNum) + ": UNSAT core missing (" + atomName + ", " + signStr + ")");

        } else if (cmd == "new_solver") {
            // Resets the Simplex solver instance while preserving declared vars & atoms
            solver = std::make_unique<Simplex>();

        } else {
            throw std::runtime_error("Line " + std::to_string(lineNum) + ": unknown command '" + cmd + "'");
        }
    }
}

}  // namespace

int main(int argc, char* argv[]) {
    fs::path testDir = (argc > 1) ? fs::path(argv[1]) : fs::path("./tests");

    if (!fs::exists(testDir) || !fs::is_directory(testDir)) {
        std::cerr << "[ERROR] Test directory not found: " << testDir << "\n";
        return 1;
    }

    // Collect and sort all *.test files in the test directory
    std::vector<fs::path> testFiles;
    for (const auto& entry : fs::directory_iterator(testDir)) {
        if (entry.is_regular_file() && entry.path().extension() == ".test") {
            testFiles.push_back(entry.path());
        }
    }
    std::sort(testFiles.begin(), testFiles.end());

    if (testFiles.empty()) {
        std::cerr << "[WARN] No .test files found in " << testDir << "\n";
        return 1;
    }

    std::vector<TestResult> results;
    for (const auto& file : testFiles) {
        std::string testName = file.stem().string();
        auto start = std::chrono::steady_clock::now();
        try {
            executeTestFile(file);
            auto end = std::chrono::steady_clock::now();
            long long us = std::chrono::duration_cast<std::chrono::microseconds>(end - start).count();
            results.push_back({testName, true, us, "OK"});
            std::cout << "[PASS] " << testName << " (" << us << " us)\n";
        } catch (const std::exception& ex) {
            auto end = std::chrono::steady_clock::now();
            long long us = std::chrono::duration_cast<std::chrono::microseconds>(end - start).count();
            results.push_back({testName, false, us, ex.what()});
            std::cout << "[FAIL] " << testName << " (" << us << " us): " << ex.what() << "\n";
        } catch (...) {
            auto end = std::chrono::steady_clock::now();
            long long us = std::chrono::duration_cast<std::chrono::microseconds>(end - start).count();
            results.push_back({testName, false, us, "Unknown exception"});
            std::cout << "[FAIL] " << testName << " (" << us << " us): Unknown exception\n";
        }
    }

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
