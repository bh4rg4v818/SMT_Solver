// 1_simplex_tester.cpp -- Unit test runner for the Simplex Theory Solver (Theory.h).
// Old-style tester (restored from the pre-revamp simplex_test.cpp, now with exact
// rational arithmetic): discovers and executes all *.test files in ./simplex_tests
// (or argv[1]). Writes:
//   1. Readable test log + solver outputs -> "simplex_tests/simplex_test_output.txt"
//   2. Structured CSV results             -> "simplex_tests/simple_test_results.csv"
//
// Supported directives (old format):
//   var <name>
//   vars <N> <names...>          (compact form, one line)
//   basic <name> = c*var +/- c*var ...
//   atom <name> <var> <op> <val>   op in {<=, >=, <, >, ==, !=}
//   assert <atom> <true|false> <ok|conflict|invalid>
//   check <SAT|UNSAT>
//   checkpoint
//   backtrack <levels> <ok|fail>
//   expect_val <var> <op> <val>
//   expect_core_size <n> | expect_core_empty | expect_core_nonempty
//   expect_core_contains <atom> <true|false>
//   new_solver
//
// Compile & run:
//   g++ -std=c++17 -Wall -Wextra -O2 1_simplex_tester.cpp -o simplex_tester
//   ./simplex_tester              # runs all *.test files in ./simplex_tests
//   ./simplex_tester path/to/dir  # custom directory

#include <algorithm>
#include <chrono>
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

// Output filenames
const std::string RESULTS_CSV = "./simplex_tests/simple_test_results.csv";
const std::string OUTPUT_LOG  = "./simplex_tests/simplex_test_output.txt";

struct TestResult {
    std::string name;
    bool passed;
    long long durationUs;
    std::vector<std::string> outputs;  // Solver outputs captured during the test
    std::string details;
};

void expect(bool condition, const std::string& message) {
    if (!condition) throw std::runtime_error(message);
}

std::string trim(const std::string& s) {
    size_t start = s.find_first_not_of(" \t\r\n");
    if (start == std::string::npos) return "";
    size_t end = s.find_last_not_of(" \t\r\n");
    return s.substr(start, end - start + 1);
}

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

std::string statusToString(AssertStatus s) {
    switch (s) {
        case AssertStatus::ok:       return "ok";
        case AssertStatus::conflict: return "conflict";
        case AssertStatus::invalid:  return "invalid";
        default:                     return "unknown";
    }
}

// exact number: integer, decimal, or n/d fraction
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
    } catch (std::exception& e) {
        throw std::runtime_error("Line " + std::to_string(lineNum) + ": bad number '" + s + "' (" + e.what() + ")");
    }
}

// parses "c*var", "var", "+var", "-var"; returns (varName, coeff)
std::pair<std::string, Num> parseTerm(const std::string& token, int lineNum) {
    size_t star = token.find('*');
    if (star == std::string::npos) {
        if (!token.empty() && token[0] == '-') return {token.substr(1), Num(Rat(-1))};
        if (!token.empty() && token[0] == '+') return {token.substr(1), Num(Rat(1))};
        return {token, Num(Rat(1))};
    }
    std::string coeffStr = token.substr(0, star);
    std::string varName  = token.substr(star + 1);
    expect(!coeffStr.empty() && !varName.empty(),
           "Line " + std::to_string(lineNum) + ": malformed term '" + token + "'");
    return {varName, parseNumExact(coeffStr, lineNum)};
}

// Formats a model vector as "x=3, y=1, s1=4, s2=7"
std::string formatModel(const std::vector<Num>& vals, const std::vector<std::string>& varNames) {
    std::ostringstream oss;
    for (size_t i = 0; i < vals.size() && i < varNames.size(); ++i) {
        if (i > 0) oss << ", ";
        oss << varNames[i] << "=" << vals[i].str();
    }
    return oss.str();
}

// Formats an UNSAT core as "[(a0,true), (a1,false)]"
std::string formatCore(const std::vector<std::pair<bool, AtomID>>& core,
                       const std::vector<std::string>& atomNames) {
    std::ostringstream oss;
    oss << "[";
    for (size_t i = 0; i < core.size(); ++i) {
        if (i > 0) oss << ", ";
        AtomID id = core[i].second;
        std::string name = (id < atomNames.size()) ? atomNames[id] : ("atom#" + std::to_string(id));
        oss << "(" << name << "," << (core[i].first ? "true" : "false") << ")";
    }
    oss << "]";
    return oss.str();
}

std::string joinOutputs(const std::vector<std::string>& outputs) {
    std::ostringstream oss;
    for (size_t i = 0; i < outputs.size(); ++i) {
        if (i > 0) oss << " | ";
        oss << outputs[i];
    }
    return oss.str();
}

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
    out << "test_name,status,duration_us,outputs,details\n";
    for (const auto& r : results) {
        out << escapeCsv(r.name) << ","
            << (r.passed ? "PASS" : "FAIL") << ","
            << r.durationUs << ","
            << escapeCsv(joinOutputs(r.outputs)) << ","
            << escapeCsv(r.details) << "\n";
    }
    return true;
}

bool writeReadableOutput(const std::vector<TestResult>& results, const std::string& filename) {
    std::ofstream out(filename);
    if (!out.is_open()) {
        std::cerr << "[ERROR] Failed to open " << filename << " for writing.\n";
        return false;
    }
    int passedCount = 0;
    for (const auto& r : results) {
        if (r.passed) { ++passedCount; out << "[PASS] " << r.name << " (" << r.durationUs << " us)\n"; }
        else          { out << "[FAIL] " << r.name << " (" << r.durationUs << " us): " << r.details << "\n"; }
        for (const auto& line : r.outputs) out << "    " << line << "\n";
    }
    out << "\nSummary: " << passedCount << "/" << results.size() << " tests passed.\n";
    return true;
}

// Parses and executes a single .test file, recording all solver outputs into `outputs`
void executeTestFile(const fs::path& filepath, std::vector<std::string>& outputs) {
    std::ifstream in(filepath);
    expect(in.is_open(), "Failed to open test file: " + filepath.string());

    varList.clear();
    atomList.clear();

    std::unordered_map<std::string, VarID> varIds;
    std::unordered_map<std::string, AtomID> atomIds;
    std::vector<std::string> varNames;
    std::vector<std::string> atomNames;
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
    auto declareVar = [&](const std::string& name, int lineNum) {
        expect(varIds.count(name) == 0, "Line " + std::to_string(lineNum) + ": duplicate variable '" + name + "'");
        VarID id = static_cast<VarID>(varList.size());
        varList.push_back({false, {}});
        varIds[name] = id;
        varNames.push_back(name);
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
            std::string name;
            expect(static_cast<bool>(iss >> name), "Line " + std::to_string(lineNum) + ": missing variable name");
            declareVar(name, lineNum);

        } else if (cmd == "vars") {
            // compact form: vars <N> followed by a line of names
            int count = 0;
            expect(static_cast<bool>(iss >> count), "Line " + std::to_string(lineNum) + ": missing var count");
            std::string namesLine;
            expect(static_cast<bool>(std::getline(in, namesLine)), "Line " + std::to_string(lineNum) + ": EOF after 'vars'");
            ++lineNum;
            std::istringstream ns(stripComment(namesLine));
            std::string name;
            int got = 0;
            while (ns >> name) { declareVar(name, lineNum); ++got; }
            expect(got == count, "Line " + std::to_string(lineNum) + ": expected " +
                   std::to_string(count) + " var names, got " + std::to_string(got));

        } else if (cmd == "basic") {
            std::string name, eq;
            expect(static_cast<bool>(iss >> name >> eq) && eq == "=",
                   "Line " + std::to_string(lineNum) + ": expected 'basic <name> = <expr>'");
            expect(varIds.count(name) == 0, "Line " + std::to_string(lineNum) + ": duplicate variable '" + name + "'");

            VarID id = static_cast<VarID>(varList.size());
            varList.push_back({true, {}});

            std::string tok;
            Num pendingSign{Rat(1)};
            bool sawTerm = false;
            while (iss >> tok) {
                if (tok == "+") { pendingSign = Num(Rat(1));  continue; }
                if (tok == "-") { pendingSign = Num(Rat(-1)); continue; }
                auto [depName, coeff] = parseTerm(tok, lineNum);
                VarID depId = getVar(depName, lineNum);
                varList.back().lc[depId] += coeff * pendingSign;
                pendingSign = Num(Rat(1));
                sawTerm = true;
            }
            expect(sawTerm, "Line " + std::to_string(lineNum) + ": basic variable '" + name + "' has no terms");
            varIds[name] = id;
            varNames.push_back(name);

        } else if (cmd == "atom") {
            std::string name, varName, opStr, valStr;
            expect(static_cast<bool>(iss >> name >> varName >> opStr >> valStr),
                   "Line " + std::to_string(lineNum) + ": expected 'atom <name> <var> <op> <val>'");
            expect(atomIds.count(name) == 0, "Line " + std::to_string(lineNum) + ": duplicate atom '" + name + "'");

            AtomID id = static_cast<AtomID>(atomList.size());
            atomList.push_back({getVar(varName, lineNum), parseRel(opStr, lineNum), parseNumExact(valStr, lineNum)});
            atomIds[name] = id;
            atomNames.push_back(name);

        } else if (cmd == "assert") {
            std::string atomName, signStr, expectedStr;
            expect(static_cast<bool>(iss >> atomName >> signStr >> expectedStr),
                   "Line " + std::to_string(lineNum) + ": expected 'assert <atom> <true|false> <ok|conflict|invalid>'");

            AtomID id = getAtom(atomName, lineNum);
            bool sign = parseBool(signStr, lineNum);
            bool checkStatus = (expectedStr != "any");   // 'any': don't pin the status
            AssertStatus expected = checkStatus ? parseStatus(expectedStr, lineNum) : AssertStatus::ok;
            AssertStatus actual = solver->assertAtom(id, sign);

            if (actual == AssertStatus::conflict) {
                outputs.push_back("L" + std::to_string(lineNum) + " assert(" + atomName + "," + signStr +
                                  ") -> conflict; core=" + formatCore(solver->getUnsatCore(), atomNames));
            } else if (actual == AssertStatus::invalid) {
                outputs.push_back("L" + std::to_string(lineNum) + " assert(" + atomName + "," + signStr + ") -> invalid");
            }

            expect(!checkStatus || actual == expected,
                   "Line " + std::to_string(lineNum) + ": assertAtom(" + atomName + ", " + signStr +
                   ") returned '" + statusToString(actual) + "', expected '" + expectedStr + "'");

        } else if (cmd == "check") {
            std::string expectedStr;
            expect(static_cast<bool>(iss >> expectedStr) && (expectedStr == "SAT" || expectedStr == "UNSAT"),
                   "Line " + std::to_string(lineNum) + ": expected 'check SAT' or 'check UNSAT'");

            bool expectedSat = (expectedStr == "SAT");
            bool actualSat = solver->check();

            if (actualSat) {
                auto vals = solver->getVals();
                outputs.push_back("L" + std::to_string(lineNum) + " check -> SAT; vals={" +
                                  formatModel(vals, varNames) + "}");
            } else {
                outputs.push_back("L" + std::to_string(lineNum) + " check -> UNSAT; core=" +
                                  formatCore(solver->getUnsatCore(), atomNames));
            }

            expect(actualSat == expectedSat,
                   "Line " + std::to_string(lineNum) + ": check() returned " +
                   std::string(actualSat ? "SAT" : "UNSAT") + ", expected " + expectedStr);

            if (actualSat) {
                // built-in verification: every basic var's value must equal its
                // defining row exactly (exact rational arithmetic)
                auto vals = solver->getVals();
                for (size_t v = 0; v < varList.size(); ++v) {
                    if (!varList[v].isBasic) continue;
                    Num expectedVal(0);
                    for (const auto& [dep, coeff] : varList[v].lc)
                        expectedVal += coeff * vals[dep];
                    expect(vals[v] == expectedVal,
                           "Line " + std::to_string(lineNum) + ": basic var '" + varNames[v] +
                           "' definition mismatch in model (" + vals[v].str() + " vs " + expectedVal.str() + ")");
                }
            }

        } else if (cmd == "checkpoint") {
            expect(solver->saveCheckpoint(), "Line " + std::to_string(lineNum) + ": saveCheckpoint() failed");

        } else if (cmd == "backtrack") {
            unsigned levels = 0;
            std::string expectedStr;
            expect(static_cast<bool>(iss >> levels >> expectedStr) && (expectedStr == "ok" || expectedStr == "fail"),
                   "Line " + std::to_string(lineNum) + ": expected 'backtrack <levels> <ok|fail>'");

            bool expectedOk = (expectedStr == "ok");
            bool actualOk = solver->backtrack(levels);
            outputs.push_back("L" + std::to_string(lineNum) + " backtrack(" + std::to_string(levels) +
                              ") -> " + std::string(actualOk ? "ok" : "fail"));

            expect(actualOk == expectedOk,
                   "Line " + std::to_string(lineNum) + ": backtrack(" + std::to_string(levels) + ") returned " +
                   std::string(actualOk ? "ok" : "fail") + ", expected " + expectedStr);

        } else if (cmd == "expect_val") {
            std::string varName, opStr, targetStr;
            expect(static_cast<bool>(iss >> varName >> opStr >> targetStr),
                   "Line " + std::to_string(lineNum) + ": expected 'expect_val <var> <op> <val>'");

            VarID id = getVar(varName, lineNum);
            Num actual = solver->getVals()[id];
            Num target = parseNumExact(targetStr, lineNum);

            bool ok = false;
            if (opStr == "==")      ok = (actual == target);
            else if (opStr == "<=") ok = (actual <= target);
            else if (opStr == ">=") ok = (actual >= target);
            else if (opStr == "<")  ok = (actual < target);
            else if (opStr == ">")  ok = (actual > target);
            else throw std::runtime_error("Line " + std::to_string(lineNum) + ": unsupported expect_val op '" + opStr + "'");

            expect(ok, "Line " + std::to_string(lineNum) + ": expect_val failed for " + varName +
                       " (actual=" + actual.str() + ", expected " + opStr + " " + target.str() + ")");

        } else if (cmd == "expect_core_size") {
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
            std::string atomName, signStr;
            expect(static_cast<bool>(iss >> atomName >> signStr),
                   "Line " + std::to_string(lineNum) + ": expected 'expect_core_contains <atom> <true|false>'");

            AtomID targetId = getAtom(atomName, lineNum);
            bool targetSign = parseBool(signStr, lineNum);
            auto core = solver->getUnsatCore();

            bool found = false;
            for (const auto& [sign, id] : core)
                if (id == targetId && sign == targetSign) { found = true; break; }
            expect(found, "Line " + std::to_string(lineNum) + ": UNSAT core missing (" + atomName + ", " + signStr + ")");

        } else if (cmd == "new_solver") {
            solver = std::make_unique<Simplex>();
            outputs.push_back("L" + std::to_string(lineNum) + " new_solver");

        } else {
            throw std::runtime_error("Line " + std::to_string(lineNum) + ": unknown command '" + cmd + "'");
        }
    }
}

}  // namespace

int main(int argc, char* argv[]) {
    fs::path testDir = (argc > 1) ? fs::path(argv[1]) : fs::path("./simplex_tests");

    if (!fs::exists(testDir) || !fs::is_directory(testDir)) {
        std::cerr << "[ERROR] Test directory not found: " << testDir << "\n";
        return 1;
    }

    std::vector<fs::path> testFiles;
    for (const auto& entry : fs::directory_iterator(testDir))
        if (entry.is_regular_file() && entry.path().extension() == ".test")
            testFiles.push_back(entry.path());
    std::sort(testFiles.begin(), testFiles.end());

    if (testFiles.empty()) {
        std::cerr << "[WARN] No .test files found in " << testDir << "\n";
        return 1;
    }

    std::vector<TestResult> results;
    int passed = 0;
    for (const auto& filepath : testFiles) {
        TestResult r;
        r.name = filepath.filename().string();
        auto t0 = std::chrono::steady_clock::now();
        std::vector<std::string> outputs;
        try {
            executeTestFile(filepath, outputs);
            r.passed = true;
        } catch (const std::exception& e) {
            r.passed = false;
            r.details = e.what();
        } catch (...) {
            r.passed = false;
            r.details = "unknown exception";
        }
        r.outputs = std::move(outputs);
        r.durationUs = std::chrono::duration_cast<std::chrono::microseconds>(
                           std::chrono::steady_clock::now() - t0).count();
        if (r.passed) ++passed;
        // live output: each test reports the moment it finishes
        if (r.passed)
            std::cout << "[PASS] " << r.name << " (" << r.durationUs << " us)\n";
        else
            std::cout << "[FAIL] " << r.name << " (" << r.durationUs << " us): " << r.details << "\n";
        for (const auto& line : r.outputs)
            std::cout << "       " << line << "\n";
        std::cout.flush();
        results.push_back(std::move(r));
    }

    writeResultsToCsv(results, RESULTS_CSV);
    writeReadableOutput(results, OUTPUT_LOG);

    std::cout << "[simplex] " << passed << "/" << results.size() << " tests passed"
              << " (details: " << RESULTS_CSV << ", " << OUTPUT_LOG << ")\n";
    return passed == (int)results.size() ? 0 : 1;
}
