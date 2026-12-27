#include "SAT.h"
#include <filesystem>
#include <fstream>
#include <sstream>
#include <iostream>
#include <algorithm>
#include <unordered_map>
#include <map>

namespace fs = std::filesystem;

struct TestCase {
    std::string filename;
    size_t numAtoms = 0;
    std::vector<std::string> atomNames;
    std::vector<Clause> clauses;
    std::string expected;
};

std::string csvEscape(const std::string& s) {
    if (s.find_first_of(",\"\n\r") == std::string::npos) {
        return s;
    }
    std::string escaped = "\"";
    for (char ch : s) {
        if (ch == '"') escaped += "\"\"";
        else escaped += ch;
    }
    escaped += "\"";
    return escaped;
}

bool nextCleanLine(std::ifstream& in, std::string& outLine, size_t& lineNum) {
    while (std::getline(in, outLine)) {
        lineNum++;
        size_t hashPos = outLine.find('#');
        if (hashPos != std::string::npos) {
            outLine = outLine.substr(0, hashPos);
        }
        std::istringstream iss(outLine);
        std::string firstTok;
        if (iss >> firstTok) {
            return true;
        }
    }
    return false;
}

bool parseTestFile(const fs::path& filepath, TestCase& tc, std::string& err) {
    std::ifstream in(filepath);
    if (!in.is_open()) {
        err = "Could not open file";
        return false;
    }

    tc.filename = filepath.filename().string();
    std::unordered_map<std::string, AtomID> atomMap;

    std::string line;
    size_t lineNum = 0;
    bool atomsDeclared = false;

    while (nextCleanLine(in, line, lineNum)) {
        std::istringstream iss(line);
        std::string keyword;
        iss >> keyword;

        if (keyword == "atoms") {
            if (atomsDeclared) {
                err = "Line " + std::to_string(lineNum) + ": duplicate 'atoms' declaration";
                return false;
            }
            size_t count = 0;
            if (!(iss >> count)) {
                err = "Line " + std::to_string(lineNum) + ": missing atom count";
                return false;
            }

            if (count > 0) {
                std::string namesLine;
                if (!nextCleanLine(in, namesLine, lineNum)) {
                    err = "Line " + std::to_string(lineNum) + ": unexpected EOF while reading atom names";
                    return false;
                }
                std::istringstream nameStream(namesLine);
                std::string atomName;
                while (nameStream >> atomName) {
                    if (atomMap.find(atomName) != atomMap.end()) {
                        err = "Line " + std::to_string(lineNum) + ": duplicate atom '" + atomName + "'";
                        return false;
                    }
                    AtomID id = static_cast<AtomID>(atomMap.size());
                    atomMap[atomName] = id;
                    tc.atomNames.push_back(atomName);
                }
            }

            if (atomMap.size() != count) {
                err = "Line " + std::to_string(lineNum) + ": expected " + std::to_string(count) +
                      " atom names, got " + std::to_string(atomMap.size());
                return false;
            }
            atomsDeclared = true;

        } else if (keyword == "clause") {
            if (!atomsDeclared) {
                err = "Line " + std::to_string(lineNum) + ": 'clause' appeared before 'atoms'";
                return false;
            }
            Clause c;
            std::string tok;
            while (iss >> tok) {
                bool isNeg = false;
                if (!tok.empty() && tok[0] == '!') {
                    isNeg = true;
                    tok = tok.substr(1);
                }
                auto it = atomMap.find(tok);
                if (it == atomMap.end()) {
                    err = "Line " + std::to_string(lineNum) + ": unknown atom '" + tok + "'";
                    return false;
                }
                c.push_back(makeLit(it->second, isNeg));
            }
            tc.clauses.push_back(std::move(c));

        } else if (keyword == "expect") {
            if (!(iss >> tc.expected) || (tc.expected != "SAT" && tc.expected != "UNSAT")) {
                err = "Line " + std::to_string(lineNum) + ": expected SAT or UNSAT";
                return false;
            }

        } else {
            err = "Line " + std::to_string(lineNum) + ": unknown keyword '" + keyword + "'";
            return false;
        }
    }

    if (!atomsDeclared) {
        err = "Missing 'atoms <N>' declaration";
        return false;
    }
    if (tc.expected.empty()) {
        err = "Missing 'expect SAT|UNSAT' directive";
        return false;
    }

    tc.numAtoms = atomMap.size();
    return true;
}

bool runCDCL(CDCL& sat, const TestCase& tc) {
    sat.init(tc.numAtoms);

    for (const Clause& c : tc.clauses) {
        if (!sat.registerClause(c)) {
            return false; // Immediate level-0 conflict -> UNSAT
        }
    }

    while (true) {
        ClauseID conflictCid = sat.propagate();

        if (conflictCid != NO_REASON) {
            if (sat.decisionLevel() == 0) {
                return false; // Conflict at level 0 -> UNSAT
            }

            Clause learnedClause;
            uint32_t backjumpLevel = 0;
            sat.analyzeConflict(conflictCid, learnedClause, backjumpLevel);

            if (!sat.learnClause(std::move(learnedClause), backjumpLevel)) {
                return false; // Level-0 conflict after learning -> UNSAT
            }
        } else {
            if (!sat.makeNewDecision()) {
                return true; // All atoms assigned with no conflict -> SAT
            }
        }
    }
}

bool verifyModel(const CDCL& sat, const TestCase& tc) {
    for (const Clause& c : tc.clauses) {
        bool clauseSat = false;
        for (Lit l : c) {
            if (sat.evalLit(l) == AssignedTo::True) {
                clauseSat = true;
                break;
            }
        }
        if (!clauseSat) return false;
    }
    return true;
}

std::string formatModel(const CDCL& sat, const TestCase& tc) {
    std::ostringstream oss;
    for (size_t a = 0; a < tc.atomNames.size(); ++a) {
        if (a > 0) oss << ' ';
        oss << tc.atomNames[a] << '=';
        if (sat.atomAssignState[a] == AssignedTo::True) oss << '1';
        else if (sat.atomAssignState[a] == AssignedTo::False) oss << '0';
        else oss << '?';
    }
    return oss.str();
}

int main() {
    const fs::path testDir = "sat_tests";
    const std::string outputTxtName = "_test_outputs.txt";
    const std::string outputCsvName = "_test_results.csv";

    if (!fs::exists(testDir) || !fs::is_directory(testDir)) {
        std::cerr << "Error: directory '" << testDir.string() << "' not found.\n";
        return 1;
    }

    const fs::path outputTxtPath = testDir / outputTxtName;
    const fs::path outputCsvPath = testDir / outputCsvName;

    std::vector<fs::path> testFiles;
    for (const auto& entry : fs::directory_iterator(testDir)) {
        if (!entry.is_regular_file()) continue;
        std::string name = entry.path().filename().string();
        if (name == outputTxtName || name == outputCsvName) continue;
        testFiles.push_back(entry.path());
    }
    std::sort(testFiles.begin(), testFiles.end());

    if (testFiles.empty()) {
        std::cout << "No test files found in " << testDir.string() << ".\n";
        return 0;
    }

    std::ofstream outTxt(outputTxtPath, std::ios::trunc);
    std::ofstream outCsv(outputCsvPath, std::ios::trunc);
    if (!outTxt.is_open() || !outCsv.is_open()) {
        std::cerr << "Error: could not open output files in '" << testDir.string() << "'.\n";
        return 1;
    }

    outCsv << "test_file,expected,actual,status,details\n";

    int passed = 0;
    int failed = 0;

    for (const auto& filepath : testFiles) {
        std::string fname = filepath.filename().string();
        TestCase tc;
        std::string err;

        if (!parseTestFile(filepath, tc, err)) {
            std::cout << "[PARSE ERROR] " << fname << " -> " << err << "\n";

            outTxt << "=== " << fname << " ===\n"
                   << "Status:   PARSE_ERROR\n"
                   << "Error:    " << err << "\n\n";

            outCsv << csvEscape(fname) << ",,," << "PARSE_ERROR" << "," << csvEscape(err) << "\n";
            failed++;
            continue;
        }

        CDCL sat;
        bool isSat = runCDCL(sat, tc);
        std::string actual = isSat ? "SAT" : "UNSAT";
        bool modelValid = !isSat || verifyModel(sat, tc);
        bool ok = (actual == tc.expected) && modelValid;

        std::string status = ok ? "PASS" : "FAIL";
        std::string details;
        if (!modelValid) {
            details = "invalid model";
        } else if (!ok) {
            details = "expected " + tc.expected + ", got " + actual;
        }

        if (ok) {
            std::cout << "[PASS] " << tc.filename << " (" << actual << ")\n";
            passed++;
        } else {
            std::cout << "[FAIL] " << tc.filename
                      << " | Expected: " << tc.expected
                      << " | Got: " << actual
                      << (modelValid ? "" : " (INVALID MODEL)") << "\n";
            failed++;
        }

        outTxt << "=== " << tc.filename << " ===\n"
               << "Expected: " << tc.expected << "\n"
               << "Actual:   " << actual << "\n"
               << "Status:   " << status << (modelValid ? "" : " (INVALID MODEL)") << "\n";
        if (isSat) {
            outTxt << "Model:    " << formatModel(sat, tc) << "\n";
        }
        outTxt << "\n";

        outCsv << csvEscape(tc.filename) << ","
               << csvEscape(tc.expected) << ","
               << csvEscape(actual) << ","
               << csvEscape(status) << ","
               << csvEscape(details) << "\n";
    }

    std::string summary = "Summary: " + std::to_string(passed) + " passed, " +
                          std::to_string(failed) + " failed (" +
                          std::to_string(testFiles.size()) + " total)";

    std::cout << "\n" << summary << "\n";
    std::cout << "Saved outputs to " << outputTxtPath.string()
              << " and " << outputCsvPath.string() << "\n";

    outTxt << summary << "\n";

    return failed == 0 ? 0 : 1;
}