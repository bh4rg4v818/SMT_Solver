# TEMP README — Test Suite Sources & Conversion Notes

> Temporary document describing where the regression suites came from and how
> they were converted. Merge/delete as you like. Last updated: 2026-12-27.

## Current status

| Suite | Files | Result |
|---|---|---|
| `sat_tests/` (CDCL, `0_sat_tester.cpp`) | 500 | 500/500 PASS |
| `simplex_tests/` (Simplex, `1_simplex_tester.cpp`) | 500 | 500/500 PASS |

The two testers are fully independent: `0_sat_tester.cpp` includes only
`SAT.h`, `1_simplex_tester.cpp` includes only `Theory.h`. Neither shares a
driver with the other.

## How to run

```bash
g++ -std=c++17 -O2 0_sat_tester.cpp      -o sat_tester
g++ -std=c++17 -O2 1_simplex_tester.cpp  -o simplex_tester
./sat_tester        # scans sat_tests/, writes test_outputs.txt + test_results.csv
./simplex_tester    # scans simplex_tests/, same outputs
```

## SAT suite — source: SATLIB

- **Source:** SATLIB – The Satisfiability Library, maintained by Holger Hoos &
  Thomas Stützle: <https://www.cs.ubc.ca/~hoos/SATLIB/index-verification.html>
  (benchmark sets at `www.cs.ubc.ca/~hoos/SATLIB/Benchmarks/SAT/RND3SAT/`).
- **Families used** (uniform random 3-SAT around the SAT/UNSAT phase
  transition, clause/variable ratio ≈ 4.3):
  - `uf20-91` (150 tests, SAT), `uf50-218` (100, SAT), `uuf50-218` (120, UNSAT),
    `uf100-430` (65, SAT), `uuf100-430` (65, UNSAT) — 500 total.
- **Labels:** the `expect SAT|UNSAT` lines come from SATLIB's published
  satisfiability status for each instance (these sets are the standard
  benchmarks with known status; uf* = satisfiable, uuf* = unsatisfiable).
- **Conversion:** DIMACS CNF → repo format (`atoms N`, name line `a1..aN`,
  `clause` lines with `!` negation, `expect`). Var numbering is 1:1 with the
  DIMACS variable numbers. Converter: `/tmp`-only script, logic embedded in
  git history of this README.

## Simplex suite — source: SMT-LIB 2025 release (QF_LRA)

- **Source:** SMT-LIB release 2025, *non-incremental benchmarks*, logic
  **QF_LRA**, official archive record
  **Zenodo 15493090** — <https://zenodo.org/records/15493090>
  (this is the official SMT-LIB benchmark dump; the smtlib.cs.uiowa.edu site
  was unreachable at conversion time, the Zenodo record is the same
  collection, referenced as "SMT-LIB 2025 non-incremental" by tooling such as
  smt-rex's benchmark sets).
- **Subset used:** the `meti-tarski` family (proof obligations from the
  Meti-Tarski project, submitted by Dejan Jovanovic) — 389 conjunctive linear
  instances (262 sat / 127 unsat). File 001–389 in `simplex_tests/`.
- **Labels:** `expect SAT|UNSAT` come from each benchmark's
  `(set-info :status ...)` metadata.
- **Conversion:**
  - Only *conjunctive, linear* instances were convertible to the repo format
    (the format has no OR/boolean layer — that is the SAT solver's job).
    Excluded families: `LassoRanker` (mostly >5 MB or let-bound boolean
    structure), `sc`/`uart`/`sal` (Bool variables / old syntax),
    `DTP-Scheduling`, `2019-ezsmt`, `2017-Heizmann-*` (disjunctions), etc.
  - Constraints over **multiple variables** become a synthesized `basic` row
    (`s1 = 2*x -1*y`) plus an atom on that row variable — an exact
    satisfiability-preserving transformation (Tseitin-for-arithmetic).
  - Single-variable polynomials with negative coefficients are normalized with
    a strictness-preserving operator flip (`c*x op k` → `x flip-op k/c`).
  - All values are emitted **exactly**: terminating decimals as decimals,
    everything else as `num/den` fractions (the tester parses both into the
    exact rational `Num`).
  - Cap filters: ≤150 variables, ≤1500 constraints, coefficients ≤ 10^15.

## Simplex suite — locally generated feature tests (111 files, 390–500)

Since SMT-LIB's conjunctive-linear subset was 389 files, the suite is topped
up with **locally generated** tests (labeled `localgen` in the filename and
file header). They exist to cover what real benchmarks don't:

- strict/non-strict bound mixes (`<`, `>` with the exact ε-encoding),
- `!=` atoms in all three states (implied → `ok`, pinned → `conflict`,
  split-needed → `invalid`),
- negated assertions (`assert a false ...`),
- EQ pinning, checkpoint/backtrack flows (in earlier revisions of the suite),
- `expect_val` model checks.

Every generated file's expected statuses come from an **independent oracle**
written in Python with exact rational arithmetic (`fractions.Fraction` +
EPA-style `(value, epsilon)` bound pairs):

- assert statuses: a tracker mirroring `tightenBound`/`assertAtom` semantics;
- `check` verdicts: exact feasibility — 1-D interval intersection, or 2-D
  closure-vertex enumeration plus a direction-refinement step for unbounded
  regions with strict bounds.

The solver and the oracle were developed/validated independently; all 500
tests pass for both suites.

## Conversion tooling

The converter/generator scripts lived in `/tmp/opencode/`
(`convert_satlib.py`, `convert_qflra.py`, `gen_features.py`) and are not part
of the repo on purpose — this README + the committed `.test` files are the
record. Re-run them only if you want to regenerate suites.
