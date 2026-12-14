# How to read and check the two results

## Two different optimization problems

For a legal grid G, let m(G) be the smallest number of entries that uniquely determine G. Let M(G) be the largest number in an inclusion-minimal set that determines G. In a finite puzzle, single-deletion failure implies failure for every proper subset. The quantifiers in this release are

- **max over G of M(G) ≥ 129**. There is a grid and a particular 129-element defining set in which every clue is necessary.
- **max over G of m(G) ≤ 154**. For each grid there exists a defining set with at most 154 entries. The chosen positions may depend on the grid.

The first statement does not require 129 clues for every way of specifying the XOR grid. For example, [Gonçalo Perdigão's 85-clue witness](https://prove2.me/theorems/3aa4181c-fec5-55c0-83e6-ff4c88e1a7dd) specifies the same grid. The two witnesses therefore exhibit a gap of at least 44 between the largest and smallest critical sets on this grid. The external 85-clue result is cited for context and is not a dependency of either theorem.

## The concrete certificate

All positions use index 16r+c for zero-based row r and column c. For row 4a+b and column 4c+d the solution symbol is 4(a XOR d)+(b XOR c), with a,b,c,d between 0 and 3. The matrices are ASCII, 16 lines of 16 characters. CSV files have headers.

| File | Fields or meaning |
|---|---|
| data/129.txt | Givens in 0–9 and A–F, dots for blanks |
| data/xor.txt | Complete reference solution |
| data/singles.csv | step (one-based), index, digit. Each digit is the sole locally legal choice |
| data/deletions.csv | index of the removed clue, alternative as a row-major 256-digit solution. One witness per deletion, not an exhaustive list |

[Geometry.lean](Geometry.lean) defines legal boards. [Check129.lean](Check129.lean) checks the XOR solution and proves soundness of forced moves. [Large129.lean](Large129.lean) encodes each move as four times its index and stores each alternative as a list of changed positions and replacement values. For each change it checks every peer in the row, column and box. Unchanged pairs inherit legality from the original solution. The checker proves that the removed clue changes and the other clues remain fixed. Its final theorem includes legality, distinct clue positions, cardinality, uniqueness and necessity together.

## Why 154 suffices

The proof assigns each cell a rank from 0 through 511. A cell earns a point if its value is forced by entries of strictly higher rank under the certified rules. The finite averaging argument guarantees a rank assignment with total score greater than 101, hence at least 102. Each cell contributes at most one. Giving the unscored entries therefore costs at most 256 − 102 = 154 clues. Descending through ranks forces every remaining entry. Ties cause no circular dependencies.

- [Arith154.lean](Arith154.lean) verifies the integer inequality at 512 levels. [Block154.lean](Block154.lean) verifies additional deductions using boxes.
- [Restore154.lean](Restore154.lean) turns the score into a defining set. [Upper154.lean](Upper154.lean) applies it to an arbitrary legal grid. The namespace Sudoku173 records an earlier stage of the argument.
- No enumeration of all completed grids is needed. The bound is existential. This release does not provide a fast algorithm to find 154 clues for a supplied grid.

## Numerical comparison

Joshua Cooper and Anna Kirkpatrick, [Critical Sets for Sudoku and General Graph Colorings, author PDF](https://people.math.sc.edu/cooper/criticalsets.pdf), pp. 8–9, derive a random-order estimate. Use the author's version with exponent 2n−2. For n=4 the displayed estimate becomes

    256 × (1 − ∫₀¹ (1−t²)⁶ (1−t³)⁹ dt)
      = 7978237064744 / 43651400793
      ≈ 182.771616.

An integer-valued size at most this expectation is at most 182. The new theorem reduces this particular upper bound by 28. The number 182 is our evaluation of the formula, not a claim about the best previously published bound. The comparison is computed by exact rational arithmetic in verify.py. Neither Lean theorem assumes the earlier paper.

For context see also [Eppstein and Zhang, Sudoku Grids That Require Many Clues](https://arxiv.org/abs/2607.05728). Lower bounds on the minimum for one grid do not determine the largest critical-set size. We found no verified historical maximum to use as a baseline for the 129 example.

## Optional independent solver

Compile count.c with GCC or Clang using `cc -std=c11 -O3 count.c -o count`. From a POSIX shell run `./count "$(tr -d '[:space:]' < data/129.txt)"`. On Windows with Lean use `lake env leanc -O3 -DLEAN_MINIMAL_WIN64 count.c -o count.exe` followed by `lake env .\count.exe ((Get-Content data/129.txt) -join '')` in PowerShell. This exact-cover search stops at two solutions. Expect one solution. No external program is trusted by either Lean theorem.
