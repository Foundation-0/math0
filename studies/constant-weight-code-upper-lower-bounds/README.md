# Bounds for binary constant weight codes

These proofs improve 18 upper bounds and five lower bounds in [Brouwer's table](https://aeb.win.tue.nl/codes/Andw.html) on 27 December 2026. The package gives every word in the five codes and a Lean proof of each bound. Readers can check the results offline.

A(n,d,w) is the largest number of distinct binary words of length n with exactly w ones in each word and at least d differing positions in each pair. Both bounds improve at A(46,8,7), where the interval narrows from [2577, 4337] to [2708, 4336]. The 23 changes cover 22 cells.

## Upper bounds

| Cell | Table | Proved | Lean theorem |
|:--|--:|--:|:--|
| A(26,8,7) | 371 | 370 | `Upper.A26_8_7` |
| A(27,8,8) | 1252 | 1248 | `Upper.A27_8_8` |
| A(29,10,11) | 2036 | 2027 | `Spectral.A29_10_11` |
| A(30,10,11) | 2924 | 2737 | `Spectral.A30_10_11` |
| A(30,10,12) | 5008 | 4573 | `Spectral.A30_10_12` |
| A(31,10,7) | 109 | 102 | `Spectral.A31_10_7` |
| A(31,10,12) | 7259 | 6924 | `Spectral.A31_10_12` |
| A(32,10,12) | 10446 | 10088 | `Spectral.A32_10_12` |
| A(33,10,7) | 146 | 136 | `Spectral.A33_10_7` |
| A(34,10,8) | 620 | 578 | `Spectral.A34_10_8` |
| A(37,10,8) | 832 | 831 | `Upper.A37_10_8` |
| A(39,6,5) | 889 | 888 | `Upper.A39_6_5` |
| A(40,6,6) | 5926 | 5920 | `Upper.A40_6_6` |
| A(46,8,7) | 4337 | 4336 | `Upper.A46_8_7` |
| A(52,8,7) | 7577 | 7576 | `Upper.A52_8_7` |
| A(55,8,7) | 9617 | 9616 | `Upper.A55_8_7` |
| A(55,10,7) | 707 | 706 | `Upper.A55_10_7` |
| A(56,10,8) | 4949 | 4942 | `Upper.A56_10_8` |

### Counting coordinates

For A(55,10,7), at most ten words contain a given pair of positions. Their remaining sets of five ones must be disjoint. Each position therefore occurs at most 54 × 10 / 6 = 90 times.

A code with 707 words would use 4949 of the 4950 available occurrences. Only one position could fall short. Every position used 90 times fills every pair through it, so the remaining position would also have to be full. This gives 706. Fixing one position to one and deleting it gives the next bound, 56 × 706 / 8 = 4942.

The same argument extends to triples. For A(26,8,7), the limits per position, pair and triple are 100, 24 and 5. With 371 words there would be three unused occurrences. Every triple below its limit would have to lie among at most three positions. One triple can account for at most five missing occurrences, but counting through each position requires 3 × 15 / 3 = 15.

[Upper.lean](lean/Upper.lean) proves the counting rules and all intermediate bounds. The independent [counting certificates](data/counting.json) give the steps in dependency order.

### Bounding neighbours at distance ten

Fix a word. A neighbour at distance ten removes five ones and adds five elsewhere. Its two parts have fixed weights. Counting pairs in each part and shortening one part at a time bounds the number of such neighbours.

The [dual certificates](data/duals.json) give a polynomial in half the distance for each of seven cells. Its constant coefficient is positive. Every other coefficient multiplies a function whose sum over ordered pairs is nonnegative. [Spectral.lean](lean/Spectral.lean) proves this by taking differences of two coordinates and reducing to a sum of squares.

For A(30,10,12), each word has at most 792 neighbours at distance ten. The polynomial contributes at most zero at larger distances. Summing gives 1147965/251 as the upper bound, hence 4573 words. The eighth result in this group follows by shortening from A(33,10,7).

## Lower bounds

| Cell | Table | Words | Gain | Lean theorem |
|:--|--:|--:|--:|:--|
| A(44,8,7) | 2497 | [2498](data/code44.txt) | 1 | `Lower.A44_8_7` |
| A(45,8,7) | 2577 | [2619](data/code45.txt) | 42 | `Lower.A45_8_7` |
| A(46,8,7) | 2577 | [2708](data/code46.txt) | 131 | `Lower.A46_8_7` |
| A(47,8,7) | 2644 | [2786](data/code47.txt) | 142 | `Lower.A47_8_7` |
| A(53,8,7) | 4319 | [4333](data/code53.txt) | 14 | `Lower.A53_8_7` |

Each file has one binary word per line. The rightmost bit is coordinate zero. The search started from Rafael Portugal Porto's codes at lengths 44 and 45 and Yair Nik Atala Ríos's code at length 53. Lengths 46 and 47 grew from the length 45 code.

Two words conflict when they share four ones. The search added compatible words, exchanged words with one or two conflicts and kept some moves that preserved the size. Those moves made other exchanges possible.

[Lower.lean](lean/Lower.lean) checks every selection of four ones against a table giving its owning row. A shared selection would force the two row numbers to agree. The proof establishes weight seven, distinctness, distance at least eight and a pair attaining eight.

## Scope and checks

The [snapshot](evidence/table.json) covers distances 6, 8, 10 and 12, weights 5 through 12 and lengths up to 80. Of 748 listed cells, 719 have numeric upper bounds. The longest listed length is 64. [Source details](evidence/source.txt) include the response digest and starting codes.

The [scan](evidence/scan.csv) tests both Johnson recursions, integer pair counts, divisibility and Delsarte linear programs with and without extra neighbour constraints. It checks primal and dual values using exact fractions. The scan does not exhaust all semidefinite programs. The comparisons establish gains over the dated table. Optimality and priority beyond that table remain open.

From the package root, check the hashes before building. The scripts use a C++20 compiler and the Python standard library. The formal proofs use Lean 4.37.1 and import only `Init`.

```sh
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2
sha256sum -c SHA256SUMS
bash scripts/check.sh
cd lean
lake build --wfail && lake env "$HOME/.local/bin/leanchecker" --fresh Upper
lake build --wfail && lake env "$HOME/.local/bin/leanchecker" --fresh Spectral
lake build --wfail && lake env "$HOME/.local/bin/leanchecker" --fresh Lower
```

The [independent checks](evidence/oracles.log) cover 23,477,085 pairs per run and compare the binary files with the declarations in Lean. The [Lean log](evidence/lean.log) reports no axioms for the counting and witness proofs. The polynomial proofs use only `propext`, `Classical.choice` and `Quot.sound`.

To repeat the search from the package root, run the commands below. The [search log](evidence/search.log) records a byte comparison of the sorted results with all five files.

```sh
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2
g++ -std=c++20 -O3 -march=native scripts/search.cpp -o ../replay
../replay
```
