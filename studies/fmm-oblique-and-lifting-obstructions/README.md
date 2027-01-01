# Exact matrix products with fewer sums

This collection gives ten multiplication circuits and a 702-product formula with smaller fractions. It lets researchers check the arithmetic, count the sums and test whether a binary formula can work over the integers. All comparisons use the original input and output coordinates.

For two symmetric 4×4 matrices, 32 products now need 126 integer additions, down from 152. The 30-product formula falls from 186 to 157 sums with the same sixteen divisions by four. For two skew symmetric matrices, the 22-product formula now uses only −1, 0 and 1 as coefficients.

## Circuit counts

A sum means one addition, subtraction or exclusive or. A change of sign costs nothing. Left and right count the sums that prepare the inputs. Output counts the sums that combine the products. A direct count expands each coefficient as repeated signed copies without sharing any sums.

| Circuit | Inputs and arithmetic | Products | Starting sums | Left | Right | Output | Total |
|---|---|---:|---:|---:|---:|---:|---:|
| [sym32](circuits/sym32.slp) | Symmetric 4×4, integers | 32 | 152 | 28 | 35 | 63 | 126 |
| [fsym](circuits/fsym.slp) | Symmetric 4×4, binary | 32 | 121 | 28 | 30 | 60 | 118 |
| [sym30](circuits/sym30.slp) | Symmetric 4×4, quarters | 30 | 186 | 49 | 40 | 68 | 157 |
| [skew22](circuits/skew22.slp) | Skew 4×4, integers | 22 | 214 direct | 13 | 14 | 42 | 69 |
| [skew20](circuits/skew20.slp) | Skew 4×4, halves | 20 | 341 direct | 21 | 19 | 56 | 96 |
| [f444](circuits/f444.slp) | General 4×4, binary | 47 | 177 | 46 | 46 | 80 | 172 |
| [f445](circuits/f445.slp) | 4×4 by 4×5, binary | 60 | 817 direct | 49 | 53 | 104 | 206 |
| [rect2x6x8](circuits/rect2x6x8.slp) | 2×6 by 6×8, integers | 75 | 307 | 57 | 121 | 123 | 301 |
| [rect3x8x8](circuits/rect3x8x8.slp) | 3×8 by 8×8, integers | 146 | 487 | 82 | 171 | 232 | 485 |
| [oblique](circuits/oblique.slp) | 2×3 by 3×3, eighths | 24 → 20 | 102 at 24 products | 26 | 34 | 37 | 97 |

The three direct counts are reference costs for the supplied factors. With sharing on those starting factors, the same search first obtained 90, 130 and 232 sums respectively. The skew formula with halves divides all sixteen outputs by two. The small oblique formula divides six outputs by eight. Its 20 products still exceed the known 15.

The 172-operation square circuit changes the binary factors. Existing 169 and 166 schedules remain cheaper. The search matched the nine small integer schedules in the [catalogue comparison](PORTAL_EXCAVATION.md), including 55 sums at 3×3 and 155 at 4×4. It found no lower rank for these nine formats. At rank 48 the 4×4 search used 228 sums, so the original schedule with 200 sums and four halvings remains cheaper.

The two larger rectangles save six and two sums on the same factors as the committed schedules. An [open report](https://github.com/dronperminov/FastMatrixMultiplication/issues/37) lists 295 and 482. Its files were unavailable for checking. The [comparison](results/portal_issue37.csv) records all 31 claims. No count here establishes a global minimum.

## Fractions and lifting

At 9×11×11 the largest denominator falls from 256 to 16 and the largest absolute numerator from 176 to 16. Both representations use 702 products and 39,287 nonzero coefficients. The number of fractional entries rises from 9,478 to 9,540. Both input factors remain primitive integer vectors, meaning their entries have no common factor greater than one.

Every one of the 58 oblique formulas has a term with an even denominator after cancellation. Rescaling the three factors of that term cannot give a binary starting point. A different test rules out lifting seven actual binary decompositions modulo four, including both versions of the 60-product rectangle. [Mathematical details](MATHEMATICS.md) give the scope of each exclusion.

## Reproduce the results

Run [reproduce.sh](reproduce.sh) from a clean copy. It checks the file hashes, repeats the searches on the processor, regenerates the certificates, runs independent arithmetic tests and rechecks each proof in a fresh process. The search and proof checks use temporary directories that the script removes.

The offline replay needs a C++17 compiler with 128-bit integer support and an interpreter for the .py scripts at version 3.10 or later. It also needs a shell with arrays and the proof assistant release pinned in [lean-toolchain](lean/lean-toolchain). The matching proof checker must be installed at the location in [the proof script](tests/proofs.sh).

The [symbolic checker](tests/exact.py) and a [separate evaluator](tests/basis.cpp) share no search code. They verify the ten circuits on 62,852 coefficients. The symbolic checker also verifies the 33 intermediate schedules. The [mutation results](results/tamper.txt) distinguish changed factors, signs and wires. The large formula has [separate checks](results/oblique_checks.txt).

The [build and replay log](results/proofs.txt) covers 90 theorems in four modules. [Identities](lean/Identities.lean) evaluates eight circuits. [Rectangles](lean/Rectangles.lean) proves the two larger integer identities. [Oblique](lean/Oblique.lean) covers the large formula, the 24-term restriction and the denominator tests. [Lifting](lean/Lifting.lean) proves the seven modular exclusions.

The [candidate files](peer_contributions/) include both catalogue formats for the smaller fractions, two reduced integer schedules and two reader patches with regression tests. The [reader tests](results/readers.txt) include validation of both reduced schedules, a full check of the sparse formula and a parsing test of its dense version. The files are staged for review. No upstream changes were submitted.

## Sources and permissions

The rectangular inputs carry the notices for [Perminov](seeds/LICENSE.perminov) and [Clark](seeds/LICENSE.clark). The [path](seeds/LICENSE.paths), [structured inputs](seeds/LICENSE.kgp), [oblique data](seeds/oblique/LICENSE) and [binary rectangle](seeds/LICENSE.flips) have separate notices. The [source notes](seeds/NOTICE) identify the remaining inputs.

The 47-product factors from [Fawzi and colleagues](https://doi.org/10.1038/s41586-022-05172-4) are adapted under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The changes transpose the output, change bases and share sums. The [166-operation input](seeds/gates/c3.slp) follows the gate indices posted by viftode4 for the C3 variant in [Tomar's study](https://hexagonmath.org/pdf/2611.00375v2).
