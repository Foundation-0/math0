# Exact matrix products with fewer nonzeros and additions

**20 strict improvements at fixed multiplication count** relative to the pinned tables. Fourteen ternary and four rational comparisons reduce support. Two more shorten addition circuits while preserving every coefficient. No lower multiplication rank or improved asymptotic exponent was found. The 35 complex-rank intervals include nine equal endpoints.

## Public comparisons

| Source | Exact revision | Retrieved UTC on 2026-12-29 | Coverage |
|---|---|---|---|
| [Perminov](https://github.com/dronperminov/FastMatrixMultiplication/tree/28f5876c6f31eef50c03b5f72991104df2bd1dbb) | `28f5876c6f31eef50c03b5f72991104df2bd1dbb` | 21:04:19 | 680 formats, 117 addition rows |
| [He](https://github.com/heht24-cyber/fmm-oblique-records/tree/8822c8e8dcb56e1a53a3cdc243ba14bba4d840bd) | `8822c8e8dcb56e1a53a3cdc243ba14bba4d840bd` | 21:04:19 | 58 rectangular products from oblique deletion |
| [Sedoglavic, Lille](https://github.com/sedoglavic/fmm_digest/blob/292ac448da19ffbcaa4df8a9a425dc78834e2d5a/fmm_sota.json) | `292ac448da19ffbcaa4df8a9a425dc78834e2d5a` | 21:04:54 | 5,456 rank entries |
| [Historical binary data](https://github.com/dronperminov/FastMatrixMultiplication/blob/dc788845d7384238c2f03d6ffcb6ee8c6f3be502/schemes/status.json) | `dc788845d7384238c2f03d6ffcb6ee8c6f3be502` | 21:05:55 | Last parent before removal of binary schemes |

The first three heads were unchanged at 21:20:18 UTC. Perminov's [rank table](https://github.com/dronperminov/FastMatrixMultiplication/blob/28f5876c6f31eef50c03b5f72991104df2bd1dbb/docs/ranks.md) separates signed ternary integers (ZT), integers (Z) and rationals (Q). Its [addition table](https://github.com/dronperminov/FastMatrixMultiplication/blob/28f5876c6f31eef50c03b5f72991104df2bd1dbb/docs/additions.md) covers ZT. Separate current binary and complex columns are absent. The [binary removal](https://github.com/dronperminov/FastMatrixMultiplication/commit/575e82a528c2d2965aea22aa7f19fcd24625d099) explains why historical binary ranks and legacy addition counts are contextual only. A rational witness works over the complex numbers by scalar extension.

The [oblique table](sources/oblique.json) consists of ordinary rectangular targets. Of ten rows also covered by Perminov, two have subsequently been surpassed there, 9×11×15 from 949 to 948 and 12×13×13 from 1,270 to 1,265. Only the 9×11×11 row is used for a strict oblique comparison. See the [retrieval hashes](sources/revisions.json), [full standard extract](sources/standard.json) and [publication links](sources/papers.json).

**Scope of N1.** The label means a strict reduction against the specified repository, field, format, length and metric. Other publications can have different objectives or better counts. N0 marks controls, matches and results with no qualifying comparison. Each N1 row has a [comparison record with commit and witness](results/improvements.csv). No count is claimed minimal.

## N1 addition circuits

Both pairs retain the exact terms of the [published table](https://github.com/dronperminov/FastMatrixMultiplication/blob/28f5876c6f31eef50c03b5f72991104df2bd1dbb/docs/additions.md). Each gate adds or subtracts two earlier wires, with fanout and sign changes free. Neither circuit uses other scale factors.

| Ternary format | Length | Additions | Left / right / output | Change |
|---|---:|---:|---|---|
| [2×6×8](results/schemes/short_2x6x8.json) | 75 | 307 → **305** | 57 / 125 / 123 | Two fewer right-input gates |
| [3×8×8](results/schemes/short_3x8x8.json) | 146 | 487 → **486** | 82 / 172 / 232 | One fewer left-input gate |

The search removes a recoverable intermediate form or exchanges two forms for one, then reconstructs the required outputs by signed sums. Transposing the right encoder exposed the first saving. Reversal of a live linear graph with $n$ inputs, $m$ outputs and $g$ binary gates costs $g+m-n$ additions by counting incoming summands. The [replay](cse_search/exchange.py) checks both orientations. These formats lie outside the 35-row bracket. No strict circuit improvement was found inside it.

## N1 support reductions

For ordinary products $a×b×c$ of length $r$, naive additions equal $S-2r-ac$, with $S$ the total number of nonzeros in the three factors. The starting point in each comparison is the **lowest matching naive count** in the [scheme index](https://github.com/dronperminov/FastMatrixMultiplication/blob/28f5876c6f31eef50c03b5f72991104df2bd1dbb/schemes/status.json). The last two columns give the new circuit's additions and nontrivial edge scalings. They are separate from the support comparison.

| Format | Field | Length | Nonzeros | Naive additions | Circuit | Scales |
|---|---|---:|---:|---:|---:|---:|
| 2×4×5 | ZT | 33 | 241 → 240 | 165 → 164 | 105 | 0 |
| 2×4×6 | ZT | 39 | 292 → 291 | 202 → 201 | 137 | 0 |
| 2×5×5 | ZT | 40 | 298 → 290 | 208 → 200 | 156 | 0 |
| 2×6×6 | ZT | 56 | 659 → 616 | 535 → 492 | 258 | 0 |
| 3×3×5 | ZT | 36 | 265 → 259 | 178 → 172 | 116 | 0 |
| 3×3×6 | ZT | 42 | 389 → 382 | 287 → 280 | 162 | 0 |
| 3×4×6 | ZT | 54 | 494 → 488 | 368 → 362 | 215 | 0 |
| 3×6×6 | ZT | 82 | 1210 → 1005 | 1028 → 823 | 368 | 0 |
| 4×4×6 | ZT | 73 | 704 → 690 | 534 → 520 | 282 | 0 |
| 4×5×6 | ZT | 90 | 971 → 906 | 767 → 702 | 357 | 0 |
| 5×5×5 | ZT | 93 | 1045 → 967 | 834 → 756 | 365 | 0 |
| 5×5×6 | ZT | 110 | 1336 → 1194 | 1086 → 944 | 447 | 0 |
| 5×6×6 | ZT | 130 | 1717 → 1504 | 1427 → 1214 | 552 | 0 |
| 6×6×6 | ZT | 153 | 2215 → 1860 | 1873 → 1518 | 682 | 0 |
| 2×4×5 | Q | 32 | 512 → 420 | 438 → 346 | 185 | 97 |
| 4×4×4 | Q | 48 | 1072 → 681 | 960 → 569 | 317 | 188 |
| 4×4×6 | Q | 72 | 1129 → 936 | 961 → 768 | 400 | 108 |
| 9×11×11 | Q | 702 | 39287 → 30080 | 37784 → 28577 | 8219 | 3209 |

The 14 ZT results save 1,144 naive additions summed across one use of each format. The 3×3×5 scheme has 259 nonzeros and 116 circuit additions. A denser scheme takes just 107 additions. A support gain alone makes no prediction about area, power, error or elapsed time.

At 9×11×11 the [original dyadic factors](https://github.com/heht24-cyber/fmm-oblique-records/blob/8822c8e8dcb56e1a53a3cdc243ba14bba4d840bd/schemes_classic_le16/9x11x11_m702_dyadic.json.gz) have 39,287 nonzeros. Eighteen [paired elementary shears](results/oblique_steps.json) remove 9,207 while retaining all 702 products. Each shear adds a signed row to another on one factor and applies the inverse transpose on its partner. The inserted transformations cancel on the contracted axis. Identical circuit synthesis on both versions gives 9,710 and 8,219 additions. This last comparison uses a local baseline.

## Complex-rank intervals

For $2≤a≤b≤c≤6$, the lower endpoint is the supplied complex ordinary-rank column `rank_LB`. The [read-only extract](sources/lower.json) includes the original file digest. Lower proofs are inherited. Each upper endpoint has a newly checked characteristic-zero decomposition. The [joined table](results/bracket.csv) gives the witness names and separate support and circuit costs. ZT, Z and Q give the pinned upper bounds. The final column gives historical binary bounds in a different characteristic.

| Format | Complex interval | Gap | ZT | Z | Q | Lille | Historical F₂ |
|---|---|---:|---:|---:|---:|---:|---:|
| 2×2×2 | [7, 7] | 0 | 7 | 7 | 7 | 7 | 7 |
| 2×2×3 | [11, 11] | 0 | 11 | 11 | 11 | 11 | 11 |
| 2×2×4 | [14, 14] | 0 | 14 | 14 | 14 | 14 | 14 |
| 2×2×5 | [18, 18] | 0 | 18 | 18 | 18 | 18 | 18 |
| 2×2×6 | [21, 21] | 0 | 21 | 21 | 21 | 21 | 21 |
| 2×3×3 | [15, 15] | 0 | 15 | 15 | 15 | 15 | 15 |
| 2×3×4 | [20, 20] | 0 | 20 | 20 | 20 | 20 | 20 |
| 2×3×5 | [25, 25] | 0 | 25 | 25 | 25 | 25 | 25 |
| 2×3×6 | [30, 30] | 0 | 30 | 30 | 30 | 30 | 30 |
| 2×4×4 | [25, 26] | 1 | 26 | 26 | 26 | 26 | 26 |
| 2×4×5 | [31, 32] | 1 | 33 | 33 | 32 | 32 | 33 |
| 2×4×6 | [37, 39] | 2 | 39 | 39 | 39 | 39 | 39 |
| 2×5×5 | [37, 40] | 3 | 40 | 40 | 40 | 40 | 40 |
| 2×5×6 | [44, 47] | 3 | 47 | 47 | 47 | 47 | 47 |
| 2×6×6 | [51, 56] | 5 | 56 | 56 | 56 | 56 | 56 |
| 3×3×3 | [20, 23] | 3 | 23 | 23 | 23 | 23 | 23 |
| 3×3×4 | [26, 29] | 3 | 29 | 29 | 29 | 29 | 29 |
| 3×3×5 | [32, 36] | 4 | 36 | 36 | 36 | 36 | 36 |
| 3×3×6 | [38, 40] | 2 | 42 | 42 | 40 | 40 | 42 |
| 3×4×4 | [32, 38] | 6 | 38 | 38 | 38 | 38 | 38 |
| 3×4×5 | [38, 47] | 9 | 47 | 47 | 47 | 47 | 47 |
| 3×4×6 | [45, 54] | 9 | 54 | 54 | 54 | 54 | 54 |
| 3×5×5 | [44, 58] | 14 | 58 | 58 | 58 | 58 | 58 |
| 3×5×6 | [52, 68] | 16 | 68 | 68 | 68 | 68 | 68 |
| 3×6×6 | [59, 80] | 21 | 82 | 82 | 80 | 80 | 83 |
| 4×4×4 | [36, 48] | 12 | 49 | 49 | 48 | 48 | 47 |
| 4×4×5 | [43, 61] | 18 | 61 | 61 | 61 | 61 | 60 |
| 4×4×6 | [51, 72] | 21 | 73 | 73 | 72 | 73 | 73 |
| 4×5×5 | [49, 76] | 27 | 76 | 76 | 76 | 76 | 73 |
| 4×5×6 | [58, 90] | 32 | 90 | 90 | 90 | 90 | 89 |
| 4×6×6 | [65, 105] | 40 | 105 | 105 | 105 | 105 | 105 |
| 5×5×5 | [54, 93] | 39 | 93 | 93 | 93 | 93 | 93 |
| 5×5×6 | [64, 110] | 46 | 110 | 110 | 110 | 110 | 110 |
| 5×6×6 | [71, 130] | 59 | 130 | 130 | 130 | 130 | 130 |
| 6×6×6 | [77, 151] | 74 | 153 | 153 | 151 | 153 | 153 |

[Fawzi et al.](https://doi.org/10.1038/s41586-022-05172-4) obtained 47 products for 4×4×4 in characteristic two. [Kauers and Moosbauer](https://arxiv.org/abs/2212.01175) reported 5×5×5 lengths 95 in characteristic two and 97 over the integers. The current ternary length 93 also reduces modulo two. For 4×4×4, [Novikov et al.](https://arxiv.org/abs/2506.13131) used 48 complex products. [Dumas, Pernet and Sedoglavic](https://arxiv.org/abs/2506.13242) gave a rational algorithm with the same count, applicable to real inputs. The [216 other operations](https://arxiv.org/abs/2609.12027) reported for a later rank-48 algorithm underscore the limited scope of our rational support comparison.

## Structured computation and exponent checks

The [constructions and proofs](STRUCTURED.md) distinguish independent inputs from two reads of one commuting scalar array. The first three rows count quadratic products for packed upper outputs. For those rows the verifier equates the coefficients of $x_i x_j$ after collecting both orders. All other rows are bilinear. All counts in this section carry N0.

| Product | Order 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|
| Symmetric square | 4 | 10 | 20 | 35 | 56 |
| General square, upper output | 4 | 11 | 24 | 45 | 76 |
| Gram product | 5 | 15 | 28 | 55 | 81 |
| Upper triangular times upper triangular | 4 | 10 | 19 | 32 | 51 |
| Skew times skew | 1 | 9 | 20 | 48 | 113 |
| Lower entries of $QK^t$ | 6 | 17 | 34 | 63 | 110 |

A 4×4 product with upper triangular 2×2 blocks takes [28 integer products](results/schemes/walk_block4_lift.json) when the two lower-left blocks are zero. For the separate rectangular projection, embed three rows by copying row zero to row three. Project four rows back by adding row three minus row zero to row one, then dropping row three. The composition is the identity. The resulting 49-term restriction led to a [40-term lift](results/schemes/walk_oblique344_lift.json), above the standard length 38.

In real coordinates, Gauss's three-product rule gives complex lengths **21, 69, 144** for orders 2, 3, 4. The [eight-product quaternion rule](https://arxiv.org/pdf/2101.01025#page=25) gives **56, 184, 384**. The final order uses the rational 48-term matrix product. Using 49 ternary matrix terms instead gives 147 and 392, with halves still needed for the quaternion rule. [Makarov's 22-product construction](https://doi.org/10.1016/0041-5553(86)90203-X) permits commutative variables. It does not supply the ordered bilinear identity needed for quaternion blocks.

For rectangular volumes $v_i=a_i b_i c_i$ we use the [asymptotic sum inequality](https://conferences.mpi-inf.mpg.de/adfocs-17/material/FLG_L1.pdf#page=156). A decomposition of length $r$ bounds $\omega$ above by the solution $x$ of $\sum_i v_i^{x/3}=r$. For a single block the [exponent certificates](results/exponents.json) check $v^l<r^{3d}≤v^h$ by integer powers. The interval $[l/d,h/d]$ encloses the **upper-bound expression**. It gives no lower bound on $\omega$.

* The oblique length 702 gives [2.8116, 2.8117]. The smallest one-block expression here comes from the known 3×3×6 length 40, in [2.7742, 2.7743].
* The [separated sum](results/schemes/sum_335_245.json) of the two ternary lengths 36 and 33 gives $45^{x/3}+40^{x/3}=69$, hence [2.833, 2.834]. The stored integer floors bound both summands at each endpoint.

All support and circuit improvements leave the corresponding exponent unchanged. No finite-size crossover was timed. The structured and quadratic products receive no ordinary matrix exponent.

## Search and independent verification

The [search engine](search/README.md) uses 64-bit binary factors and two 64-bit sign planes for characteristic three, shared-factor flips, plus transitions, local reductions and matrix basis changes. The 84 deterministic walks included all nine requested open formats and structured seeds. Four workers executed 581,564,501 binary and 104,517,095 characteristic-three flips in 12.51 seconds including lifting and final descent. Exact sign lifting used the first Hensel step modulo four followed by parity and cardinality constraints. A failed fixed-support lift leaves other decompositions open. The [signed sparsifier](sparsify.cpp) also explores ternary flips and unimodular shears at constant length.

The [inventory](results/inventory.csv) covers **196 files** with all three linear circuits. The [independent checker](verify_fmm_schemes_exact.py) clears denominators exactly and checks 4,303,356 coordinates. It checks factor alphabets, height, nonzeros, gate indices, reconstructed linear forms and operation counts. Circuit synthesis uses shared signed pairs, exhaustive small residual searches and transposed graphs. The achieved counts are certified. Global circuit optimality is open.

Three isolated runs with bytecode disabled, respectively normal, optimized and warnings fatal, gave [identical receipts](R4.txt). Each rejected **2,619,812 of 2,619,812** tests. All support toggles, negative insertions and meaningful sign flips were compared with cached, independently expanded circuit coefficients. Every dropped term and false length was tested, and each gate input was replaced by a cyclic reference. Additional whole-file checks include incorrect output maps and broken references. Direct tensor-only tests changed each mode and removed a term in each file. The [parity record](results/parity.json) gives the receipt and proof digests.

## Formal certificate

[FastMatMulCert.lean](lean/FastMatMulCert.lean) compiled cleanly with version 4.37.1, warnings fatal, importing only `Init`. No proof holes, additional axioms, external mathematics library or native decision procedure are used.

| Theorems | Statement |
|---|---|
| `RankLE.add`, `rank_subadditive`, `finite_representable` | Concatenation and ordinary rank over rings |
| `RankLE.kron`, `rank_submultiplicative` | Product decomposition for commutative scalar rings |
| `flip_invariant`, `plus_transition` | Exact local identities in an arbitrary surrounding sum |
| `run_eq_contract`, `matrix_identity`, `RankLE.extend_mm` | Evaluation and extension of integral identities to arbitrary rings |
| `strassen_exact`, `sparse223_exact`, `sparse335_exact` | Exhaustive coefficient identities for 2×2×2, 2×2×3 and 3×3×5 |
| Corresponding `_rank`, `_cost`, `_identity` results | Length/support pairs 7/36, 11/52 and 36/259, ternary coefficients and universal evaluation |

The 2×2×3 example improves its seed from 54 to 52 nonzeros. The public minimum here is 48. The 3×3×5 certificate proves the N1 witness with 259 nonzeros. Its comparison with the catalog is an external data check.

[Reproduction notes](REPRODUCE.md) describe input retrieval, the exact file format and offline checks. [SHA256SUMS](SHA256SUMS) covers the release files.
