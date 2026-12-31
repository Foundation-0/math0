# Exact determinant, orthogonal design and LABS searches

**2026-12-29. CPU only. 200 verified witnesses. 4 N1 relative to the published frontier. 196 N0.**

I constructed and verified **W(184,95), W(184,127), W(184,143) and W(184,159)**. All four weights are among the 39 gaps at order 184 in [Perreault's Table 3](https://library.arithmoi.org/library/explorations/weighing-matrices-160/read/9/), reconstructed at `designs/frontier.txt:6`. I found no earlier construction for these four in the sources checked. The exact existence proofs are independent of that priority assessment. A separate [Mind37 survey](https://mind37.com/combinatorics/weighing) reports 15 gaps after additional constructions without naming the 15 weights. This limits how firmly one can establish worldwide priority.

| Family | N1 | N0 | Exact check | Catalog rows |
|---|---:|---:|---|---|
| Maximal determinant | 0 | 45 | Absolute Bareiss determinant vs reference | 2–46 |
| Binary Legendre pairs | 0 | 6 | Sums, every periodic shift and bordered Hadamard Gram | 47–52 |
| Weighing | 4 | 66 | Ternary alphabet and row Gram | 53–122 |
| Butson | 0 | 15 | Polynomial remainder modulo Φq | 123–137 |
| LABS | 0 | 64 | All aperiodic lags and reduced rational merit | 138–201 |

The [catalog](results/summary.csv) gives each exact value, reference, verdict, path and SHA-256. N0 means a known parameter or matched benchmark. It implies no new global optimum proof. OBSTRUCTION below always specifies the class excluded. Search misses alone have no such status.

## Four order-184 constructions

| w | Exact row Gram | Eight length-23 generators | Expanded matrix |
|---:|---|---|---|
| 95 | 95 I₁₈₄ | `designs/oct.txt:1` | [W184_95](results/weighing_butson/W184_95.json) |
| 127 | 127 I₁₈₄ | `designs/oct.txt:2` | [W184_127](results/weighing_butson/W184_127.json) |
| 143 | 143 I₁₈₄ | `designs/oct2.txt:2` | [W184_143](results/weighing_butson/W184_143.json) |
| 159 | 159 I₁₈₄ | `designs/oct2.txt:3` | [W184_159](results/weighing_butson/W184_159.json) |

Each generator f is even on Z/23. Across eight words, the total periodic correlation is w at zero and zero at the other 22 shifts. Their symmetric circulants commute. Substitution in the signed eight-square array cancels every off-diagonal block product. Each diagonal block is the sum of the eight squares and equals wI₂₃. The integer search first enforced support parity and correlation mod 4, then updated the sum of squared residuals by paired sign flips (`designs/oct.cpp:14–83`). The array appears at `designs/build_w.py:40–56`. The verifier checks the generators and every pair of expanded rows independently (`verify_orthogonal_designs_exact.py:114–125,397–419`).

I reconstructed the comparison set from the [published code and data](https://github.com/mik-tf/weighing-matrices-160/tree/bf611c29a57fb34a79fbf40717e1a2ff5754daf3). Direct sums, single tensor products, two circulants, ordinary doubling and the skew-doubling route via order 92 cannot account for the four weights. For the last route the necessary three-square weights 47, 63, 71, 79 are all 7 mod 8. See [Koukouvinos and Seberry](https://documents.uow.edu.au/~jennie/WEBPDF/1997_05.pdf#page=8) and `designs/NOTES.md:5–14`. **W(184,111) is N0** even though the same table leaves a gap. W(4,3) tensor [W(46,37)](https://documents.uow.edu.au/~jennie/WEB/WEB99/2circ-Wn.pdf#page=19) already supplies it.

Other searches used single and double circulants, and signed automorphism orbits on noncyclic groups in Goethals–Seidel arrays. Newer collections at [180](https://github.com/waydelyle/weighing-matrices-order-180), [196 and 180](https://github.com/nakanoh/weighing-matrix-196) and [200](https://github.com/nakanoh/weighing-matrix-200) cover the selected parameters there. The remaining N0 cases include six odd orders and eight orders congruent to 2 mod 4 (`designs/NOTES.md:36–40`). Unselected search transcripts are not part of this package.

**OBSTRUCTION** for eight symmetric length-23 circulants at odd w≥169. With at most 15 zeros, parity restricts the union of zero sets to 0 and at most three opposite pairs. Modulo 4 every nonzero shift must be a difference of zeros. All 165 enlarged sets have at most 21 distinct differences modulo 23. The full argument is at `designs/NOTES.md:33–34`. It leaves unrestricted existence untouched.

## Maximal determinants through 45

All 45 exact values match `maxdet/records.csv:2–46`. The original [Indiana URL](https://www.indiana.edu/~maxdet/) redirected and its archive returned HTTP 429. I used [Orrick–Solomon-derived certificates](https://github.com/daniel-munro/leaps-in-bounds/tree/main/certificates/hadamard-maxdet), pinned in `maxdet/sources.csv:2–35`, and the [live bounds](https://leapsinbounds.org/families/hadamard-maxdet/). Order 45 uses [Koza's December 25 update](https://leapsinbounds.org/constants/hadamard-maxdet-45/). The ten orders with a remaining gap in that comparison are below. These are full absolute determinants, with no normalization by powers of two.

| n | Attained and reference | n | Attained and reference |
|---:|---:|---:|---:|
| 23 | 2779447296000000 | 34 | 77371252455336267181195264 |
| 27 | 13293406466724593664 | 35 | 643148536034982720943685632 |
| 29 | 1188957517256767569920 | 39 | 6601231871033942749550047395840 |
| 31 | 81562485683814255296512 | 43 | 83123079059865600000000000000000000 |
| 33 | 8330254475782054156959744 | 45 | 11803187987795941461612556860247769088 |

The GMP search scored 25,872,590 flips over 1,280 starts from record perturbations, Hadamard minors and borders. It used exact rank-one adjugate updates and a rank-two determinant calculation for arbitrary replacements of two rows or two columns. The Ehlich–Wojtas two-block Gram was reached at 26, 30, 38, 42. At 22,34 its two-circulant form would require 42,66 respectively to be sums of two odd squares, impossible. See `maxdet/search.cpp:41–215` and `maxdet/NOTES.md:9–22`.

* **OBSTRUCTION** to any strict improvement by two row replacements or by two column replacements at the saved matrices, covering 30,360 pairs of indices across both orientations.
* **OBSTRUCTION** for the specified [partition Grams](maxdet/BLOCKS.md) at 23, 29, 31, 33, 45. Of 466,550 partitions, 275 passed the larger-square and divisibility tests before the additional tests. At 27, 35, 39, 43 some partitions remain unresolved (`maxdet/blocks.csv:2–13`).
* **OBSTRUCTION** at order 45 for matrices equivalent by sign changes to a matrix with all row and column sums constant. Koza's value is optimal in this class. The [proof](maxdet/REGULAR45.md) bounds the Gram spectrum, reduces strict improvement to a single cycle, then excludes 177,980 lifts of compressed supports. See `maxdet/EXTENDED.txt:1–9` for three-mode proof replay. The unrestricted maximum remains open.

## Legendre pairs below 200

The [mod-3 paper](https://arxiv.org/pdf/2101.03116) and [mod-5 report](https://www.ricam.oeaw.ac.at/files/reports/22/rep22-05.pdf) supply six binary pairs. [Kotsireas, Liu and Winterhof, November 2026](https://arxiv.org/pdf/2611.31067#page=2) still identify 115 as the smallest undecided binary case. I located no subsequent solution to the other nine in the published list.

| Status | Lengths, in ascending order |
|---|---|
| Verified N0 | 85, 87, 117, 129, 133, 147 |
| Derived Hadamard orders, same order | 172, 176, 236, 260, 268, 296 |
| Still unresolved in sources checked | 115, 145, 159, 161, 169, 175, 177, 185, 187, 195 |
| Least search residuals for those ten | 54, 104, 134, 140, 154, 164, 182, 194, 182, 138 |

Compression to d coordinates, m = ℓ/d, requires aggregate PAF (2ℓ+2)δ₀−2m. The search matched exact compressed correlations before enumerating small lift sets or running fiber-preserving tabu moves. All 36 tabu runs used 32 restarts of 9,000 steps. The score is the half-range sum of squares of (PAF_A+PAF_B+2)/4. Every stored lift projects back to its seed. At (ℓ,d,g)=(195,65,4), both joins were lifted, checking 78,732 individual sequences (`legendre/compression.txt:108–111`).

**OBSTRUCTION** for 30 specified common fixed multipliers across the ten lengths. The triples in `legendre/obstructions.py:8–22` use support counts, parity, fixed axes or characteristic 3. See `legendre/NOTES.md:7–28` for the proofs and [earlier multiplier work at 115](https://github.com/Bome2017/legendre-pairs-multipliers-115). No unrestricted nonexistence follows.

## Butson matrices through 36

The [Aalto monomial table](https://wiki.aalto.fi/spaces/Butson/pages/120482304/Matrices%2Bup%2Bto%2Bmonomial%2Bequivalence), [revised survey](https://arxiv.org/pdf/2404.09040v2#page=126) and additional sources in `designs/NOTES.md:42–59` support the [324-cell screen](designs/bh_status.csv). There are 143 existence entries, 138 prime-power exclusions, 31 additional determinant exclusions, and three further published zeroes. The sources report (15,12), (17,12), (30,5) as unknown. **Six other cells lack a firm status here**: (22,10), (26,10), (29,12), (30,10), (31,10), (35,12).

The 15 N0 witnesses cover all nine requested phase orders. The q=6 orders are 14, 18, 21, 22, 26, 31, 34. In particular the [public BH(31,6) seed](https://github.com/nia-e/hadamard-adjacent-stuff/blob/main/tensor/bh31.txt) passes exact verification despite an older question mark. The remaining witnesses are Fourier matrices of orders 3,4,5,7,8,9,10,12. For every pair of rows form the histogram polynomial of exponent differences modulo q. Subtract n from its constant term on the diagonal and divide by the monic Φq in Z[x]. Every remainder vanishes (`verify_orthogonal_designs_exact.py:202–238`).

**OBSTRUCTION** for BH(15,5). A determinant α would satisfy α times its conjugate = 15¹⁵. Modulo 3 the ring is reduced and conjugation raises to 3² since 9 ≡ −1 mod 5. Thus α vanishes mod 3. Repeated division by 3 contradicts the odd 3-adic valuation. Separate restricted searches excluded 13 one-border multiplier families and four two-circulant multiplier families (`designs/cores.txt:1–13`, `designs/pair10.txt:1–4`).

## LABS energies

All energies equal the best public witnesses located. [Packebusch–Mertens](https://arxiv.org/abs/1512.02475) distinguish unrestricted and skew optimality. I combined the [Bošković–Brglez–Brest archive](https://github.com/borkob/git_labs/tree/1aa123407636e48630174e0bf122037e369c1d68), [Zhang et al., Table II](https://arxiv.org/pdf/2504.00987v2#page=8), [October 2026 updates](https://github.com/discoveryathome/labs/blob/1e65ddd66191355ba5fd86b9788d6c02e9329a82/research/donor-60m-20261020/README.md) and [PR 7](https://github.com/discoveryathome/labs/pull/7). In particular the newer energies at 108, 114, 118, 119 are 666, 761, 799, 771. Source selection and decoding are at `labs/NOTES.md:5–18`. Merit factors are reduced fractions N²/(2E).

| N range | Eight exact energies, by increasing N |
|---|---|
| 67–74 | 241 250 274 295 275 300 308 341 |
| 75–82 | 329 334 358 347 339 352 372 377 |
| 83–90 | 377 430 414 439 431 448 432 453 |
| 91–98 | 477 490 486 499 479 520 536 529 |
| 99–106 | 553 578 578 567 555 600 620 645 |
| 107–114 | 645 666 658 707 687 728 736 761 |
| 115–122 | 745 802 786 799 771 824 844 885 |
| 123–130 | 893 922 846 875 887 932 920 945 |

The 64 general and 32 odd-length skew runs evaluated 8,237,613,056 neighboring moves, including repeats. The first half of each run was blind, the second allowed reference seeding. No strict drop occurred (`labs/search.cpp:48–164`, `labs/trials.csv:2–97`). **OBSTRUCTION** around each specific saved center. Every sequence at Hamming distance 1 through 5 has strictly greater energy. Across 6,449,079,792 neighbors the minimum increases by shell were 28, 108, 144, 144, 128. See `labs/NOTES.md:36–56` for the exact polynomial expansion, enumeration, independent strictness check and replay. This establishes local optimality only.

## Verification and Lean handoff

Run from the workspace root with no network or third-party Python packages.

```sh
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
python3 -I -B verify_orthogonal_designs_exact.py
python3 -I -B verify_orthogonal_designs_exact.py --full
python3 -I -B run_r4.py
sha256sum -c SHA256SUMS
```

The standard verifier checks every witness, rejects 615 mutations and checks search logs. The three timed standard runs took 733–847 ms here. For the large N0 group arrays it checks every shift and reduces the Gram by the group action (`verify_orthogonal_designs_exact.py:139–172`). For distinct block rows the two diagonal columns depend on the index sum and the two others on the difference. Both parts vanish separately for every group element. The optional full pass directly checks every row pair and rescans 213 generator sets, taking 1,116–1,858 ms on the same run. Times include interpreter startup and vary with load. The longer enumeration proofs and heuristic searches have separate replay commands in the family notes.

The verifier pins the catalog digest, enforces one-to-one file coverage and recomputes mathematical invariants. Independent negative controls include altered signs, weights, dimensions, phases, sum-preserving transpositions and scores. Equivalent changes can preserve the mathematics, so separate digest tests require the exact archived bytes (`verify_orthogonal_designs_exact.py:309–378,559–590`). `run_r4.py:12–35` checks all Python sources for bare assertions and compares stdout byte-for-byte across the three modes. See [R4.txt](R4.txt). The checksum manifest excludes itself.

[OrthogonalDesigns.lean](lean/OrthogonalDesigns.lean) is compiled and kernel-checked for Lean v4.37.1 with only `import Init`: `lake build` returns RC=0 and `lake env leanchecker --fresh OrthogonalDesigns` returns RC=0. The file states 38 theorems with 0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide` and 0 `unsafe`. Lines 82–137 give Gram and Kronecker closure, 139–354 give the two-circulant bordered Legendre construction, 358–418 give the integral Laurent coefficient and Golay power identities, and 420–485 give the strengthened bound E≥⌊N/2⌋ and E≡⌊N/2⌋ mod 4. One elaboration fix was needed for Lean 4.37.1: the zero case of `shifted` (line 158) now uses `unfold shift; simp` because `simp [shift]` makes no progress under this version. No theorem statement was changed.
