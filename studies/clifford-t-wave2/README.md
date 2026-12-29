# Original-width Clifford+T synthesis, wave 2

**29 December 2026 · 45 of 45 source operators verified · zero added wires**

Across the 43 unambiguous inputs, **15 circuits use fewer T gates** than the best applicable counts found in this audit, including the earlier study. Twelve are outside the eight earlier wins. The other three improve those wins. **25 more circuits tie the best count and improve on an audited T-count and depth pair.** Three reproduce existing pairs.

Two further inputs require an explicit interpretation of repeated operands and are excluded from those totals.

The strongest evidence is the exact gate listings and the independent proofs. The comparisons are dated upper bounds. They do not establish world priority, global minimum T-count or global minimum T-depth. One count gain, `fprenorm`, is against a fresh software run only. Fourteen of the fifteen have a paper comparison as well.

| Selected operator | Earlier comparison | Here, T / depth | What changed |
|---|---:|---:|---|
| `ham15-med` | 180 / 139 | **153 / 46** | Rebuilt the output functions using a shorter nonlinear path. |
| `qcla_mod_7` | 187 / 120 | **155 / 44** | Iterated phase fusion across internal H gates. |
| `ham15-high` | [936 T][s1] | **749 / 265** | Factored conditional updates, repaired signs, then fused phases. |
| `hwb12` | [85,233 T][s2] | **74,973 / 24,376** | Replaced mirrored ladders and proved 665 slice pairs. |
| `gf2^256_mult` | 6,237 T derived from the [99-term seed][s3] | **6,037 / 8** | Mixed subfield products, conjugate evaluations and overlapping supports. |
| `csum_mux_9` | [71 T][s4] / 69 measured | **71 / 6** | Shared controls, Gram factors and a parity carried between stages. |

## What was compared

The [source snapshot][s5] is `meamy/feynman` at **`cbf70f6ba1dd743c929f838cf1482f83407ee170`**. All 45 DotQC filenames are covered. The 44 [QASM names][s6] form a subset. DotQC defines the comparison, including its wire order. The [12 QASM 3 examples][s7] belong to a separate suite with control flow and resets. No claims are made for those programs or for bytewise interchangeability of the formats.

The circuit acts on **every** value of every wire in `.v`. We retain the full reversible extension even when only some inputs or outputs were declared or the original initialized work bits. The proof compares the entire unitary up to one global eighth root of unity. No measurement, postselection, clean initialization, tracing out or wire relabeling is used. Every output circuit exposes all original wires.

[Previous study, PR #454][s8] used head `8b10b51657b721b230dede7f977078908f101d7e`. The [13 earlier listings and measurements](prior/previous.tsv) identify the eight strict results as `adder_8` 79, `csla_mux_3` 39, `ham15-low` 85, `ham15-med` 180, `mod_mult_55` 17, `qcla_adder_10` 79, `qcla_com_7` 67 and `qcla_mod_7` 187. The 47 T on `rc_adder_6` was a tie.

All 13 earlier pairs are strictly dominated here. Seven have lower counts, including two transfers of better public multiplier seeds. Of the eight earlier wins, the three count gains are **85 → 81**, **180 → 153** and **187 → 155**. All eight have lower depth.

### Comparison rules

* **N1 T** marks a strict count reduction against the lowest applicable comparison, including earlier outputs, papers, inspected files, public seeds and the simple derived tower bound. **N1 D** marks a count tie against that threshold and lower depth at no greater count than the best audited pair by count then depth, including the earlier study.

  **N0** marks a reproduced pair or an excluded input. These are evidence labels for this comparison set.

* Of the 25 N1 D rows, 19 have an earlier measured pair at exactly that count. The six multipliers of degrees 6, 7, 8, 9, 10 and 16 match known parity counts with no measured prior depth here at that count. Their gains are against actual higher-count listings. Credit for those parity counts belongs to the [seed authors](seeds/README.md).

* The [baseline audit](prior/BASELINES.md) separates published values from reruns and expanded phase matrices. The [source table](prior/baselines.tsv) includes T-par, GTO, PyZX + TODD, no-auxiliary TODD, FastTODD, alternate multiplier inputs, AlphaTensor-Quantum, VarTODD and QArena. Separate columns show expanded sizes and counts.

  Internal-H ancillas, extra clean wires, measurements and discounted Toffoli or CS gadgets are excluded from the direct test. Width matches and names on external results have weaker evidential force than replaying a proof on the full interface.

* [Published dirty-wire MCT schedules][s9] already give depth $4(c-1)$ with $c-2$ borrowed wires, as in these Barenco cases. The depth-three core of `mod5_4` is a standard Toffoli. Improvements over measured files on these rows confer no priority for the depths themselves. [Grover already has a zero-T listing][s10].

* **Two conditional rows** are `cycle_17_3` and `mod_adder_1048576`. Their original ternary phase instructions reuse an operand, for example `Z 8 h 8`. We define the diagonal sign by the literal Boolean monomial, so $x_8 x_h x_8=x_8 x_h$. The resulting proofs are exact under that convention. If the format rejects aliasing, the original text is ill-formed.

  We do not guess an intended wire or compare these as record wins.

## Full scorecard

Each circuit name links to its primitive listing. Raw cost charges seven T for each ternary Z, Zd or Toffoli, even on conditional rows, and one for T or its inverse. Paper includes preprints and, for the largest adder, the T-par archive. External includes public submissions and software runs. An entry of none means no applicable figure was located.

File is the lexicographically least pair from the [160 inspected files](prior/files.tsv), with shorthand defined in the [audit](prior/BASELINES.md). External and paper entries link directly to their sources. Pairs use **T / T-depth**. Proof abbreviations are defined below. [Machine-readable scorecard](scorecard.tsv) · [full metrics with H counts and global phases](metrics.tsv).

### Strict count improvements

| Circuit | Wires | Raw | Paper | External | File | Previous | Wave 2 | CX | Tag | Proof |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|---|
| [`fprenorm`](circuits/fprenorm.qc) | 10 | 112 | none | [94][s11] | 94 / 40 Feynopt | none | **60 / 12** | 261 | N1 T | B |
| [`gf2^32_mult`](circuits/gf2%5E32_mult.qc) | 96 | 7,168 | [3,213][s12] | [3,213][s12] | 4,128 / 47 Tpar | none | **437 / 5** | 26,312 | N1 T | A |
| [`gf2^64_mult`](circuits/gf2%5E64_mult.qc) | 192 | 28,672 | [3,817][s12] | [3,817][s12] | 16,448 / 569 Feynopt | none | **1,333 / 7** | 148,077 | N1 T | A |
| [`gf2^128_mult`](circuits/gf2%5E128_mult.qc) | 384 | 114,688 | [11,545][s12] | [11,545][s12] | 65,664 / 1,145 Feynopt | none | **2,901 / 8** | 619,989 | N1 T | A |
| [`gf2^256_mult`](circuits/gf2%5E256_mult.qc) | 768 | 458,752 | [34,731][s12] | [34,731][s12] | none | none | **6,037 / 8** | 2,444,799 | N1 T | A |
| [`ham15-high`](circuits/ham15-high.qc) | 20 | 2,457 | [936][s1] | [936][s1] | 1,001 / 821 TfP | 1,587 / 1,105 | **749 / 265** | 2,859 | N1 T | B |
| [`ham15-low`](circuits/ham15-low.qc) | 17 | 161 | [89][s1] | [88][s13] | 88 / 56 TfP | 85 / 71 | **81 / 34** | 298 | N1 T | B |
| [`ham15-med`](circuits/ham15-med.qc) | 17 | 574 | [193][s1] | [184][s14] | 184 / 123 TfP | 180 / 139 | **153 / 46** | 1,204 | N1 T | B |
| [`hwb6`](circuits/hwb6.qc) | 7 | 105 | [66][s1] | [63][s15] | 63 / 34 TfP | 67 / 53 | **59 / 26** | 250 | N1 T | B+C |
| [`hwb8`](circuits/hwb8.qc) | 12 | 5,887 | [3,200][s1] | [3,200][s1] | 3,517 / 2,276 PyZX | none | **2,607 / 1,006** | 10,933 | N1 T | B |
| [`hwb10`](circuits/hwb10.qc) | 16 | 29,939 | [15,681][s16] | [15,681][s16] | 16,401 / 9,426 Feynopt | none | **14,374 / 5,172** | 51,830 | N1 T | B×80, P×64 |
| [`hwb11`](circuits/hwb11.qc) | 15 | 84,196 | [44,188][s2] | [44,188][s2] | 45,614 / 27,151 Feynopt | none | **35,825 / 12,652** | 140,573 | N1 T | B×278 |
| [`hwb12`](circuits/hwb12.qc) | 20 | 171,465 | [85,233][s2] | [85,233][s2] | none | none | **74,973 / 24,376** | 244,789 | N1 T | B×439, P×226 |
| [`mod_red_21`](circuits/mod_red_21.qc) | 11 | 119 | [64][s1] | [64][s1] | 65 / 41 TfP | none | **62 / 23** | 139 | N1 T | B |
| [`qcla_mod_7`](circuits/qcla_mod_7.qc) | 26 | 413 | [204][s1] | [202][s17] | 202 / 97 TfP | 187 / 120 | **155 / 44** | 1,112 | N1 T | B |

### Count ties with depth improvements against measured pairs

| Circuit | Wires | Raw | Paper | External | File | Previous | Wave 2 | CX | Tag | Proof |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|---|
| [`adder_8`](circuits/adder_8.qc) | 24 | 399 | [153][s1] | [153][s1] | 156 / 40 TfP | 79 / 58 | **79 / 24** | 282 | N1 D | A |
| [`barenco_tof_4`](circuits/barenco_tof_4.qc) | 7 | 56 | [24][s1] | [24][s1] | 24 / 24 TfP | none | **24 / 12** | 46 | N1 D | A+C |
| [`barenco_tof_5`](circuits/barenco_tof_5.qc) | 9 | 84 | [32][s1] | [32][s1] | 32 / 32 TfP | none | **32 / 16** | 68 | N1 D | A+C |
| [`barenco_tof_10`](circuits/barenco_tof_10.qc) | 19 | 224 | [72][s1] | [72][s1] | 72 / 72 TfP | none | **72 / 36** | 178 | N1 D | B |
| [`csla_mux_3`](circuits/csla_mux_3.qc) | 15 | 70 | [40][s1] | [40][s1] | 40 / 34 TfP | 39 / 39 | **39 / 9** | 374 | N1 D | A |
| [`csum_mux_9`](circuits/csum_mux_9.qc) | 30 | 196 | [71][s1] | [71][s1] | 71 / 69 TfP | none | **71 / 6** | 926 | N1 D | P |
| [`gf2^4_mult`](circuits/gf2%5E4_mult.qc) | 12 | 112 | [39][s18] | [39][s18] | 39 / 37 TfP | none | **39 / 4** | 359 | N1 D | A |
| [`gf2^5_mult`](circuits/gf2%5E5_mult.qc) | 15 | 175 | [59][s18] | [59][s18] | 59 / 54 TfP | none | **59 / 4** | 610 | N1 D | A |
| [`gf2^6_mult`](circuits/gf2%5E6_mult.qc) | 18 | 252 | [77][s18] | [69][s19] | 77 / 77 TfP | none | **69 / 4** | 999 | N1 D | A |
| [`gf2^7_mult`](circuits/gf2%5E7_mult.qc) | 21 | 343 | [101][s20] | [97][s21] | 101 / 100 TfP | none | **97 / 5** | 1,650 | N1 D | A |
| [`gf2^8_mult`](circuits/gf2%5E8_mult.qc) | 24 | 448 | [123][s18] | [99][s22] | 154 / 122 TfP | 115 / 114 | **99 / 5** | 1,759 | N1 D | A |
| [`gf2^9_mult`](circuits/gf2%5E9_mult.qc) | 27 | 567 | [139][s20] | [135][s23] | 215 / 164 TfP | none | **135 / 5** | 2,796 | N1 D | A |
| [`gf2^10_mult`](circuits/gf2%5E10_mult.qc) | 30 | 700 | [157][s20] | [139][s24] | 252 / 193 TfP | none | **139 / 5** | 3,441 | N1 D | A |
| [`gf2^16_mult`](circuits/gf2%5E16_mult.qc) | 48 | 1,792 | [425][s12] | [261][s25] | 1,040 / 24 Tpar | 267 / 267 | **261 / 6** | 10,049 | N1 D | A |
| [`mod5_4`](circuits/mod5_4.qc) | 5 | 28 | [7][s26] | [7][s26] | 7 / 4 TfP | none | **7 / 3** | 28 | N1 D | A+C |
| [`mod_adder_1024`](circuits/mod_adder_1024.qc) | 28 | 1,995 | [933][s1] | [931][s27] | 931 / 694 TfP | none | **931 / 295** | 5,423 | N1 D | B |
| [`mod_mult_55`](circuits/mod_mult_55.qc) | 9 | 49 | [20][s1] | [18][s28] | 18 / 11 TfP | 17 / 14 | **17 / 6** | 59 | N1 D | A+C |
| [`qcla_adder_10`](circuits/qcla_adder_10.qc) | 36 | 238 | [131][s1] | [131][s1] | 132 / 59 TfP | 79 / 79 | **79 / 15** | 1,028 | N1 D | A |
| [`qcla_com_7`](circuits/qcla_com_7.qc) | 24 | 203 | [91][s1] | [86][s29] | 86 / 34 TfP | 67 / 49 | **67 / 17** | 297 | N1 D | A |
| [`qft_4`](circuits/qft_4.qc) | 5 | 69 | [64][s1] | [59][s30] | 59 / 52 TfP | none | **59 / 39** | 101 | N1 D | C |
| [`rc_adder_6`](circuits/rc_adder_6.qc) | 14 | 77 | [47][s2] | [47][s2] | 47 / 30 Feynopt | 47 / 35 | **47 / 14** | 109 | N1 D | P |
| [`tof_4`](circuits/tof_4.qc) | 7 | 35 | [23][s2] | [23][s2] | 23 / 9 Tpar | none | **23 / 8** | 36 | N1 D | P+C |
| [`tof_5`](circuits/tof_5.qc) | 9 | 49 | [31][s2] | [31][s2] | 31 / 12 Tpar | none | **31 / 10** | 56 | N1 D | P+C |
| [`tof_10`](circuits/tof_10.qc) | 19 | 119 | [71][s2] | [71][s2] | 71 / 27 Tpar | none | **71 / 20** | 136 | N1 D | P |
| [`vbe_adder_3`](circuits/vbe_adder_3.qc) | 10 | 70 | [23][s1] | [23][s1] | 23 / 17 TfP | none | **23 / 9** | 55 | N1 D | A |

### Tied pairs and conditional inputs

| Circuit | Wires | Raw | Paper | External | File | Previous | Wave 2 | CX | Tag | Proof |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|---|
| [`barenco_tof_3`](circuits/barenco_tof_3.qc) | 5 | 28 | [16][s2] | [16][s2] | 16 / 8 Tpar | none | **16 / 8** | 24 | N0 | A+C |
| [`cycle_17_3`](circuits/cycle_17_3.qc) | 35 | 4,739 | [1,797][s26] | [1,797][s26] | 1,975 / 1,360 Feynopt | none | **1,725 / 628** | 6,857 | N0 conditional | A×3 |
| [`grover_5`](circuits/grover_5.qc) | 9 | 336 | [154][s1] | [0][s10] | 0 / 0 TfP | none | **0 / 0** | 0 | N0 | C |
| [`mod_adder_1048576`](circuits/mod_adder_1048576.qc) | 58 | 17,290 | [7,298][s31] | [7,298][s31] | 7,298 / 1,910 Tpar | none | **6,675 / 2,323** | 25,106 | N0 conditional | A×17, P×3 |
| [`tof_3`](circuits/tof_3.qc) | 5 | 21 | [15][s2] | [15][s2] | 15 / 6 Tpar | none | **15 / 6** | 20 | N0 | P+C |

## Joint frontier and engineering costs

[The merged frontier](frontier.tsv) is computed from [69 public pairs](prior/frontier.tsv), the previous listings and the new listings. It coalesces equal points and removes a pair only if another has no greater cost in either coordinate and a strict gain in at least one. A count-only source never supplies a fictitious depth.

After the two conditional rows are set aside, 38 of 41 circuits with measured external pairs have lower depth at no greater count than the lowest-count file, breaking ties by depth. The other three match. For `hwb12` and `gf2^256_mult` we have counts only.

Four unambiguous circuits retain another tradeoff. In each case T-par has a shorter schedule at a higher count. Source labels distinguish [the AMM paper][s32] from the [T-par listings][s31].

| Operator | Lower count here | Shorter prior depth |
|---|---:|---:|
| `mod_adder_1024` | 931 / 295 | 1,011 / 250 |
| `qcla_adder_10` | 79 / 15 | 162 / 11 |
| `qcla_com_7` | 67 / 17 | 95 / 11 |
| `qcla_mod_7` | 155 / 44 | 249 / 29 |

The objective orders T-count, T-depth and CX count lexicographically. It assumes arbitrary two-wire connectivity. The Clifford volume can be large. The 256-bit multiplier requires **2,444,799 CNOTs**. Even `adder_8` increases from 136 to 282 CNOTs to lower depth from 58 to 24 at fixed count. These schedules give no guarantee on routing, total latency, CX-capped contests or physical cost.

## The algebra behind the reductions

### 1. What does a T gate buy?

Write $\omega=e^{i\pi/4}$. On a binary parity $p$, a T gate contributes the phase $\omega^{p(x)}$. If the parity has support $I$, its integer lift modulo eight is

$$p(x)=\sum_{i\in I}x_i-2\sum_{i<j\in I}x_ix_j+4\sum_{i<j<k\in I}x_ix_jx_k\pmod 8.$$

Consequently a diagonal block with odd parities $p_j$ has the binary symmetric signature $S=\sum_j p_j^{\otimes3}$. Repeated indices matter. The entries $S_{iii}$ and $S_{iij}$ constrain the linear and quadratic residues left after Clifford corrections. Keeping only distinct-index cubic coefficients would identify a single T with the identity.

Conversely, once the signatures agree, remaining differences are even linear coefficients and multiples of four on quadratic terms. S, Z and CZ implement those differences.

Thus minimum T-count for this **fixed diagonal phase problem**, with the linear action factored off and Clifford corrections free, is symmetric rank over $\mathbb F_2$. Every nonzero parity can be exposed reversibly in the original register. This is the [phase-polynomial and Reed–Muller correspondence][s33] used by [TODD][s34]. Internal H gates change the optimization problem.

### 2. Why can a multiplier be much cheaper than its Toffoli expansion?

The source implements $(a,b,c)\mapsto(a,b,Lc+B(a,b))$. The initial accumulator is arbitrary. [The input audit](check_multipliers.py) propagates symbolic coefficients through every original Fourier sandwich and checks the image of every mixed monomial $a_i b_j$ against reduction of $x^{i+j}$.

The implementation preserves the source's CNOT network $L$ before entering the output Fourier basis. The remaining sign is $(-1)^{z\cdot B(a,b)}$.

A bilinear decomposition $B=\sum_i u_i(a)v_i(b)w_i$ yields terms $u_i v_i (z\cdot w_i)$. Each isolated term has a seven-parity implementation. Restriction of a symmetric decomposition to one leg in each of the three registers gives a bilinear decomposition in the opposite direction.

In this model, for bilinear rank $\mu$ and phase count $\delta$, $\mu\le\delta\le7\mu$ as in [Mazumder, Remark 47][s35]. Products can share parity labels. A four-T relative Toffoli incurs a control-dependent phase that must cancel or be repaired. Saving one product therefore has no universal four-T exchange rate.

**The 32-bit exception.** The [exact input][s36] uses $x^{32}+x^7+x^5+x^3+x+1$. It vanishes at 1. The coprime factors in low-bit coefficient encoding are `0x55`, `0x7`, `0xb`, `0x3d5` and `0x154b`. The first is $(x+1)^6$. Chinese remaindering gives a truncated length-six product over bits and fields of degrees 2, 3, 9 and 12.

The degree-12 product uses five degree-four evaluations. Their combined support before translations costs $69+17+29+135+5\cdot39=445$. Eight overlaps bring it to **437**. The [QArena degree-32 field][s37] is a different operator. The [input discrepancy checks](prior/BASELINES.md) also explain the exclusions on certain V-branch field data.

**The large fields.** [The construction](engine/fields.py) writes degree-$m$ field elements in a basis of size $k=m/4$ over $K=\mathbb F_{16}$. A degree-below-$k$ polynomial product needs $2k-1$ evaluation values. Use the leading coefficient at infinity, all 16 finite points of $K$, and $b$ conjugate pairs $(u,u^{16})$ in $\mathbb F_{256}$, where $17+2b=2k-1$.

The second product in each pair is the Frobenius image of the first. Evaluation, interpolation, reduction and the dual output map all become binary linear maps pulled back into the parity labels. No register is allocated for a subproduct.

**Why translation saves one T per join.** Include an uncharged zero column with each odd-size support. Cardinality is now even and the first and second binary moments vanish for a pure trilinear sign. Expanding $(p+s)^{\otimes3}$ shows that translating the whole support by $s$ preserves the signature. Translate the next zero onto a previous nonzero label.

That shared label cancels, leaving at most $t-1$ additional paid labels for a $t$-term group. Recompute the Clifford difference after merging. The [degree-four][s38] and [degree-eight][s3] lists give $1+17(39-1)+b(99-1)$.

| Degree | $b$ | Only degree-eight seeds | Mixed, before overlap | Here | Fixed-phase lower bound | T-depth |
|---:|---:|---:|---:|---:|---:|---:|
| 64 | 7 | 1,485 | 1,356 | 1,333 | 449 | 7 |
| 128 | 23 | 3,069 | 2,940 | 2,901 | 897 | 8 |
| 256 | 55 | 6,237 | 6,108 | 6,037 | 1,793 | 8 |

The two intermediate columns are derived costs, without independent priority claims. Even allowing joins on the pure degree-eight construction gives 1,471, 3,039 and 6,175. For the smaller fields through degree 16 we transfer known supports in the appropriate basis and synthesize the missing Clifford data. [The attribution table](seeds/README.md) identifies each submission.

### 3. What does a Hadamard prevent?

For a wire carrying $v$, H introduces a path variable $y$ and a factor $2^{-1/2}(-1)^{vy}$. A parity survives across that boundary when it remains a linear combination of the current wires, up to an affine complement. [The folding pass](engine/fold.py) records the row space at each boundary and places each phase only where a witness for that combination exists.

Complements reverse the angle up to a scalar. Equal phase gadgets fuse by addition modulo eight, the same local identity used in [ZX phase simplification][s39]. The path variable remains symbolic. We use disjoint-wire H commutations and repeated synthesis to expose new legal sites. A parity missing from the row space cannot simply be scheduled at that boundary.

The implementation covers this phase-gadget fragment of ZX reasoning.

[The C11 kernel](engine/flip.c) searches the parity support in a fixed frame. For direction $z\ne0$, represent the pair $\{v,v+z\}$ by one quotient point. In coordinates with $z$ a basis vector, toggling pairs preserves the order-three signature precisely when the selected quotient points have zero constant, linear and quadratic moments.

The kernel solves those equations by bit-packed Gaussian elimination. It tries deterministic and seeded differences, allows an extra empty pair and alternates reductions with neutral flips. It also toggles affine four-flats, which have vanishing moments through degree three. Puncturing zero gives the familiar 15-label spider nest.

This samples moves in the punctured $\mathrm{RM}(n-4,n)$ code. The Lempel routine splits an alternating Gram matrix into hyperbolic planes for shared-control products in `csum_mux_9`.

The C kernel uses runtime AVX-512F dispatch for wide row XORs and a scalar fallback. Its local capacity is 96 coordinates and 636 terms. The large arithmetic constructions compose smaller supports in Python. [The build log](receipts/regeneration.txt) records 253,419 trials in the final driver, 40 reducing TODD moves, 381 neutral TODD moves and 170 flat moves.

Counters include alternatives discarded by the final cost comparison. They are not savings estimates.

### 4. Where does the next lower bound sit?

For a fixed support $P$, the exact minimum number of independent parity classes is

$$\max_{\varnothing\ne A\subseteq P}\left\lceil |A|/\operatorname{rank}(A)\right\rceil.$$

An independent class extends to a reversible basis. [The scheduler](engine/core.py) uses shortest augmenting exchanges in binary matroid partition, followed by CNOT elimination, duplicate panel cancellation and a transposed elimination option. An arbitrary pairwise conflict graph misses higher-order dependence. The scheduler optimizes each fixed block.

The choice of support, H commutations and block assignment is heuristic. Independently, with $n$ wires, every circuit needs at least $\lceil T/n\rceil$ layers at that T-count. **All 12 multiplier listings attain this universal bound.**

For the phase lower bound, let $A$ have the paid parity columns of a pure cubic decomposition, and let $N$ be their count. Vanishing repeated-index moments give $AA^\top=0$. For a unital product the contraction map has trivial kernel. Testing each input against the unit detects that input, and products with the unit span the output space.

Thus $A$ has rank $3m$, even for the degree-32 ring. Self-orthogonality gives $N\ge6m$. Equality would make the row space self-dual. It would contain the all-ones word, whose contraction $AA^\top$ vanishes, a contradiction. This gives **$6m+1$**, hence 193 for the ring. See [the isotropy bound][s40].

For a field, any nonzero direction has contraction rank at least $2m$. Select a nonzero component. The other two registers have a nonsingular cross pairing by invertibility of multiplication or nondegeneracy of the corresponding nonzero functional on products. Adjoin a zero column if needed to make $N'$ even, then adjoin the all-ones row.

This gives a binary code of dimension $3m+1$. Any nonconstant codeword and its complement have the same contraction. On their even support of size $h$, all original rows have even weight by self-orthogonality. The even subspace has the all-ones radical, so the contraction has rank at most $h-2$. The minimum distance is at least $2m+2$.

This is the slice-to-weight argument of [Mazumder][s41] and the [previous study][s8].

Apply the binary Griesmer bound $G=\sum_{j=0}^{3m}\lceil(2m+2)/2^j\rceil$. To see the recurrence, puncture on the support of a minimum-weight word of weight $d$. Dimension drops by one and the residual distance is at least $\lceil d/2\rceil$ by comparing each word with its translate by the removed word. Iterate.

Since $N'$ is even and at most $N+1$, we have $N\ge2\lceil G/2\rceil-1$. [All twelve calculations](receipts/multipliers.tsv) are reproducible. The remaining gap is substantial. A stronger fixed-phase proof needs constraints on simultaneous slice factorizations. A lower bound for arbitrary Clifford+T also has to survive changes of path variables and cancellations in the Hadamard sums.

## Reversible resynthesis beyond one phase block

* [Hamming and HWB6 details](special/README.md) give the Boolean search spaces, ranks and intermediate costs. For `ham15-med` a shorter control path leaves a nine-dimensional deficit among the output functions. Products in available control frames supply eight directions, and one temporary update supplies the ninth.

  For `ham15-high` the conditional factoring and sign corrections reach 919 T before iterative folding reaches 749.

* [Larger HWB circuits](engine/reversible.py) contain repeated compute, use and uncompute patterns on unrestricted work wires. A borrowed bit initially holding $t$ can be toggled by $F$ and restored. Two applications controlled by $t$ and $t+F$ leave only the Boolean difference.

  The implementation pairs such updates across the intervening control change and reverses the preparation. [Sign repair](engine/repair.py) expresses residual signs in the span of intermediate wire functions and pairwise products. Z and decomposed CZ provide those corrections. Any uncovered product requires an exact phase correction.

* [The arithmetic constructions](extras/make.py) factor the two controlled permutations of `fprenorm` into three involutions, with the shared middle one controlled by the XOR of the original controls. For `mod_red_21` two carry updates are combined.

  Fourteen relative Toffolis cost 56 T and the residual corrections take six more. [The direct gadgets](engine/gadgets.py) also implement the Barenco gates, VBE, CSUM and the single-product `mod5_4`.

* For `grover_5` the oracle acts only in the $e=0$ subspace. The diffusion part conjugates a controlled X on $e$ by Hadamards, so it acts only in the $e=1$ subspace. Each controlled workspace computation is undone, including on arbitrary borrowed bits. The two involutions commute and their four repetitions cancel. The initial X and six H gates remain. The full matrix check also proves this simplification.

* `qft_4` and `mod_adder_1024` reschedule [two public TfP listings](seeds/README.md) at unchanged T-count. The separate 975-T modular construction remains reproducible as an intermediate experiment. [The rebuild driver](engine/rebuild.py) specifies all seed choices. The build reproduces the selected paths and factorizations, including manually selected masks and templates. It does not repeat every exploratory search.

## Independent full-space verification

[verify.py](verify.py) is a standalone Python standard-library implementation. It imports no optimizer, reads no synthesized parity certificate and uses no bare assertions. It pins each original by SHA-256, checks the full ordered interface, validates arity and distinct operands, and accepts only `H`, `S`, `S*`, `T`, `T*`, `X`, `Y`, `Z` and `CNOT` in candidates.

Reference-only aliases and macros are handled separately. The clocks start at zero. A gate synchronizes its operands to their maximum clock, adding one for a T or inverse T. The largest final clock gives the exact depth of the written dependency graph. The proof is independent of these costs.

| Code | How equality is established |
|---|---|
| P | Equal Hadamard path dimensions, affine output labels and full multilinear phase polynomials over $\mathbb Z_8$ up to a constant. Paths are indexed by wire and local H number. |
| A | Sum out paired H selectors and compare the resulting Boolean algebraic normal forms and weighted phase difference on unrestricted input variables. Dense phases use packed outer products and exact signed incidence counts. |
| B | The same exact selector elimination followed by exhaustive packed evaluation, using every input column in chunks of at most $2^{20}$. All chunks must give the same phase. |
| C | Compute the entire matrix $U_{\rm ref}^{\dagger}U_{\rm out}$ over $\mathbb Z[\omega,1/\sqrt2]$ and require a scalar identity. All unsplit examples of width at most nine use this check. The other small cases close algebraically with P, A or B. |

For elimination, the two factors of $1/\sqrt2$ cancel in the sum $\frac12\sum_{u=0}^1\omega^{u(4v+g)}$. Once $g$ is a multiple of four this fixes $v=g/4\bmod2$. The checker requires a unique causal pivot with all dependencies available, no coupled or surviving selector, and a constant final relative phase.

For `qcla_com_7` both sides are right multiplied by the same invertible H on `c5`. For the full matrix check, after omitting $h$ Hadamard denominators each integer coefficient is at most $2^h$ in magnitude. Radix $2^{h+4}$ keeps signed column differences unambiguous. The scalar check restores the common denominator exactly.

The [five split files](splits/) give only gate lengths. Each pair starts with independent arbitrary inputs, each proof consumes exactly its indicated gates, and the paired slices must exhaust both streams. Exponents then add modulo eight. Multipliers after a method code indicate the number of slices.

In [metrics.tsv](metrics.tsv), `omega` is the exponent $k$ in $U_{\rm out}=\omega^k U_{\rm ref}$. Nonzero entries are intentional global phases.

**[R4 passed 3/3](receipts/R4.txt)** with byte-identical stdout and stderr under `-I -B`, `-I -O -B` and `-I -B -W error`. The stdout SHA-256 is `d71ea6964b164eb4059e8a63d59ddc6e8ec395ec7afe1c5a76e61f5677748cff`. **20/20 mutations rejected** on `mod_mult_55`.

Ten change semantics, including T deletion, inversion or relocation, CNOT retargeting or reversal, H deletion, a relative phase, changed output, dirty control and a Y insertion. All ten independently fail the exact matrix test. The other ten cover hidden macros, measurement, reset, operand aliasing, unknown wires, wrong arity, input restriction, added wire and trailing data.

A global minus sign passes as required. The tests bypass the expected metric file.

## Reproduction

Tested on Linux x86-64 with CPython 3.14.8 and GCC 16.2.1. The verifier requires only Python and the pinned QC inputs. Fresh retrieval uses Git, plus curl for the two optional regeneration seeds. Regeneration uses Bash, a C11 compiler supporting unsigned 128-bit integers and a temporary shared library via `ctypes`. No GPU or Python package installation is required.

```sh
sha256sum -c SHA256SUMS
python3 -I -B fetch.py --seeds
(cd reference && sha256sum -c PINNED)
python3 -I -B -W error verify.py --expect metrics.tsv
R4_PARALLEL=1 bash run_r4.sh
python3 -I -B -W error engine/test_core.py
python3 -I -B -W error check_multipliers.py | cmp - receipts/multipliers.tsv
python3 -I -B -W error scorecard.py
bash rebuild.sh
sha256sum -c SHA256SUMS
```

[Build replay](receipts/regeneration.txt) matched all 45 final circuits and five split files byte for byte. The [kernel tests](receipts/core.txt) cover 156 Gram factorizations, 24 complete tensor signature checks, 75 small exhaustive matroid bounds and six network widths. [Comparison replay](receipts/comparison.txt) verifies the classification totals from the saved tables.

The compiler runs sequentially with a 1,536 MiB address-space limit. R4 defaults to sequential execution and permits three processes with a 768 MiB limit each. The separate [external audit instructions](prior/BASELINES.md) describe which optional checks require the network.

## Source links

[s1]: https://arxiv.org/pdf/2612.06602v1#page=5

[s2]: https://arxiv.org/pdf/2407.08695v2#page=22

[s3]: https://qarena.ai/b/tcount/s/186

[s4]: https://www.tokensforprogress.org/verifications/vrn_cyi2wtx592

[s5]: https://github.com/meamy/feynman/tree/cbf70f6ba1dd743c929f838cf1482f83407ee170/benchmarks/qc

[s6]: https://github.com/meamy/feynman/tree/cbf70f6ba1dd743c929f838cf1482f83407ee170/benchmarks/qasm

[s7]: https://github.com/meamy/feynman/tree/cbf70f6ba1dd743c929f838cf1482f83407ee170/benchmarks/qasm3

[s8]: https://github.com/Foundation-0/math0/pull/454

[s9]: https://www.db.math.uni-bremen.de/doc/konf/2019_ismvl_tdepth_optimization.pdf#page=3

[s10]: https://www.tokensforprogress.org/verifications/vrn_gv0kjali3h

[s11]: https://github.com/meamy/feynman/releases/tag/v0.1.0

[s12]: https://arxiv.org/pdf/2407.08695v2#page=23

[s13]: https://www.tokensforprogress.org/verifications/vrn_dsspioldvw

[s14]: https://www.tokensforprogress.org/verifications/vrn_dveyzb5mzz

[s15]: https://www.tokensforprogress.org/verifications/vrn_c1gzr23y88

[s16]: https://arxiv.org/pdf/2405.07197v3

[s17]: https://www.tokensforprogress.org/verifications/vrn_rch6e8ud70

[s18]: https://arxiv.org/pdf/2402.14396v2#page=9

[s19]: https://qarena.ai/b/tcount/leaderboard?i=mult-6

[s20]: https://arxiv.org/pdf/2603.29894v2#page=5

[s21]: https://qarena.ai/b/tcount/leaderboard?i=mult-7

[s22]: https://qarena.ai/b/tcount/leaderboard?i=mult-8

[s23]: https://qarena.ai/b/tcount/leaderboard?i=mult-9

[s24]: https://qarena.ai/b/tcount/leaderboard?i=mult-10

[s25]: https://qarena.ai/b/tcount/leaderboard?i=mult-16

[s26]: https://arxiv.org/pdf/1903.10477v3#page=4

[s27]: https://www.tokensforprogress.org/verifications/vrn_ud77etu83y

[s28]: https://www.tokensforprogress.org/verifications/vrn_0ak6jytmrp

[s29]: https://www.tokensforprogress.org/verifications/vrn_csewk886tp

[s30]: https://www.tokensforprogress.org/verifications/vrn_oszodd0z2f

[s31]: https://github.com/meamy/t-par/blob/2141d1b4669b4e40e38749e1e9d5901cfcfdf948/Benchmarks/Benchmarks-opt.zip

[s32]: https://arxiv.org/pdf/1303.2042v2#page=19

[s33]: https://arxiv.org/pdf/1601.07363v2

[s34]: https://arxiv.org/pdf/1712.01557v3

[s35]: https://arxiv.org/pdf/2610.01024v3#page=30

[s36]: https://github.com/meamy/feynman/blob/cbf70f6ba1dd743c929f838cf1482f83407ee170/benchmarks/qc/gf2%5E32_mult.qc

[s37]: https://qarena.ai/b/tcount/leaderboard?i=mult-32

[s38]: https://qarena.ai/b/tcount/s/40

[s39]: https://arxiv.org/pdf/1903.10477v3

[s40]: https://arxiv.org/pdf/2610.01024v3#page=29

[s41]: https://arxiv.org/pdf/2610.01024v2
