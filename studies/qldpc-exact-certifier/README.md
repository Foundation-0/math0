# Exact Finite-Length qLDPC & $\mathbb{Q}[i]$ Coupler-Crosstalk Certifier

Finite-length quantum LDPC claims often rest on heuristic distance upper bounds, and microwave coupler models for sparse parity-check layouts routinely rely on floating-point matrix inversions that can invert the sign of a passivity minor or miss an exact parasitic resonance. This study places both halves on a single exact foundation: zero-float ISO C11 and zero-shared-code pure Python verifiers that agree byte-for-byte, backed by 34 constructive Pure-`Init` Lean `4.36.0` theorems carrying zero `sorryAx` and zero `Classical.choice`.

## What Is Proved and Certified

1. **Exact CSS & Two-Block Group-Algebra (2BGA) Algebra.** For any finite group $G$ of order $L$ and subsets $A, B \subseteq G$, the left-regular action $L(a)_{x,y} = \mathbf{1}[x y^{-1} \in A]$ commutes with the right-regular action $R(b)_{x,y} = \mathbf{1}[y^{-1} x \in B]$ over $\mathbb{F}_2$ regardless of whether $G$ is abelian (`FinGroup.left_right_comm`, `FinGroup.twoBGA_css_orthogonal`). Every pair $(u, v)$ in the set-centralisers $U = \{u : u A u^{-1} = A\}$ and $V = \{v : v^{-1} B v = B\}$ acts as an exact code automorphism (`centralizer_preserves_leftMat`, `centralizer_preserves_rightMat`), cutting exact minimum-distance search trees by the orbit factor. When $G$ is abelian, inversion-plus-block-swap $\phi$ maps $H_X$ identically onto $H_Z$, forcing $d_X = d_Z$; when $G$ is non-abelian this symmetry breaks, as witnessed by an exact Frobenius code over $\mathbb{Z}_7 \rtimes_2 \mathbb{Z}_3$ with $[[42, 4, d_X = 3, d_Z = 4]]$.
2. **Exact Minimum-Distance Certification vs. Witnessed Upper Bounds.** Every distance is tagged `EXACT_CERTIFIED` only when untruncated orbit-reduced branch-and-bound certifies $d_{\mathrm{lb}} = d_{\mathrm{ub}}$ with verified logical witnesses on both $X$ and $Z$ sides; whenever a search stops below the witness weight, the code is tagged `UPPER_BOUND_WITNESS` with its exact certified lower bound and independently verified witnesses.
   - **9 Reference Benchmarks (all `EXACT_CERTIFIED`):** Steane `[[7, 1, 3]]`, `BB [[18, 4, 4]]`, Golay `[[23, 1, 7]]`, `GB [[24, 2, 6]]`, non-abelian asymmetric `Z_7 ⋊_2 Z_3 [[42, 4, d_X=3, d_Z=4]]`, and the Bravyi et al. bivariate-bicycle benchmarks `[[72, 12, 6]]`, `[[90, 8, 10]]`, `[[108, 8, 10]]`, and the Gross code `[[144, 12, 12]]`.
   - **Orbit-Symmetry Self-Check (`BB_72_12_6`):** Searching over 2 verified orbits versus all 72 individual coordinates returns identical $d = 6$ while cutting search nodes from `3325` to `223` (exact factor `3325/223`).
   - **20 Structured Discoveries ($n \in [72, 192]$, $w \in \{6, 8\}$, all girth $g = 6$):** 6 fast Tier-1 codes (`EXACT_CERTIFIED` in standard and deep modes) plus 14 Tier-2 frontier codes (`13/14` `EXACT_CERTIFIED` in `--deep` mode, `1/14` `UPPER_BOUND_WITNESS` with certified $d \in [15, 16]$), including 10 girth-6 codes whose certified $k d^2 / n$ strictly exceeds the Gross benchmark value of `12` (reaching `147/8 = 18.375` at `[[192, 18, 14]]` and `35/2 = 17.5` at `[[180, 14, 15]]`, plus weight-6 non-abelian `[[162, 8, 14]]` over $\mathbb{Z}_{27} \rtimes_{10} \mathbb{Z}_3$).
3. **Exact Integer MacWilliams & Rains Farkas Impossibility Certificates.** Three integer dual certificates rule out unattainable parameters without floating-point tolerances: universal quaternary MacWilliams plus Rains shadow inequalities for `[[5, 1, 4]]` ($R_0 = -8480$), and even-weight self-dual binary CSS MacWilliams inequalities for `[[7, 1, 4]]` ($R_0 = -140$, also proved directly in Lean as `steane_7_1_4_impossible`) and `[[23, 1, 8]]` ($R_0 = -139898880$). Each certificate states its exact linear-programming model explicitly; removing the Rains shadow vector on `[[5, 1, 4]]` causes certification to fail.
4. **Seeded Matched Random Null Control (`seed = 0x514c445043323032`, 200 trials/ensemble, $n = 144$).** Unstructured sparse `(6, 6)` pairs achieve `0/200` CSS orthogonality (compared with `200/200` for every 2BGA ensemble). Uniform cyclic $\mathbb{Z}_{72}$ ($w = 6$) yields `11/200` codes with $k > 0$ and `125/200` with $g \ge 6$, but `0/200` with $k \ge 12$ and $g \ge 6$ (`max_k_with_girth_ge_6 = 4`). Uniform non-abelian $\mathbb{Z}_{12} \rtimes_5 \mathbb{Z}_6$ ($w = 8$) yields `200/200` with $k > 0$ and `3/200` with $g \ge 6$, again `0/200` with $k \ge 12$ and $g \ge 6$ (`max_k_with_girth_ge_6 = 4`).
5. **Exact $\mathbb{Q}[i]$ Microwave Coupler Schur-Complement & Passivity Certifier.** For a reciprocal port network reduced by Schur complement $Y_{\mathrm{eff}} = Y_{PP} - Y_{PI} Y_{II}^{-1} Y_{IP}$ and Cayley scattering transform $S = (I - Y_{\mathrm{eff}})(I + Y_{\mathrm{eff}})^{-1}$, passivity satisfies the exact identity
   $$I - S^\dagger S = 2(I + Y_{\mathrm{eff}}^\dagger)^{-1}(Y_{\mathrm{eff}} + Y_{\mathrm{eff}}^\dagger)(I + Y_{\mathrm{eff}})^{-1},$$
   formalised in `CouplerSchurQi.lean` for both scalar and $2 \times 2$ Gaussian-integer matrices and checked entrywise across all 36 entries of a 6-port weight-6 check-star with 2 internal modes:
   - **Scenario A (6-Port Weight-6 Check-Star, 2 Internal Modes):** Direct port coupling is identically zero ($Y_{PP}[0,3] = 0$), yet Schur elimination induces exact mediated crosstalk $Y_{\mathrm{eff}}[0,3] = \frac{24291}{7939744} - \frac{414495}{7939744} i$ and $|S_{0,3}|^2 = \frac{274496}{147976093}$, while all six leading Sylvester minors of both $H = Y_{\mathrm{eff}} + Y_{\mathrm{eff}}^\dagger$ and $P = I - S^\dagger S$ are strictly real and positive.
   - **Scenario B (Exact-Dyadic IEEE-754 False Passivity):** Every matrix entry is an exact binary64 dyadic rational ($\varepsilon = 2^{-27}$, $M = 2^{26}$, zero input quantization error). Exact $\mathbb{Q}[i]$ arithmetic certifies $\det(H) = -\frac{805306363}{1073741820} < 0$ and negative quadratic form $v^\dagger H v = -1$ at $v = (1, -1)^\top$ (strictly non-passive), whereas IEEE-754 binary64 evaluates $\det(Y_{II}) = 2^{-26}$ (`0x3e50000000000000`), $H_{00} = 1$ (`0x3ff0000000000000`), $H_{01} = 1/2$ (`0x3fe0000000000000`), and $\det(H) = +3/4 > 0$ (`0x3fe8000000000000`), falsely certifying passivity.
   - **Scenario C (Exact Parasitic Resonance Pole):** With $Y_{II} = i \begin{pmatrix} 9/49 & 15/49 \\ 15/49 & 25/49 \end{pmatrix}$, exact $\mathbb{Q}[i]$ detects $\det(Y_{II}) = 0$ with null mode $(5, -3)^\top$, whereas IEEE-754 binary64 computes $\det(Y_{II}) = -2^{-56} \ne 0$ (`0xbc70000000000000`), spuriously inverting a singular resonant block.

## Certified Code Tables

All rational figures of merit $k d^2 / n$ are exact reduced fractions from `deep_frontier_certificate.json`. Standard mode (`certificate.json`) certifies all 9 benchmarks and 6 Tier-1 codes identically (`EXACT_CERTIFIED`), and certifies $d_{\mathrm{lb}} = 9$ with independently verified $X$ and $Z$ logical witnesses on all 14 Tier-2 codes.

### Reference Benchmarks (`9/9 EXACT_CERTIFIED`)

| Code | Group / Family | $[[n, k, d]]$ | $w$ | Girth | $k d^2 / n$ | Status |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| `Steane_7_1_3` | Hamming-7 CSS | `[[7, 1, 3]]` | 4 | 4 | `9/7` | `EXACT_CERTIFIED` |
| `BB_18_4_4` | $\mathbb{Z}_3 \times \mathbb{Z}_3$ | `[[18, 4, 4]]` | 6 | 4 | `32/9` | `EXACT_CERTIFIED` |
| `Golay_23_1_7` | Cyclic Golay-23 CSS | `[[23, 1, 7]]` | 8 | 4 | `49/23` | `EXACT_CERTIFIED` |
| `GB_24_2_6` | $\mathbb{Z}_{12}$ | `[[24, 2, 6]]` | 8 | 4 | `3` | `EXACT_CERTIFIED` |
| `NA_F21_42_4_asym` | $\mathbb{Z}_7 \rtimes_2 \mathbb{Z}_3$ | `[[42, 4, 3/4]]` ($d_X=3, d_Z=4$) | 7 | 4 | `6/7` | `EXACT_CERTIFIED` |
| `BB_72_12_6` | $\mathbb{Z}_6 \times \mathbb{Z}_6$ | `[[72, 12, 6]]` | 6 | 6 | `6` | `EXACT_CERTIFIED` |
| `BB_90_8_10` | $\mathbb{Z}_{15} \times \mathbb{Z}_3$ | `[[90, 8, 10]]` | 6 | 6 | `80/9` | `EXACT_CERTIFIED` |
| `BB_108_8_10` | $\mathbb{Z}_9 \times \mathbb{Z}_6$ | `[[108, 8, 10]]` | 6 | 6 | `200/27` | `EXACT_CERTIFIED` |
| `IBM_Gross_144_12_12` | $\mathbb{Z}_{12} \times \mathbb{Z}_6$ | `[[144, 12, 12]]` | 6 | 6 | `12` | `EXACT_CERTIFIED` |

### Tier-1 Fast Exact Discoveries (`6/6 EXACT_CERTIFIED`, all $g = 6$)

| Code | Group | $[[n, k, d]]$ | $w$ | Girth | $k d^2 / n$ | Status |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| `BB_90_14_9_w8` | $\mathbb{Z}_{15} \times \mathbb{Z}_3$ | `[[90, 14, 9]]` | 8 | 6 | `63/5` | `EXACT_CERTIFIED` |
| `NA_A4xZ3_72_12_6_w6` | $A_4 \times \mathbb{Z}_3$ | `[[72, 12, 6]]` | 6 | 6 | `6` | `EXACT_CERTIFIED` |
| `NA_Z18rt7Z3_108_8_10_w6` | $\mathbb{Z}_{18} \rtimes_7 \mathbb{Z}_3$ | `[[108, 8, 10]]` | 6 | 6 | `200/27` | `EXACT_CERTIFIED` |
| `GB_120_8_12_w6` | $\mathbb{Z}_{60}$ | `[[120, 8, 12]]` | 6 | 6 | `48/5` | `EXACT_CERTIFIED` |
| `Triv_144_12_12_w6` | $\mathbb{Z}_3 \times \mathbb{Z}_4 \times \mathbb{Z}_6$ | `[[144, 12, 12]]` | 6 | 6 | `12` | `EXACT_CERTIFIED` |
| `NA_Z15rt4Z6_180_12_12_w6` | $\mathbb{Z}_{15} \rtimes_4 \mathbb{Z}_6$ | `[[180, 12, 12]]` | 6 | 6 | `48/5` | `EXACT_CERTIFIED` |

### Tier-2 Frontier Discoveries (`13/14 EXACT_CERTIFIED` in `--deep`, `1/14 UPPER_BOUND_WITNESS`, all $g = 6$)

| Code | Group | $[[n, k, d]]$ (`--deep`) | $w$ | Girth | $k d^2 / n$ (`--deep`) | Status (`--deep`) |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| `BB_192_18_14_w8` | $\mathbb{Z}_{16} \times \mathbb{Z}_6$ | `[[192, 18, 14]]` | 8 | 6 | `147/8` | `EXACT_CERTIFIED` |
| `BB_180_14_15_w8` | $\mathbb{Z}_{15} \times \mathbb{Z}_6$ | `[[180, 14, 15]]` | 8 | 6 | `35/2` | `EXACT_CERTIFIED` |
| `GB_168_16_13_w8` | $\mathbb{Z}_{84}$ | `[[168, 16, 13]]` | 8 | 6 | `338/21` | `EXACT_CERTIFIED` |
| `Triv_144_16_12_w8` | $\mathbb{Z}_3 \times \mathbb{Z}_4 \times \mathbb{Z}_6$ | `[[144, 16, 12]]` | 8 | 6 | `16` | `EXACT_CERTIFIED` |
| `GB_120_12_12_w8` | $\mathbb{Z}_{60}$ | `[[120, 12, 12]]` | 8 | 6 | `72/5` | `EXACT_CERTIFIED` |
| `BB_144_10_14_w8` | $\mathbb{Z}_{12} \times \mathbb{Z}_6$ | `[[144, 10, 14]]` | 8 | 6 | `245/18` | `EXACT_CERTIFIED` |
| `Triv_108_10_12_w8` | $\mathbb{Z}_3 \times \mathbb{Z}_3 \times \mathbb{Z}_6$ | `[[108, 10, 12]]` | 8 | 6 | `40/3` | `EXACT_CERTIFIED` |
| `GB_120_8_14_w8` | $\mathbb{Z}_{60}$ | `[[120, 8, 14]]` | 8 | 6 | `196/15` | `EXACT_CERTIFIED` |
| `NA_Z15rt4Z6_180_12_14_w8` | $\mathbb{Z}_{15} \rtimes_4 \mathbb{Z}_6$ | `[[180, 12, 14]]` | 8 | 6 | `196/15` | `EXACT_CERTIFIED` |
| `NA_Z12rt5Z6_144_12_12_w8` | $\mathbb{Z}_{12} \rtimes_5 \mathbb{Z}_6$ | `[[144, 12, 12]]` | 8 | 6 | `12` | `EXACT_CERTIFIED` |
| `NA_D12xZ3_144_12_12_w8` | $D_{12} \times \mathbb{Z}_3$ | `[[144, 12, 12]]` | 8 | 6 | `12` | `EXACT_CERTIFIED` |
| `NA_Z12rt5Z4_96_8_11_w8` | $\mathbb{Z}_{12} \rtimes_5 \mathbb{Z}_4$ | `[[96, 8, 11]]` | 8 | 6 | `121/12` | `EXACT_CERTIFIED` |
| `NA_Z27rt10Z3_162_8_14_w6` | $\mathbb{Z}_{27} \rtimes_{10} \mathbb{Z}_3$ | `[[162, 8, 14]]` | 6 | 6 | `784/81` | `EXACT_CERTIFIED` |
| `NA_Z15rt4Z6_180_12_15_16_w8` | $\mathbb{Z}_{15} \rtimes_4 \mathbb{Z}_6$ | `[[180, 12, 15..16]]` | 8 | 6 | `15..256/15` | `UPPER_BOUND_WITNESS` |

## Directory Layout

- `GroupAlgebra2BGA.lean` — Pure-`Init` Lean `4.36.0` proofs of finite-group left/right commutativity, general abelian and non-abelian 2BGA CSS orthogonality, centraliser automorphism invariance, abelian inversion duality, explicit $\mathbb{Z}_\ell \times \mathbb{Z}_m$ group instance, and explicit non-abelian $D_3$ witness.
- `LogicalDistanceTheory.lean` — Pure-`Init` proofs of Hamming-weight bijection invariance, support-minimality of minimum-weight logical operators (justifying zero-syndrome pruning in branch-and-bound), exactness of orbit-representative search, CSS logical dimension identity, and the general MacWilliams Farkas lemma plus concrete `[[7, 1, 4]]` impossibility.
- `CouplerSchurQi.lean` — Pure-`Init` proofs of scalar and $2 \times 2$ Gaussian-integer Cayley passivity identities, Hermitian negative-determinant non-passivity, exact dyadic false-passivity divergence, and exact parasitic resonance pole singularity.
- `VerifyAxioms.lean` — Prints `#print axioms` for all 34 theorems; CI forbids `sorryAx`, `Classical.choice`, `Lean.ofReduceBool`, and `Lean.trustCompiler`.
- `qldpc_exact_cert.c` — Pure ISO C11 zero-float certifier (`0` floating-point types/ops, `0` `<math.h>`, `0` dynamic allocation, `0` compiler builtins, stack-only 768-bit exact `BigInt`/`Q`/`Q[i]` + pure-integer IEEE-754 binary64 model).
- `qldpc_exact_verify.py` — Independent zero-shared-code pure Python verifier (`int` bitmasks, pure-integer rationals, `0` `ast.Assert`, `0` float literals, `0` `/` and `**`), byte-identical to C11.
- `test_qldpc_exact.py` — 30/30 semantic mutant, native hardware IEEE-754 cross-verification, and cross-certificate integrity suite.
- `certificate.json`, `deep_frontier_certificate.json`, `SHA256SUMS` — Canonical certified JSON outputs and file checksums.

## Reproduction

```bash
cd studies/qldpc-exact-certifier

# 1. Verify file integrity
sha256sum -c SHA256SUMS

# 2. Pure-Init Lean 4.36.0 formal build, axiom audit, and kernel replay
lake build
lake env lean VerifyAxioms.lean
lake env leanchecker --fresh GroupAlgebra2BGA
lake env leanchecker --fresh LogicalDistanceTheory
lake env leanchecker --fresh CouplerSchurQi

# 3. 5-way byte-identical C11 / Python parity + --deep frontier replay
gcc -std=c11 -O3 -Wall -Wextra -Werror -pedantic -o /tmp/qldpc_o3 qldpc_exact_cert.c
gcc -std=c11 -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer \
    -Wall -Wextra -Werror -pedantic -o /tmp/qldpc_asan qldpc_exact_cert.c
/tmp/qldpc_o3 > /tmp/c_o3.json && cmp -s certificate.json /tmp/c_o3.json
/tmp/qldpc_asan > /tmp/c_asan.json && cmp -s certificate.json /tmp/c_asan.json
/tmp/qldpc_o3 --deep > /tmp/c_deep.json && cmp -s deep_frontier_certificate.json /tmp/c_deep.json
python3 -I -B qldpc_exact_verify.py --check certificate.json
python3 -I -O -B qldpc_exact_verify.py --check certificate.json
python3 -I -B -W error qldpc_exact_verify.py --check certificate.json

# 4. 30/30 semantic mutants & native hardware IEEE-754 cross-check
python3 -I -B test_qldpc_exact.py
python3 -I -O -B test_qldpc_exact.py
python3 -I -B -W error test_qldpc_exact.py
```
