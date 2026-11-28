# Exact Verification Report: Ultrametric Geometry, 2-Adic Obstructions & Tensor-Rank Bounds

- **Certificate Schema:** `math0.ultrametric_tensor_rank_witnesses.v1`
- **Oracle Class:** `exact` (pure arbitrary-precision Python `int` / `fractions.Fraction`; zero floating-point literals or calls, zero bare `assert`s, `O_NOFOLLOW | O_DIRECTORY | O_NONBLOCK` safe I/O)
- **Lean Formalization:** `UltrametricExactCompanion.lean` (`leanprover/lean4:v4.36.0`, `516` LOC, `12/12` public theorems audited via `#print axioms`: `1` `[]`, `4` `[propext]`, `7` `[propext, Quot.sound]`, `0` `Classical.choice`, `0` `sorry`, `0` external packages)

---

## 1. Exact Pure-Z/Q Oracle Modules & Small-Index Mirage Suite

| Component | Exact Verified Quantities | Negative / Scope Controls |
|---|---|---|
| `ultrametrica_oracles` | Exhaustive Monna involution & ball-slab contiguity (`(2,7)`=`128` leaves, `(2,6)`, `(3,4)`, `(5,3)`, `(7,2)`); Bruhat–Tits ultrametricity & `2(n-v_p)` duality; picket-fence ratios; Vladimirov/Kozyrev wavelets + `[D_K, J]=0`; tree Schur & $\mathbb{Q}(i)$ Sherman–Morrison; Tutte–Coxeter girth `8` (`45` edges, SPFA sum `-30`) | Euclidean `(0,1,2)` fails strong triangle & isosceles; non-zero-sum profile fails Vladimirov eigenfunction; girth-3 $K_4$ diverges (`7061/1980 != -4`); $K_{1,3}$ diverges (`0`, `-6`) |
| `dyck_and_combinatorial_oracles` | Brute-force (`n=0..9`) == height DP == Stieltjes first-return (`n=0..40`); $L_3 - C_3 = 57344$; Gao–Gu $k=2$ refuted over all $(\alpha, c) \in \mathbb{Z}^2$ (`0` solutions mod $2^{12}$); `8,008` exact `Had.16.3` minimax LPs (`-3/7` vs `-1/3`); `36` half-integral CLP configs (`mod 3 != 0`); $n=17$ alternating-run `798,783` | `spfa_min_cost_flow_exact` & `exact_boosting_game_value` reject signed measures, ragged matrices, and out-of-range columns |
| `small_index_mirage_detector` | Detects $k=2$ `2`-adic mirage `[2..18] -> 19` (`conflict_with_n=3`), flags `[2..18]` short-window warning, confirms $k \equiv 2 \pmod 4$ (`{2,6,10,14,18,22}`), Karatsuba `[58..64]` & `[165..256] -> 280`, and `AG(4,q)` rank-7 sweep (`q=2..29`) anchored by `PG(3,2)` $7$-spread (`m=0..7`) | `k=1` Postnikov (`c=2`) and $9^S < 10^S$ pass without false mirage; bool/range/oversized inputs fail closed (`ExactMathError`) |
| `tensor_rank_and_curvature_walls` | Exact `ceil_root_4(n^9)` floors (`n in {2..256}`, `81^9 = 19683^4 < 19684^4`, `262144 > 131072`); $\omega(1,1,t)$ exact rational table; 2D Cauchy directional-width identity (`6` unit rational $S^1$ dirs); `CAT(0)` tripod (`det_G=-4`, `vGv=-3`, `slack=2`, ratio `9/4` using cited `8/3`); $S^3$ unit-quaternion `CAT(+1)` CN walls (`1/4` & `4`); full `2^16` `A_16` enumeration (`2,048` codewords, `d_min=4`, `GF(2)` rank `5`) | `s3DistSqPiHalfExact` total guarded `Option Int` (returns `none` on zero or non-right/antipodal rays); `omega_rect_q` & helpers reject `bool` / negative arguments |
| `classical_laurent_and_duality` | Exact Laurent $v_0(f+g)=-2$, $v_0(fg)=-3$, al-Samaw'al finite inverse; Thābit $n=2,4$ prime vs $n=3$ `287=7*41`; Ibn al-Nafīs Schur `97/5`; `1`-Lipschitz Kantorovich zero duality gap (`34`, flow `{0:2, 1:5, 2:-7}`); $\mathbb{Z}[\sqrt{2}]$ minimal polynomial | Archimedean evaluation at $x=2$ breaks the non-Archimedean ultrametric inequality |

---

## 2. Pure-`Init` Lean 4.36.0 Companion (`UltrametricExactCompanion.lean`)

`UltrametricExactCompanion.lean` has zero `import`s (`lake-manifest.json` `packages = []`) and zero `Classical.choice`. Note that `oam_rectangular_core_nonneg` proves the cleared-denominator algebraic nonnegativity core and `cat0_tripod_vs_cat1_s3_wall` verifies the `6r/(8r)=3/4` ratio using the cited shared-label rate `8/3` alongside exact $S^3$ `Q4` midpoint walls (asymptotic tensor-rank proofs belong to full Mathlib developments rather than this pure-`Init` witness file):

- **Zero-Axiom (`[]`, `1` theorem):** `oam_rank_floor_81_and_256_witnesses`.
- **`[propext]` Only (`4` theorems):** `revBin_succ`, `revBin_lt`, `oam_rank_floor_dominates_quadratic`, `nafis_positive_schur`.
- **`[propext, Quot.sound]` (`7` theorems):** `monna_involution_universal`, `monna_ball_contiguity_universal`, `tree_schur_elim_and_pivot_pos`, `gaogu_k2_2adic_impossibility`, `oam_rectangular_core_nonneg`, `cat0_tripod_vs_cat1_s3_wall`, `samawal_geom_series_exact`.

---

## 3. Artifact Manifest & Verification Receipts

- **Sealed Certificate Payload SHA-256:** `d07fb12ef5d1d3ecf35137670be84554a3a22e847ce929fcf665d3ef2e9c3737`

| File | Bytes | SHA-256 |
|---|---:|---|
| `UltrametricExactCompanion.lean` | `23,781` | `89ce75c7f2020292c49fdecac136c0af3d0b43ef7f666509b97cd443fc3d2c36` |
| `lakefile.toml` | `131` | `3975670cbf03f3e988c657e84e0e693ddd4596d3a5e307ad4047f43238f5c6b5` |
| `lean-toolchain` | `25` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `lake-manifest.json` | `139` | `68e7d4bb20e8ef03a680e0c3afc4dc045bbae72b23d40f438770ac7c5f87c720` |
| `safe_io.py` | `12,363` | `9eec2097da6f093104b85b26d7ab85d96a143e37fa4e3ade5f259fb285aa0e08` |
| `small_index_mirage_detector.py` | `26,492` | `5fd7f8a7e49631698216a18a43fcd4fc0206c846d72d68572f39b258d5f85415` |
| `ultrametric_tensor_oracles.py` | `58,874` | `d4e0b276b1e868591174e8014485bd85b7d8d59d5eb41cd81aaebb5f7c14ce37` |
| `ultrametric_tensor_verify.py` | `16,701` | `607c4e25f0d60a6bc586c17a8e681a1d376b56029c83abf06a91e97a84c6cd09` |
| `test_ultrametric_tensor.py` | `16,794` | `3f099ba1916a3b2aa446bcddc27df8495634022a57e8cd20851084a2fce66f21` |
| `ultrametric_tensor_certificate.json` | `20,310` | `b209d8eced2d9da8929b07c97c50f176bbd8b5d711a3c76a65a4d77222aee409` |

## 4. Prior Work Attribution

Ultrametric/Bruhat–Tits formulations follow `0thernes/ultrametrica` (alongside classical Monna, Vladimirov, and Kozyrev–Haar wavelet theory); weighted Dyck numbers and $2$-adic conjectures follow `KenWuqianghao/kenwu-lab` (`Gao–Gu` Conjecture 4.12, `colt-hadamard-boosting-gap`, `half-integral-configuration-lp`, and alternating-run permutations); tensor-rank lower bounds, rectangular exponent bounds, and `CAT(0)` tripod comparisons follow `openai/math`; $Z$-polynomial affine spread anchors follow Bérczi–Coron–Eur–Li and Pavese–Santonastaso; and historical Laurent, amicable-number, and Schur-positivity examples follow al-Karajī, al-Samaw'al, Thābit ibn Qurra, and Ibn al-Nafīs.
