# Quasimetric Holonomy & Universal Jerk Conservation (Pure-`Init` Lean `4.36.0`)

Pure-`Init` Lean `4.36.0` formalization (zero Mathlib, zero `sorry`, zero `axiom`, zero `native_decide`, zero `Classical.choice`, literal `[]` axioms across every theorem and definition) with an exact Python `Fraction` companion verifier.

## Lean Modules

1. **`QuasimetricHolonomy.lean` (`25` theorems: `19` core + `6` finite-sum lemmas):**
   - Antisymmetric/symmetric decomposition (`skewPart_antisym`, `skewPart_diag`, `symPart_comm`, `decompose_twice`).
   - Exact simplicial cohomology and signed 3-cycle holonomy (`holonomy3_eq_delta1_skew`, `delta1_delta0_eq_zero`).
   - Tversky additive-prominence obstruction and canonical symplectic 2-form non-vacuity witness (`tversky_holonomy_zero`, `nonzero_holonomy_obstructs_tversky`, `sympForm_holonomy_eq_twice_area`, `sympForm_not_tversky`).
   - Exact finite discrete Helmholtz-Hodge decomposition and orthogonality on `K_n` (`skew_double_sum_zero`, `scaledCurl_div_free`, `scaledCurl_antisym`, `scaledCurl_delta1`, `hodge_grad_curl_orthogonal`).
   - Cooperative bilinear synergy obstruction (`coopBilinear_mixed_diff`, `coopBilinear_obstructs_additive`) and non-Riemannian strict sub-additivity obstruction (`strict_subadditive_obstructs_riemannian_1d`).
2. **`UniversalJerkConservation.lean` (`8` theorems):**
   - Expressive quadratic acceleration preservation and forward/converse third-order jerk characterization (`quad_d2_eq_two_a`, `quad_d3_zero`, `d3_zero_implies_quad`).
   - Constructive `C^1` kink non-vacuity witness (`c1Kink_jerk_pos`) and stride-2 sawtooth spectral amplification (`4x / 16x / 64x`, `sawtooth_amplification`).
   - Flash-Hogan quintic annihilation by the 6th-order discrete Euler-Lagrange operator (`quintic_euler_lagrange_zero`), exact impulse summation-by-parts identity (`discrete_euler_lagrange_impulse`), and Parseval white-noise obstruction (`parseval_whitenoise_obstruction`).
3. **`VerifyAxioms.lean`:**
   - Audits every public theorem and definition across both modules with `#print axioms`, confirming literal `[]` axioms (`does not depend on any axioms`).

## Verification

```bash
# 1. Pure-Init Lean 4.36.0 build, axiom audit, and fresh kernel replay
lake build
lake env lean VerifyAxioms.lean
lake env leanchecker --fresh QuasimetricHolonomyUniversalJerk
lake env leanchecker --fresh QuasimetricHolonomy
lake env leanchecker --fresh UniversalJerkConservation

# 2. Exact Fraction Python companion (bit-identical across 3 isolated modes)
CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_holonomy_jerk.py
CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify_holonomy_jerk.py
CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify_holonomy_jerk.py

# 3. Combined live Lean + exact Fraction verification
CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_holonomy_jerk.py --live-lean
```
