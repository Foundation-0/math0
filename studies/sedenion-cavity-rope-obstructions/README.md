# Sedenion 16D Ceiling, Cavity Ellipse, Commutator Phase, and RoPE Cancellation

Standalone Lean 4.37.1 (`import Init` only) proofs and an independent exact Python verifier for four algebraic limits across higher-dimensional algebras, optical cavities, Hermitian matrices, and rotary attention.

Each section pairs universal ring or integer theorems with concrete counterexamples showing where a structural law stops holding. All proofs run without Mathlib, external packages, floating-point arithmetic, or custom axioms.

## Contents

- `SedenionCavityRopeObstructionsCore.lean`: 2,439 lines, 206 public theorems, `import Init` only, zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, zero `bv_decide`, and zero `maxHeartbeats` overrides.

  - Section 0 (Commutative ring core, 41 theorems): defines a standalone commutative ring class `CR`, an `Int` instance, and additive and multiplicative cancellation laws.

  - Pillar 1 (16D sedenion ceiling and 32D pathions, 137 theorems): builds the Cayley-Dickson tower `CD R n`, quaternion associativity (`cd2_assoc`), octonion alternativity (`cd3_left_alt`, `cd3_right_alt`), orthogonal imaginary Moufang (`cd3_orth_imag_moufang`), and octonion reflection (`octRefl_eq_sub_proj`, `octRefl_involutive`).

  - Pillar 1 witnesses: proves universal 16D identities `L_U^2 = -||u||^2 I`, `L_V^2 = -||v||^2 I`, and `M^4 = (||u||^2 ||v||^2)^2 I` over any `CR R`, a 16D non-orthogonal failure (`s16_nonorth_M4_fails`, defect squared `64`), and 32D pathion counterexamples (`p32_LU_sq_fails`, `p32_LV_sq_fails`, `p32_M4_fails`) failing on 16 of 32 basis vectors (`sedenion_16D_sharp_ceiling`).

  - Pillar 2 (Two-photon cavity 4:1 ellipse, 6 theorems): proves the cleared-denominator identity for `4*k1^2 + k2^2 <= 16*g^2` over any `CR R` (`chi2_resolvability_ellipse_cr`), integer asymptote walls `k1 < 2*g` and `k2 < 4*g` (`chi2_asymptote_walls`), `k2 = 0` failure vs `k1` reduction (`chi2_q2_inf_fails_and_q1_only_crosses`), and cleared-integer benchmark brackets (`chi2_benchmarks_exact_cert`).

  - Pillar 3 (Commutator-imaginary phase and fields, 12 theorems): proves real `det(D + i A)` with zero cubic term (`herm3_comm_imag_det`), purely imaginary `Q_01 * Q_12 * Q_20` (`herm3_comm_imag_maximal_phase`), rank-2 null vectors (`stretch_rank2_general_null`, `duda_K_cleared_null_vector`), and `p^2 != 234 q^2` with gap `855` (`r60_vs_sqrt96_field_disjoint`).

  - Pillar 4 (RoPE and 4-bit copy, 10 theorems): proves zero-sum 2x2 cancellation (`rope_general_cancel_of_orbit_sum_zero`), `P = 4` mean and variance (`rope_P4_mean_cancel`, `rope_P4_isotropic_variance`), `P = 3` cancellation (`rope_P3_eisenstein_cancel`), evicted key floor (`eckart_young_rank1_adversarial_floor`), and 4-bit copy overlap `16/16` vs `4/16` (`mtpc_period2_copy_separation`).

- `check_axioms.lean`: 208 lines, standalone audit printing axioms for all 206 public theorems.

- `verify_sedenion_cavity_rope.py`: 464 lines, Python standard library (`int`, `fractions.Fraction`, `math.isqrt`, `hashlib`) verifier with zero floats and zero bare `assert` statements. It replays all four pillars and checks five generic 16D pairs (ranks `8`, `8`; kernels `4`, `4`), exact rational cavity fractions, and three rational Hermitian cases.

- `SHA256SUMS.txt`: Checksums for the verified files in this directory.

## Verification

Compiled and checked with Lean 4.37.1 (`-DwarningAsError=true`) and `leanchecker --fresh` (zero errors, zero warnings):

```bash
lean -DwarningAsError=true --root=. -o SedenionCavityRopeObstructionsCore.olean SedenionCavityRopeObstructionsCore.lean
LEAN_PATH=".:$(lean --print-libdir)" leanchecker --fresh SedenionCavityRopeObstructionsCore
LEAN_PATH=".:$(lean --print-libdir)" lean check_axioms.lean
```

All 206 public theorems passed `#print axioms`: 163 depend on no axioms, and 43 depend only on `propext`, `Classical.choice`, and `Quot.sound`.

Python verifier run across all three isolated modes (byte-identical stdout, empty stderr):

```bash
python3 -I -B verify_sedenion_cavity_rope.py
python3 -I -O -B verify_sedenion_cavity_rope.py
python3 -I -B -W error verify_sedenion_cavity_rope.py
```

Stdout SHA-256 across all three modes: `64cefbab4534` (canonical payload SHA-256 `d76ed7fe390b`, status `SEDENION_CAVITY_ROPE_PASS`).
