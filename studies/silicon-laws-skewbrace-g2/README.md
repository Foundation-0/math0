# Silicon Conservation Laws, Non-Abelian Skew Braces, and Spin(6) / G_2 Quotient Walls

Standalone Lean 4.37.1 (`import Init` only) formalization (484 public theorems across three modules) and two exact Python verifiers covering mod-2 Cartan ramification, signed `int32` and RNS norm conservation, non-abelian skew-brace Yang-Baxter solutions, and `S^7 / G_2` and `S^7 / Spin(6)` orbit-collapse theorems.

## Contents

- `SiliconConservationLaws.lean`: 1,160 lines, 91 public theorems, `import Init` only, zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, zero `maxHeartbeats` overrides.

  - Cartan `D_4` vs `E_8` mod-2 ramification: proves `det_cD4` (`4`), `det_cE8` (`1`), `e8_left_inverse`, `e8_radical_trivial` (unimodular over `F_2`), `d4_radical_two_bits`, and `d4_mod2_kernel_card` (`4` classes).

  - Signed `int32` accumulation and mixed-radix CRT: proves `kMax_uint8_width4` (`8256`, repairing the `u32` `16512` overshoot), `kMax_balanced_127`, `channel_conservation_127`, `kMax_safe`, and `mixed_radix_crt` (`gcd(256, prod p_i) = 1`).

  - Multiplicative norms and RNS reduction mod `m > 0`: proves `gauss_norm_mul`, `quat_norm_mul`, `hurwitz_mul_closed`, `hurwitzNorm_multiplicative`, `zorn_norm_mul`, `gauss_rns`, `quat_rns`, and `zorn_rns`.

- `SkewBraceTorsion.lean`: 1,138 lines, 151 public theorems, `import Init` only, zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, zero `maxHeartbeats` overrides.

  - General skew-brace theory: proves `zero_eq_one`, `lambda_add_auto`, the Guarnieri-Vendramin set-theoretic Yang-Baxter equation (`yang_baxter`), left and right non-degeneracy (`ybe_nondegenerate`), and `involutive_iff_additiveAbelian`.

  - Finite witnesses: proves involutivity on `Z_6` and `Z_8`, and proves Yang-Baxter plus non-involutivity on trivial non-abelian braces `S_3`, `D_4`, `Q_8` and mixed braces `(S_3, Z_6)`, `(D_4, Z_8)`, `(Q_8, Z_8)` (`involutivity_dichotomy`).

- `Spin6G2QuotientWall.lean`: 2,022 lines, 242 public theorems, `import Init` only, zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, zero `maxHeartbeats` overrides.

  - Octonion Fano algebra and `G_2` automorphisms: proves `fano_pair`, `fano_multiplication_table`, `octonion_nonassociative`, `G_2` invariance of `Re(x)` and associative 3-form `phi`, and chiral 3-form separation invisible to pairwise dot products.

  - `Spin(6) ~= SU(4)` collapse: proves `spin6_diagonal_quadratic_is_norm`, `spin6_quadratic_constant_on_sphere`, `spin6_plane_cross_term_vanishes`, `spin6_no_linear_invariant`, `spin6_router_blind_on_axes`, and `spin6_pair_herm_not_norm`.

- `check_axioms.lean`: 488 lines, prints axioms for all 484 public theorems across all three modules.

- `verify_aq_all_r4.py` (1,172 lines) and `verify_s4m03_g2_r4.py` (397 lines): Python standard library (`int`, `fractions.Fraction`) verifiers with zero bare `assert` statements and zero hardcoded local paths.

- `SHA256SUMS.txt`: Checksums for all verified files in this directory.

## Verification

Compiled and checked with Lean 4.37.1 (`-DwarningAsError=true`) and `leanchecker --fresh` (zero errors, zero warnings):

```bash
lean -DwarningAsError=true --root=. -o SiliconConservationLaws.olean SiliconConservationLaws.lean
lean -DwarningAsError=true --root=. -o SkewBraceTorsion.olean SkewBraceTorsion.lean
lean -DwarningAsError=true --root=. -o Spin6G2QuotientWall.olean Spin6G2QuotientWall.lean
LEAN_PATH=. leanchecker --fresh SiliconConservationLaws
LEAN_PATH=. leanchecker --fresh SkewBraceTorsion
LEAN_PATH=. leanchecker --fresh Spin6G2QuotientWall
LEAN_PATH=. lean check_axioms.lean
```

All 484 public theorems passed `#print axioms`: 191 depend on no axioms, and 293 depend only on `propext`, `Classical.choice`, and `Quot.sound`.

Both Python engines ran across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` with byte-identical stdout and empty stderr: `verify_aq_all_r4.py` (`2472` bytes, sha256 `4b227a106653`) and `verify_s4m03_g2_r4.py` (`201` bytes, sha256 `531f83333e24`, `3202` checks `STATUS=PASS`).
