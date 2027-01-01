# Arnold Energy-Casimir Inertia and Quadratic Chart Obstructions

Pure-`Init` Lean 4.37.1 formalization (131 theorems across two standalone modules) and two exact Python verifiers covering Arnold Energy-Casimir Sylvester inertia, dissipation-induced instability, `PSL(2, R)` vs quadratic polar/infinity grading, and polar secant blowup.

The first module formalizes skew Lie-Poisson conservation, Casimir invariance, cleared-denominator `LDL^T` and Schur congruence in dimensions 2, 3, and 4, fiber metriplectic Lyapunov laws, and the 4D Krechetnikov-Marsden Routh-Hurwitz sign flip.

The second module proves why `x = 1 - u^2` lies outside `PSL(2, R)` via cross-ratio and Schwarzian obstructions, proves `D(v) >= 1/2` coercivity for the composed Mobius-quadratic chart `1 - t = v^2`, and proves the polar Puiseux secant blowup for `sqrt(1 - x^2)`.

## Contents

- `ArnoldCasimirDss.lean`: 1,115 lines, 99 theorems, `import Init` only, zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, zero `maxHeartbeats` overrides.

  - Skew brackets and Casimir leaves: `skew_dot_self_zero`, `liePoisson_energy_conservation`, `casimir_invariance`, `lyapunov_derivative_eq_neg_sym`, `dissipation_preserves_casimir_fiber`, and `dissipation_can_break_casimir_leaf`.

  - `LDL^T` positivity and Schur additivity: `ldl2_schur_identity`, `ldl2_pos_def_iff`, `schur2_congruence_rat`, `ldl3_schur_identity`, `ldl3_pos_def_of_pos_minors`, `schur4_block_pos_def`, and `ambient_indefinite_fiber_pos_def`.

  - Fiber dissipation and Routh-Hurwitz walls: `fiber_metriplectic_identity`, `fiber_metriplectic_nonpos`, `ham2_indefinite_already_hyperbolic`, `routh2_nonsym_sign_flip`, `km_quartic_routh_sign_flip`, `km_control_routh_all_pos`, and `glide_even_interior_crossing`.

- `TupuChartSchwarzian.lean`: 332 lines, 32 theorems, zero imports (prelude only), zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, zero `maxHeartbeats` overrides.

  - Group invariance and Cayley `SO(3)`: `mobius_diff_identity`, `psl2_cross_ratio_cleared`, `buckmaster_mobius_cross_ratio`, `equant_dilation_cross_ratio`, `cayley_col0_norm` through `cayley_det_eq_norm_cube`, `hurwitz_shell_5_norms`, and `euler_four_square_mul`.

  - Obstructions and Schwarzian identities: `tupu_breaks_cross_ratio_witness`, `no_mobius_equals_tupu`, `tupu_even_ramified`, `schwarzian_mobius_zero`, `schwarzian_tan_const_two`, `schwarzian_tupu_double_pole`, and `schwarzian_sinh_bounded`.

  - Composed `1 - t = v^2` coercivity and polar secant blowup: `mt_denom_sos_identity`, `mt_denom_ge_half`, `mt_denom_pos`, `bernstein_rho_mobius_bounds`, `polar_x_secant_blowup`, `polar_x_secant_step_in_unit`, `polar_u_secant_bounded`, and `legendre_m2_sharper_than_markov`.

- `check_axioms_arnold.lean` (101 lines) and `check_axioms_tupu.lean` (34 lines): standalone axiom checks for all 131 theorems.

- `arnold_casimir_schur_engine.py` (1,303 lines, exact `int` and `fractions.Fraction`, zero floats, zero bare `assert` statements): verifies 218 exact Energy-Casimir, MHD, Boussinesq, heavy-top, and interior glide checks.

- `chart_comparison_r4.py` (300 lines, Python standard library only, zero bare `assert` statements): verifies cross-ratio and Schwarzian identities in `Fraction` and benchmarks Chebyshev errors across five radial charts (`M`, `T`, `Q`, `MT`, `TT`).

- `SHA256SUMS.txt`: Checksums for the verified files in this directory.

## Scope note on polar enclosures

For `Q(x) = sqrt(1 - x^2)` on `[1 - 1e-4, 1]`, the range of `Q` remains `[0, sqrt(2e-4 - 1e-8)]` (half-width `7.070891e-3`); the quadratic pullback `x = 1 - u^2` eliminates the derivative blowup (`polar_x_secant_blowup` vs `polar_u_secant_bounded`) and shrinks the polynomial enclosure remainder, not the range itself.

## Verification

Both Lean modules compiled and verified under Lean 4.37.1 (`-DwarningAsError=true`) and `leanchecker --fresh` (zero errors, zero warnings):

```bash
lean -DwarningAsError=true --root=. -o ArnoldCasimirDss.olean ArnoldCasimirDss.lean
LEAN_PATH=. leanchecker --fresh ArnoldCasimirDss
LEAN_PATH=. lean check_axioms_arnold.lean

lean -DwarningAsError=true --root=. -o TupuChartSchwarzian.olean TupuChartSchwarzian.lean
LEAN_PATH=. leanchecker --fresh TupuChartSchwarzian
LEAN_PATH=. lean check_axioms_tupu.lean
```

Axiom totals: `ArnoldCasimirDss.lean` has 1 zero-axiom and 98 standard-only theorems; `TupuChartSchwarzian.lean` has 4 zero-axiom and 28 standard-only theorems (`propext`, `Classical.choice`, `Quot.sound` only).

Python engines run across all three isolated modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, byte-identical stdout, empty stderr):

- `arnold_casimir_schur_engine.py`: stdout SHA-256 `4f360aeb334b` (218 PASS, 0 FAIL).
- `chart_comparison_r4.py`: stdout SHA-256 `71c8f1124e4d` (body SHA-256 `8fb6601c2a0dd425`, `CHART_COMPARISON_R4_PASS`).
