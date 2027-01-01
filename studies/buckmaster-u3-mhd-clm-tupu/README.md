# Self-Similar PDE Blowup Generalization and Polar Quadratic Grading

Zero-import Lean 4.37.1 formalization and deterministic Python verifier for self-similar PDE blowup obstructions across 3D Navier-Stokes, 3D MHD (viscous, ideal, and Hall), 2D inviscid Boussinesq, 3D axisymmetric Euler with swirl, 1D De Gregorio and CLM, and polar quadratic grading `x = 1 - u^2`.

This study proves which algebraic pillars of a 3D Navier-Stokes self-similar blowup certificate transfer directly to related fluid equations, isolates exact first obstructions where they fail, and certifies polar quadratic desingularization on `Q(x) = sqrt(1 - x^2)`.

## Contents

- `U3PdeGeneralization.lean`: 426 lines, 51 public theorems (54 total with 3 private helpers), zero imports (prelude only), zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`.

  - Section 1 (Weighted origin drift and high-order compression): proves `drift4` for 3D NS (`-1/4` velocity, `+1/4` vorticity), 2D Boussinesq (`drift4_bouss2d_smooth_pos_iff`, `drift4_bouss2d_hardy_restore`), 3D Euler (`drift4_euler3d_smooth_pos_iff`, `drift4_euler3d_hardy_pos`), and `gamma4` unboundedness (`gamma4_unbounded_above`, `gamma4_unbounded_below`).

  - Section 2 (1D De Gregorio no-go and CLM exact CSS): proves the algebraic De Gregorio `C^1` shrinking no-go (`degregorio_c1_nogo`, `degregorio_c1_never_shrinking`), cusp necessity (`degregorio_cusp_necessary`), CCF admissibility (`ccf_shrinking_admissible`), cleared-denominator CLM CSS ODE (`clm_exact_css_ode_cleared`), and CLM `H^2` coercivity (`clm_origin_coercive_ge2`).

  - Section 3 (3D MHD walls): proves zero Lorentz gap (`lorentz_gap_zero_iff`), Schur congruence (`mhd_schur_identity`, `mhd_viscous_pos_def`), high-`k` recovery (`mhd_viscous_highk_recovery`), ideal indefiniteness (`mhd_ideal_indefinite_all_k`), Hall `O(k^2)` walls (`mhd_hall_subcritical_coercive`, `mhd_hall_supercritical_wall`), and parity closure (`mhd_viscous_both_sectors`, `mhd_hall_parity_lock`).

  - Section 4 (Polar quadratic grading `x = 1 - u^2`): proves `tupu_polar_factor`, `tupu_inner_radicand_ge_one`, degree-3/5/7 squared-error identities (`tupu_deg3_sq_gap`, `tupu_deg5_sq_gap`, `tupu_deg7_sq_gap`), monomial angular Laplacian (`tupu_angular_laplacian_monomial`), Legendre eigenvalues (`tupu_legendre_p2_eigenvalue`, `tupu_legendre_p3_eigenvalue`), and `tupu_polar_h1e4_gain_over_billion`.

- `check_axioms.lean`: 53 lines, standalone axiom audit printing axioms for all 51 public theorems without modifying the main Lean file.

- `u3_pde_generalization_engine.py`: 455 lines, Python standard library (`int` and `fractions.Fraction`) verifier with zero bare `assert` statements checking all four algebraic pillars and exact rational polar enclosures (`1.600e9x` at degree 3 and `2.048e18x` at degree 7 on `h = 1e-4`).

- `BUCKMASTER_U3_EXPLORATION_REPORT.md`: Feasibility matrix, first obstructions, and polar grading measurements.

- `SOP27_WHY_PEEL_BUCKMASTER_U3.md`: Four-tier falsification audit covering the De Gregorio no-go, viscous vs Hall MHD, and polar quadratic grading.

- `SHA256SUMS.txt`: Checksums for the verified files in this directory.

## Verification

Compiled and checked with Lean 4.37.1 (`-DwarningAsError=true`) and `leanchecker --fresh` (zero errors, zero warnings):

```bash
lean -DwarningAsError=true --root=. -o U3PdeGeneralization.olean U3PdeGeneralization.lean
LEAN_PATH=. leanchecker --fresh U3PdeGeneralization
LEAN_PATH=. lean check_axioms.lean
```

All 51 public theorems passed `#print axioms`: 15 depend on no axioms, and 36 depend only on `propext`, `Classical.choice`, and `Quot.sound`.

Python engine run across all three isolated modes (byte-identical stdout, empty stderr):

```bash
python3 -I -B u3_pde_generalization_engine.py
python3 -I -O -B u3_pde_generalization_engine.py
python3 -I -B -W error u3_pde_generalization_engine.py
```

Output SHA-256 across all three modes: `585d75006f6e` (receipt body SHA-256 `65348e044662aeec`, status `U3_PDE_GENERALIZATION_PASS`).
