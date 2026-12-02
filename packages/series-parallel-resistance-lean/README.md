# SeriesParallelResistance: Pure-`Init` Lean 4.36.0 Series-Parallel Effective Resistance

Pure-`Init` Lean `4.36.0` formalization (zero Mathlib, zero external Lean packages, `"packages": []` in `lake-manifest.json`, zero `Float`, zero `Classical.choice`) of exact positive-rational effective resistance on finite AND-OR series-parallel trees, paired with an exact `fractions.Fraction` oracle and live negative-control test suite.

## Overview

- **Representation:** `PosRat` stores strictly positive rational resistances as exact `Nat` numerator/denominator pairs (`0 < num`, `0 < den`) with cross-multiplied order (`le`, `lt`, `eq`) and zero division or rounding. `RTree` represents finite AND-OR trees (`series` for AND, `parallel` for OR) evaluated by `effRes`.
- **31 Kernel-Checked Theorems (`SeriesParallelResistance.lean`):**
  - `PosRat` exact order (`6`): `le_refl`, `lt_imp_le`, `eq_imp_le`, `eq_symm`, `le_trans`, `eq_of_num_den_eq`
  - Algebra (`4`): `series_comm`, `parallel_comm`, `series_assoc`, `parallel_assoc`
  - Strict parallel gain & series dominance (`6`): `parallel_lt_left`, `parallel_lt_right`, `parallel_le_left`, `parallel_le_right`, `series_gt_left`, `series_gt_right`
  - Thomson-Rayleigh monotonicity (`7`): `series_mono`, `parallel_mono`, `series_strict_mono_left`, `series_strict_mono_right`, `parallel_strict_mono_left`, `parallel_strict_mono_right`, `effRes_mono`
  - Back-pressure / discrete Lyapunov strict propagation (`5`): `effRes_strict_raise`, `backpressure_strict_and`, `backpressure_strict_and_right`, `backpressure_lyapunov_or`, `backpressure_lyapunov_or_right`
  - Channel addition & *Physarum* erosion strict descent (`3`): `add_or_branch_strict_drop`, `physarum_erosion_strict_drop`, `leaf_erosion_drop`
- **Live Axiom Audit (`VerifyAxioms.lean`):** `6` theorems depend on zero axioms; `25` depend on `[propext]` only (`0` `Classical.choice`, `0` `Quot.sound`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`).

## Honest Scope Boundaries & Prior-Art Credit

- Series/parallel resistance laws, Thomson's (Kelvin 1848) minimum-dissipation principle, Rayleigh monotonicity (1877; Doyle & Snell 1984), and *Physarum* conductance dynamics (Tero et al. 2007; Bonifaci et al. 2012; Straszak & Vishnoi 2016) are credited classical prior art.
- Scope is restricted strictly to finite series-parallel *trees* (no shared-node DAGs or general graphs); monotonicity is leaf-wise on fixed tree topology; discrete Lyapunov descent tracks strict `effRes` reduction under leaf updates and OR-branch additions rather than continuous-time ODE relaxation.

## Reproduction

```bash
# 1. Build pure-Init Lean 4.36.0 library (0 errors, 0 warnings)
lake build

# 2. Run live #print axioms audit across all 31 theorems
lake env lean VerifyAxioms.lean

# 3. Run live oracle (50 seeded Fraction trees) & R5 negative-control suite in 3 isolated modes
python3 -I -B test_series_parallel_resistance.py
python3 -I -O -B test_series_parallel_resistance.py
python3 -I -B -W error test_series_parallel_resistance.py
```

## License

Licensed under the [MIT License](LICENSE).
