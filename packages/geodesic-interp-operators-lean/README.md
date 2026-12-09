# GeodesicInterp

Geometric interpretability operations on curved representation manifolds obey exact algebraic laws before floating-point arithmetic enters: parallel transport preserves tangency and norm identically on spheres whereas flat transport leaks radially; orthogonal maps commute with spherical transport whereas general linear gauge maps produce non-zero lax conjugacy defects; coplanar loops have zero holonomy and zero Gram determinant whereas non-coplanar loops rotate tangent vectors; constant-speed geodesics have zero covariant acceleration while flat second differences register a purely centripetal artifact; and Wishart ridge regularization rescues singular pullback metrics while monotonically eroding spectral contrast as the ridge grows. Alongside those geometric operators, parameterized domain families separate weak existential inhabitation (`∃ p x, O p x`) from fiberwise non-vacuity (`∀ p, ∃ x, O p x`).

This standalone Pure-`Init` Lean `4.36.0` package formalizes those universal denominator-cleared integer identities, strict inequality walls, categorical domain seams, and exact rational witnesses with zero Mathlib imports, zero `sorry`, zero `native_decide`, and literally `[]` axioms across all **208** public theorems (zero `propext`, zero `Classical.choice`, zero `Quot.sound`).

## Module Layout

- `GeodesicInterp/ZeroAxiomArith.lean` (121 theorems): constructive `Nat`/`Int` ring and `Int.NonNeg` order arithmetic, a reflective multivariate integer polynomial normalizer (`poly_eq`), and unquotiented exact rationals `RatZ`.
- `GeodesicInterp/ParallelTransport.lean` (36 theorems): denominator-cleared spherical Levi-Civita parallel transport `pt3Cleared`, universal tangency (`pt3Cleared_tangent`), inner-product and norm preservation (`pt3Cleared_dot_preserve`, `pt3Cleared_normSq`), involutive reversibility (`pt3Cleared_reverse`), flat-chord radial energy splitting (`flat_chord_energy_split`), universal orthogonal invariance (`pt3Cleared_isometry_commute`, `pt3Cleared_scaled_orth_commute`), strict vs lax dynamical morphisms (`DynObj`, `DynMor`, `LaxDynMor`), exact rational witness `(-4/13, 3/13, 12/13)` (flat radial leak `4/13`, tangent energy `153/169`), `SO(3)` exact `0/1` conjugacy witness, and `GL(3)` `D = diag(5, 16, 1)` lax defect witness `53361/15625`.
- `GeodesicInterp/FiberwiseDomain.lean` (12 theorems): `StaticFamilyQ` and domain-preserving morphisms `StaticMorQ` (associativity and unit laws by `rfl`), compositional preservation of fiberwise non-vacuity, `(∀ p : Fin 11, ∃ x, O p x) → (∃ p x, O p x)`, and a constructive `Fin 11` countermodel with `1` inhabited fiber and `10/11` empty fibers refuting the converse.
- `GeodesicInterp/Holonomy.lean` (16 theorems): 3D Lagrange (`vec3_normSq_cross`), BAC–CAB (`vec3_cross_bac_cab`), and Cauchy–Binet Gram identity (`gram3Det_eq_tripleProd_sq`), universal coplanar zero-holonomy on both orthogonal normals (`coplanar_normal_zero_holonomy`) and equatorial great circles (`coplanar_great_circle_zero_holonomy`), exact octant (`det G = 1`, `hol^2 = 2`), rational triangle (`det G = 256/625`, `hol^2 = 64/185`), and coplanar null (`det G = 0`, `hol^2 = 0`) witnesses, plus the 1D radial affine non-commutativity wall (`f ∘ g - g ∘ f = -1 ≠ 0` while `det G = 0`) and 2D coplanar rotation-vs-scaling obstruction.
- `GeodesicInterp/CovariantAccel.lean` (7 theorems): universal planar great-circle flat-chord radial contamination (`r(c - r) < 0`), universal flat second-difference centripetal squared norm (`4(r - c)^2 > 0`), universal zero Levi-Civita covariant acceleration (`geodesic_covariant_accel_zero`), and the exact Pythagorean witness `(1, 0, 0) → (3/5, 4/5, 0) → (-7/25, 24/25, 0)` (chord contamination `-2/5`, radial energy `1/5`, flat `Δ²` squared norm `16/25`, covariant acceleration `0/1`).
- `GeodesicInterp/WishartPullback.lean` (16 theorems): universal 2×2 PSD determinant rescue (`det(G + aI) = (ps - q^2) + a(p + s) + a^2 ≥ a^2 > 0`), universal 2×2 Jacobian pullback `J^T J` PSD identity, universal 3×3 diagonal PSD rescue, universal strict condition-number contraction (`wishart_kappa_strict_contraction`), universal spectral-contrast decay and arbitrary erasure wall (`wishart_contrast_strict_decay`, `wishart_contrast_vanishes`), and exact rational witnesses at `a = 3/20` (singular `det 0 → 6009/400`, `κ = 2003/3`; ill-conditioned `κ: 10^6 → 1001500/1501`) and `a = 10^4` (contrast `999999/1003001 → 999999/201000001`).
- `VerifyAxioms.lean`: exhaustive `#print axioms` check over all 208 public theorems.
- `verify_geodesic_interp.py` & `test_geodesic_interp.py`: independent zero-float, zero-bare-assert exact-rational Python cross-oracle and unit tests.

## Reproducing Locally

```bash
LEAN_NUM_THREADS=1 lake build
lake env lean VerifyAxioms.lean
lake env leanchecker --fresh GeodesicInterp
python3 -I -B verify_geodesic_interp.py --json
python3 -I -B test_geodesic_interp.py -v
```

License: Apache-2.0.
