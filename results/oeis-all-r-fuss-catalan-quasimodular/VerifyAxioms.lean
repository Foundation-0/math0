/-
Copyright (c) 2026 Foundation-0 / math0 contributors.
Released under Apache 2.0 license.

Axiom audit script for `AllRFussCatalan`.
Run via: `lake env lean VerifyAxioms.lean`
Every main theorem MUST depend ONLY on `[]` or `[propext]` (zero `sorryAx`,
zero `Classical.choice`, zero `Quot.sound`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`).
-/
import AllRFussCatalan

-- Theorem 1: General Spectral-Gap Lagrange-Burgers Threshold Law
#print axioms AllRFussCatalan.LagrangeBurgers.lagrangeFlow_fixed
#print axioms AllRFussCatalan.LagrangeBurgers.lagrangeFlow_unique
#print axioms AllRFussCatalan.LagrangeBurgers.lagrangeFlow_zero
#print axioms AllRFussCatalan.LagrangeBurgers.lagrangeFlow_group
#print axioms AllRFussCatalan.LagrangeBurgers.lagrangeFlow_burgers_pde
#print axioms AllRFussCatalan.LagrangeBurgers.lagrangeFlow_coeff_burmann
#print axioms AllRFussCatalan.LagrangeBurgers.lagrangeFlow_binomial_expansion
#print axioms AllRFussCatalan.LagrangeBurgers.lagrangeFlow_gap_truncated
#print axioms AllRFussCatalan.LagrangeBurgers.lagrangeFlow_zero_defect_window
#print axioms AllRFussCatalan.LagrangeBurgers.lagrangeFlow_linear_window
#print axioms AllRFussCatalan.LagrangeBurgers.lagrangeFlow_quadratic_onset
#print axioms AllRFussCatalan.LagrangeBurgers.lagrangeFlow_gap3_k6
#print axioms AllRFussCatalan.LagrangeBurgers.lagrangeFlow_gap3_k9
#print axioms AllRFussCatalan.LagrangeBurgers.voiculescu_S_transform_shift

-- Theorem 2: All-k, All-r Quasimodular Closure, Covariant Ladder, Master Formula & Corollaries
#print axioms AllRFussCatalan.Quasimodular.jacobi_exponent_identity
#print axioms AllRFussCatalan.Quasimodular.covariant_ladder_from_diff_alg
#print axioms AllRFussCatalan.Quasimodular.QMod.theta_mul
#print axioms AllRFussCatalan.Quasimodular.masterFormula_eq_lagrangeFlow
#print axioms AllRFussCatalan.Quasimodular.masterFormula_weight_bound
#print axioms AllRFussCatalan.Quasimodular.masterFormula_weight_slice
#print axioms AllRFussCatalan.Quasimodular.masterFormula_even_vanish
#print axioms AllRFussCatalan.Quasimodular.masterFormula_odd_pure_top
#print axioms AllRFussCatalan.Quasimodular.masterFormula_odd_pure_top_isHomog
#print axioms AllRFussCatalan.Quasimodular.masterFormula_6_eq_lagrangeBurgers_gap3
#print axioms AllRFussCatalan.Quasimodular.masterFormula_9_eq_lagrangeBurgers_gap3

-- Exact Symbolic All-r Columns k = 1..8, k = 6 Cube Completion, Mystery A, and k = 13 Ramanujan Delta Onset
#print axioms AllRFussCatalan.Columns.sigma1_sq_closure
#print axioms AllRFussCatalan.Columns.column1_all_r
#print axioms AllRFussCatalan.Columns.column2_eisenstein_all_r
#print axioms AllRFussCatalan.Columns.column2_divisor_all_r
#print axioms AllRFussCatalan.Columns.column3_eisenstein_all_r
#print axioms AllRFussCatalan.Columns.column3_divisor_all_r
#print axioms AllRFussCatalan.Columns.column4_eisenstein_all_r
#print axioms AllRFussCatalan.Columns.column4_divisor_all_r
#print axioms AllRFussCatalan.Columns.column5_eisenstein_all_r
#print axioms AllRFussCatalan.Columns.column5_divisor_all_r
#print axioms AllRFussCatalan.Columns.column6_eisenstein_all_r
#print axioms AllRFussCatalan.Columns.column6_divisor_all_r
#print axioms AllRFussCatalan.Columns.column7_eisenstein_all_r
#print axioms AllRFussCatalan.Columns.column7_divisor_all_r
#print axioms AllRFussCatalan.Columns.column8_eisenstein_all_r
#print axioms AllRFussCatalan.Columns.column8_divisor_all_r
#print axioms AllRFussCatalan.Columns.quadFeedback6_divisor
#print axioms AllRFussCatalan.Columns.linPart6_divisor
#print axioms AllRFussCatalan.Columns.k6_burgers_cube_completion
#print axioms AllRFussCatalan.Columns.k5_sigma1_coeff_perfect_square
#print axioms AllRFussCatalan.Columns.k5_sigma1_discriminant_zero
#print axioms AllRFussCatalan.Columns.k6_sigma1_coeff_exact_cube
#print axioms AllRFussCatalan.Columns.fussCatalan_distinct_roots
#print axioms AllRFussCatalan.Columns.isHomog_P10_k13
#print axioms AllRFussCatalan.Columns.isHomog_Q10_k13
#print axioms AllRFussCatalan.Columns.k13_weight12_slice_all_r
#print axioms AllRFussCatalan.Columns.k13_ramanujan_delta_decomp1
#print axioms AllRFussCatalan.Columns.k13_ramanujan_delta_decomp2
#print axioms AllRFussCatalan.Columns.a355350_columns_1_to_6
#print axioms AllRFussCatalan.Columns.a355360_columns_1_to_6
