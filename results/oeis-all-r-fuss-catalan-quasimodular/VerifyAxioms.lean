/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.

Axiom audit script for `AllRFussCatalan`.
Run via: `lake env lean VerifyAxioms.lean`
Every constructive-core theorem MUST depend ONLY on `[]` or `[propext]` (zero `sorryAx`,
zero `Classical.choice`, zero `Quot.sound`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`).
-/
module

public import AllRFussCatalan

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

-- Exact Symbolic All-r Columns k = 1..8, k = 6 Cube Completion, Root Dichotomy, and k = 13 Ramanujan Delta Onset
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

-- Theorem 3: Weierstrass-Eisenstein Exponential Identity, Closed Master Formula, All-Primes p^2 Congruence & Witnesses
#print axioms AllRFussCatalan.WeierstrassPadic.hQM_eq_exp_weierstrassLog
#print axioms AllRFussCatalan.WeierstrassPadic.logFPS_hQM_eq_weierstrassLog
#print axioms AllRFussCatalan.WeierstrassPadic.psiCoeff_eq_exp_weierstrassLog
#print axioms AllRFussCatalan.WeierstrassPadic.masterFormula_closed_exp_all_r
#print axioms AllRFussCatalan.WeierstrassPadic.bernoulliFull_recurrence_2_to_21
#print axioms AllRFussCatalan.WeierstrassPadic.weierstrassLog_eq_bernoulli_eisenstein_1_to_10
#print axioms AllRFussCatalan.WeierstrassPadic.evalConst_psiCoeff_odd_all_n
#print axioms AllRFussCatalan.WeierstrassPadic.weightProj_top_masterFormula_odd
#print axioms AllRFussCatalan.WeierstrassPadic.evalConst_weightProj_masterFormula_odd_all_r
#print axioms AllRFussCatalan.WeierstrassPadic.weierstrassLog_isZLoc_below
#print axioms AllRFussCatalan.WeierstrassPadic.partition_len_ge_two_p2_div
#print axioms AllRFussCatalan.WeierstrassPadic.all_primes_p2_congruence
#print axioms AllRFussCatalan.WeierstrassPadic.evalConst_psiCoeff_prime_unit
#print axioms AllRFussCatalan.WeierstrassPadic.evalConst_weightProj_masterFormula_prime_val
#print axioms AllRFussCatalan.WeierstrassPadic.evalConst_mainTerm_prime_unit
#print axioms AllRFussCatalan.WeierstrassPadic.kaneko_zagier_pk_splitting
#print axioms AllRFussCatalan.WeierstrassPadic.all_primes_cusp_eisenstein_p2_gap
#print axioms AllRFussCatalan.WeierstrassPadic.holomorphic_wt14_eq_smul_E14
#print axioms AllRFussCatalan.WeierstrassPadic.cusp_space_wt14_trivial
#print axioms AllRFussCatalan.WeierstrassPadic.isPrime_13
#print axioms AllRFussCatalan.WeierstrassPadic.isPrime_17
#print axioms AllRFussCatalan.WeierstrassPadic.isPrime_19
#print axioms AllRFussCatalan.WeierstrassPadic.isHomog_P_13
#print axioms AllRFussCatalan.WeierstrassPadic.isHomog_Q_13
#print axioms AllRFussCatalan.WeierstrassPadic.weightProj_masterFormula_13_decomp_a
#print axioms AllRFussCatalan.WeierstrassPadic.weightProj_masterFormula_13_decomp_b
#print axioms AllRFussCatalan.WeierstrassPadic.aE_13_closed_form
#print axioms AllRFussCatalan.WeierstrassPadic.witness_13_padic_valuations
#print axioms AllRFussCatalan.WeierstrassPadic.isHomog_P_15
#print axioms AllRFussCatalan.WeierstrassPadic.isHomog_Q_15
#print axioms AllRFussCatalan.WeierstrassPadic.weightProj_masterFormula_15_decomp_a
#print axioms AllRFussCatalan.WeierstrassPadic.weightProj_masterFormula_15_decomp_b
#print axioms AllRFussCatalan.WeierstrassPadic.aE_15_closed_form
#print axioms AllRFussCatalan.WeierstrassPadic.witness_15_valuations
#print axioms AllRFussCatalan.WeierstrassPadic.isHomog_P_17
#print axioms AllRFussCatalan.WeierstrassPadic.isHomog_Q_17
#print axioms AllRFussCatalan.WeierstrassPadic.weightProj_masterFormula_17_decomp_a
#print axioms AllRFussCatalan.WeierstrassPadic.weightProj_masterFormula_17_decomp_b
#print axioms AllRFussCatalan.WeierstrassPadic.aE_17_closed_form
#print axioms AllRFussCatalan.WeierstrassPadic.witness_17_padic_valuations
#print axioms AllRFussCatalan.WeierstrassPadic.isHomog_P_19
#print axioms AllRFussCatalan.WeierstrassPadic.isHomog_Q_19
#print axioms AllRFussCatalan.WeierstrassPadic.weightProj_masterFormula_19_decomp_a
#print axioms AllRFussCatalan.WeierstrassPadic.weightProj_masterFormula_19_decomp_b
#print axioms AllRFussCatalan.WeierstrassPadic.aE_19_closed_form
#print axioms AllRFussCatalan.WeierstrassPadic.witness_19_padic_valuations
#print axioms AllRFussCatalan.WeierstrassPadic.isHomog_P_21
#print axioms AllRFussCatalan.WeierstrassPadic.isHomog_Q_21
#print axioms AllRFussCatalan.WeierstrassPadic.weightProj_masterFormula_21_decomp_a
#print axioms AllRFussCatalan.WeierstrassPadic.weightProj_masterFormula_21_decomp_b
#print axioms AllRFussCatalan.WeierstrassPadic.aE_21_closed_form
#print axioms AllRFussCatalan.WeierstrassPadic.composite_k21_counterexample
