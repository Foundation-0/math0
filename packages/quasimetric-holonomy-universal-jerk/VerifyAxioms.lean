/-
SPDX-License-Identifier: MIT

Axiom audit for QuasimetricHolonomyUniversalJerk:
Every non-private declaration across all three modules —
IntRingZeroAxiom (76 decls: 1 inductive + 11 defs + 64 theorems),
QuasimetricHolonomy (36 decls: 11 defs + 25 theorems [18 core + 7 listSum lemmas]),
and UniversalJerkConservation (15 decls: 7 defs + 8 theorems) —
127/127 public declarations total, must report literal `[]`
("does not depend on any axioms").
-/

import QuasimetricHolonomyUniversalJerk

-- IntRingZeroAxiom public declarations (76: 1 inductive + 11 defs + 64 theorems)
#print axioms ZeroAxiomInt.nat_add_zero
#print axioms ZeroAxiomInt.nat_zero_add
#print axioms ZeroAxiomInt.nat_add_succ
#print axioms ZeroAxiomInt.nat_succ_add
#print axioms ZeroAxiomInt.nat_add_comm
#print axioms ZeroAxiomInt.nat_add_assoc
#print axioms ZeroAxiomInt.nat_mul_zero
#print axioms ZeroAxiomInt.nat_zero_mul
#print axioms ZeroAxiomInt.nat_succ_mul
#print axioms ZeroAxiomInt.nat_mul_comm
#print axioms ZeroAxiomInt.nat_mul_add
#print axioms ZeroAxiomInt.nat_add_mul
#print axioms ZeroAxiomInt.nat_mul_assoc
#print axioms ZeroAxiomInt.nat_mul_one
#print axioms ZeroAxiomInt.nat_one_mul
#print axioms ZeroAxiomInt.nat_zero_sub
#print axioms ZeroAxiomInt.nat_succ_sub_succ
#print axioms ZeroAxiomInt.subNatNat_eq_ofNat
#print axioms ZeroAxiomInt.subNatNat_zero_succ
#print axioms ZeroAxiomInt.subNatNat_succ_succ
#print axioms ZeroAxiomInt.subNatNat_add_cancel_right
#print axioms ZeroAxiomInt.subNatNat_self
#print axioms ZeroAxiomInt.subNatNat_eq_of_add_eq
#print axioms ZeroAxiomInt.subNatNat_add_subNatNat
#print axioms ZeroAxiomInt.neg_subNatNat
#print axioms ZeroAxiomInt.subNatNat_mul_subNatNat
#print axioms ZeroAxiomInt.posPart
#print axioms ZeroAxiomInt.negPart
#print axioms ZeroAxiomInt.eq_subNatNat
#print axioms ZeroAxiomInt.z_add_comm
#print axioms ZeroAxiomInt.z_add_assoc
#print axioms ZeroAxiomInt.z_add_zero
#print axioms ZeroAxiomInt.z_zero_add
#print axioms ZeroAxiomInt.z_add_neg_self
#print axioms ZeroAxiomInt.z_neg_add_self
#print axioms ZeroAxiomInt.z_neg_neg
#print axioms ZeroAxiomInt.z_neg_add
#print axioms ZeroAxiomInt.z_sub_eq
#print axioms ZeroAxiomInt.z_sub_self
#print axioms ZeroAxiomInt.z_mul_comm
#print axioms ZeroAxiomInt.z_mul_zero
#print axioms ZeroAxiomInt.z_zero_mul
#print axioms ZeroAxiomInt.z_mul_one
#print axioms ZeroAxiomInt.z_one_mul
#print axioms ZeroAxiomInt.z_mul_neg
#print axioms ZeroAxiomInt.z_neg_mul
#print axioms ZeroAxiomInt.z_mul_add
#print axioms ZeroAxiomInt.z_add_mul
#print axioms ZeroAxiomInt.z_mul_sub
#print axioms ZeroAxiomInt.z_sub_mul
#print axioms ZeroAxiomInt.z_mul_assoc
#print axioms ZeroAxiomInt.z_eq_zero_of_eq_neg
#print axioms ZeroAxiomInt.z_sub_pos_of_lt
#print axioms ZeroAxiomInt.z_mul_pos
#print axioms ZeroAxiomInt.z_lt_add_pos
#print axioms ZeroAxiomInt.z_sub_add_sub
#print axioms ZeroAxiomInt.LinExpr
#print axioms ZeroAxiomInt.evalLin
#print axioms ZeroAxiomInt.evalForm
#print axioms ZeroAxiomInt.isZeroInt
#print axioms ZeroAxiomInt.addTerm
#print axioms ZeroAxiomInt.addForms
#print axioms ZeroAxiomInt.scaleForm
#print axioms ZeroAxiomInt.normLin
#print axioms ZeroAxiomInt.eval_normLin
#print axioms ZeroAxiomInt.z_lin_eq
#print axioms ZeroAxiomInt.z_pos_add_pos
#print axioms ZeroAxiomInt.natEven
#print axioms ZeroAxiomInt.intEven
#print axioms ZeroAxiomInt.bool_not_not
#print axioms ZeroAxiomInt.intEven_add_one
#print axioms ZeroAxiomInt.z_add_left_cancel
#print axioms ZeroAxiomInt.z_pow2
#print axioms ZeroAxiomInt.z_pow3
#print axioms ZeroAxiomInt.z_pow4
#print axioms ZeroAxiomInt.z_pow5

-- QuasimetricHolonomy definitions (11)
#print axioms InversePsychophysics.skewPart
#print axioms InversePsychophysics.symPart
#print axioms InversePsychophysics.delta0
#print axioms InversePsychophysics.delta1
#print axioms InversePsychophysics.holonomy3
#print axioms InversePsychophysics.sympForm
#print axioms InversePsychophysics.listSum
#print axioms InversePsychophysics.scaledPhi
#print axioms InversePsychophysics.scaledGrad
#print axioms InversePsychophysics.scaledCurl
#print axioms InversePsychophysics.coopBilinear

-- QuasimetricHolonomy theorems (25 total: 18 core + 7 listSum lemmas)
#print axioms InversePsychophysics.skewPart_antisym
#print axioms InversePsychophysics.skewPart_diag
#print axioms InversePsychophysics.symPart_comm
#print axioms InversePsychophysics.decompose_twice
#print axioms InversePsychophysics.holonomy3_eq_delta1_skew
#print axioms InversePsychophysics.delta1_delta0_eq_zero
#print axioms InversePsychophysics.tversky_holonomy_zero
#print axioms InversePsychophysics.nonzero_holonomy_obstructs_tversky
#print axioms InversePsychophysics.sympForm_holonomy_eq_twice_area
#print axioms InversePsychophysics.sympForm_not_tversky
#print axioms InversePsychophysics.listSum_add
#print axioms InversePsychophysics.listSum_sub
#print axioms InversePsychophysics.listSum_const
#print axioms InversePsychophysics.listSum_mul_left
#print axioms InversePsychophysics.listSum_zero
#print axioms InversePsychophysics.listSum_swap
#print axioms InversePsychophysics.listSum_neg
#print axioms InversePsychophysics.skew_double_sum_zero
#print axioms InversePsychophysics.scaledCurl_div_free
#print axioms InversePsychophysics.scaledCurl_antisym
#print axioms InversePsychophysics.scaledCurl_delta1
#print axioms InversePsychophysics.hodge_grad_curl_orthogonal
#print axioms InversePsychophysics.coopBilinear_mixed_diff
#print axioms InversePsychophysics.coopBilinear_obstructs_additive
#print axioms InversePsychophysics.strict_subadditive_obstructs_riemannian_1d

-- UniversalJerkConservation definitions (7)
#print axioms UniversalJerk.d1
#print axioms UniversalJerk.d2
#print axioms UniversalJerk.d3
#print axioms UniversalJerk.d6
#print axioms UniversalJerk.c1Kink
#print axioms UniversalJerk.sawtooth
#print axioms UniversalJerk.deltaBasis

-- UniversalJerkConservation theorems (8)
#print axioms UniversalJerk.quad_d2_eq_two_a
#print axioms UniversalJerk.quad_d3_zero
#print axioms UniversalJerk.d3_zero_implies_quad
#print axioms UniversalJerk.c1Kink_jerk_pos
#print axioms UniversalJerk.sawtooth_amplification
#print axioms UniversalJerk.quintic_euler_lagrange_zero
#print axioms UniversalJerk.discrete_euler_lagrange_impulse
#print axioms UniversalJerk.parseval_whitenoise_obstruction
