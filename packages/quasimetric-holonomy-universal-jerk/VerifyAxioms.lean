/-
SPDX-License-Identifier: MIT

Axiom audit for QuasimetricHolonomyUniversalJerk:
Every non-private declaration in QuasimetricHolonomy (25 theorems + 9 defs)
and UniversalJerkConservation (8 theorems + 7 defs) must report literal `[]`
("does not depend on any axioms").
-/

import QuasimetricHolonomyUniversalJerk

-- QuasimetricHolonomy definitions (9)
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

-- QuasimetricHolonomy theorems (25 total: 19 core + 6 listSum lemmas)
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
