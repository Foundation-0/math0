import A380592Congruence

/-!
# Axioms used by the main theorems

Every line of output should list no axioms, `propext`, or `propext` and `Quot.sound`.
-/

open A380592

/-! ## The congruence and its cases -/

#print axioms A380592.prime_congruence
#print axioms A380592.dvd_a_mul
#print axioms A380592.a_mul_mod
#print axioms A380592.parity
#print axioms A380592.three_dvd_a
#print axioms A380592.a_prime
#print axioms A380592.fails_at_zero
#print axioms A380592.fails_for_four

/-! ## Values computed from the definition of `a` -/

#print axioms A380592.a_zero
#print axioms A380592.a_one
#print axioms A380592.a_two
#print axioms A380592.a_three
#print axioms A380592.a_four

/-! ## Reduction to fixed tables -/

#print axioms A380592.a_mul
#print axioms A380592.fixed_congr
#print axioms A380592.fixed_all
#print axioms A380592.orbit_reduction
#print axioms A380592.a_mul_cong_geom

/-! ## Collapse of the fixed tables -/

#print axioms A380592.score_build
#print axioms A380592.equal_scores_iff
#print axioms A380592.level_build
#print axioms A380592.fixed_eq_build
#print axioms A380592.card_fixed_eq
#print axioms A380592.inner_sum
#print axioms A380592.card_pattern
#print axioms A380592.card_equal_weight
#print axioms A380592.card_fixed

/-! ## Arithmetic modulo a prime -/

#print axioms A380592.dvd_or_dvd
#print axioms A380592.fermat
#print axioms A380592.fermat_neg_two
#print axioms A380592.choose_absorb
#print axioms A380592.prime_dvd_choose
#print axioms A380592.choose_cong
#print axioms A380592.pattern_cong
#print axioms A380592.geom_mul
#print axioms A380592.geom_period
#print axioms A380592.two_not_dvd
#print axioms A380592.three_dvd

/-! ## Definition checks -/

#print axioms A380592.card_unique
#print axioms A380592.card_congr
#print axioms A380592.card_fun
#print axioms A380592.card_subtype
#print axioms A380592.level_iff_exists
#print axioms A380592.score_eq_sum_gain
#print axioms A380592.card_level_congr
#print axioms A380592.total_points
#print axioms A380592.total_points_bounds
#print axioms A380592.common_score_bounds
#print axioms A380592.sum_dist
#print axioms A380592.a_four_eq
