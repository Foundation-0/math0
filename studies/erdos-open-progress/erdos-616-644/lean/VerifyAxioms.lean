import Erdos616And644

-- Axiom audit for the 13 main theorems (one `#print axioms` line each).
-- CI (.github/workflows/erdos-616-644-ci.yml) fails if any theorem is missing from this output or
-- depends on an axiom other than propext, Classical.choice, Quot.sound.
#print axioms Erdos616And644.s_intersecting_tau_bound
#print axioms Erdos616And644.erdos616_two_intersecting
#print axioms Erdos616And644.erdos616_three_intersecting
#print axioms Erdos616And644.erdos616_universal_helly_caseB
#print axioms Erdos616And644.erdos616_universal_helly_caseA
#print axioms Erdos616And644.erdos616_four_intersecting_closure
#print axioms Erdos616And644.erdos616_m4_farkas_bound
#print axioms Erdos616And644.erdos616_m4_large_s
#print axioms Erdos616And644.erdos616_m4_triple_bound
#print axioms Erdos616And644.erdos616_full_pairwise_closure
#print axioms Erdos616And644.erdos616_complement_star_rigidity
#print axioms Erdos616And644.erdos644_fano_static_killing
#print axioms Erdos616And644.erdos644_alpha_half_closure
