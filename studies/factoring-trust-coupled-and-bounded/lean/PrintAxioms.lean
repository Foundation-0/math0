import FactoringTrustExt

/-! Prints the axioms of every theorem in the library. -/

open FactoringTrustExt

-- Model
#print axioms FactoringTrustExt.oracle_closed
#print axioms FactoringTrustExt.Growth.Star.trans
#print axioms FactoringTrustExt.Growth.Star.single
#print axioms FactoringTrustExt.Monotone.star
#print axioms FactoringTrustExt.cohesive_of_injective
#print axioms FactoringTrustExt.recorded_determined
-- Characterization
#print axioms FactoringTrustExt.Certifiable.determined
#print axioms FactoringTrustExt.Verifiable.accepts
#print axioms FactoringTrustExt.Verifiable.determined
#print axioms FactoringTrustExt.Verifiable.monotone
#print axioms FactoringTrustExt.verifiable_iff
#print axioms FactoringTrustExt.certifiable_iff_split
#print axioms FactoringTrustExt.oracle_certifiable_iff
#print axioms FactoringTrustExt.closure_gap
#print axioms FactoringTrustExt.leaky_clauses
-- Coupled
#print axioms FactoringTrustExt.CoupledVerifiable.determined
#print axioms FactoringTrustExt.CoupledVerifiable.monoC
#print axioms FactoringTrustExt.coupled_iff_push
#print axioms FactoringTrustExt.monoC_iff_push
#print axioms FactoringTrustExt.coupled_iff_certifiable
#print axioms FactoringTrustExt.coupled_characterization
#print axioms FactoringTrustExt.coupled_cohesion_exact
#print axioms FactoringTrustExt.monoC_split
#print axioms FactoringTrustExt.frozen_suffices_iff
#print axioms FactoringTrustExt.coupled_obstruction
#print axioms FactoringTrustExt.coupled_obstruction_minimal
#print axioms FactoringTrustExt.no_frozen_factorization
#print axioms FactoringTrustExt.monoC_push_separate
-- Rank
#print axioms FactoringTrustExt.le_of_injective
#print axioms FactoringTrustExt.cover_lower_bound
#print axioms FactoringTrustExt.fails_cover
#print axioms FactoringTrustExt.rank_of_transversal
#print axioms FactoringTrustExt.rank_eq_of_single_failures
#print axioms FactoringTrustExt.mem_all8
#print axioms FactoringTrustExt.clash_or_span
#print axioms FactoringTrustExt.famOf_eq
#print axioms FactoringTrustExt.spans_iff
#print axioms FactoringTrustExt.rank_three_iff
#print axioms FactoringTrustExt.rank_three_without_singles
-- Cube
#print axioms FactoringTrustExt.gauge_closed
#print axioms FactoringTrustExt.gauge_dec_eq
#print axioms FactoringTrustExt.gauge_certifiable_iff
#print axioms FactoringTrustExt.gauge_given_iff
#print axioms FactoringTrustExt.monoC_live
#print axioms FactoringTrustExt.verdict_iff
#print axioms FactoringTrustExt.sixteen_profiles
#print axioms FactoringTrustExt.fail4_iff
#print axioms FactoringTrustExt.fail3_iff
#print axioms FactoringTrustExt.lone_fails
#print axioms FactoringTrustExt.sixteen_settings_rank
#print axioms FactoringTrustExt.eight_settings_rank
-- Budget
#print axioms FactoringTrustExt.CertifiableWithin.determined
#print axioms FactoringTrustExt.VerifiableWithin.monotone
#print axioms FactoringTrustExt.VerifiableWithin.certifiable
#print axioms FactoringTrustExt.within_iff
#print axioms FactoringTrustExt.budget_characterization
#print axioms FactoringTrustExt.poly_absorb
#print axioms FactoringTrustExt.poly_budgets
#print axioms FactoringTrustExt.sized_closed
#print axioms FactoringTrustExt.sized_poly_budgets
#print axioms FactoringTrustExt.trunc_monotone_iff
#print axioms FactoringTrustExt.trunc_monotone_iff_le
#print axioms FactoringTrustExt.trunc_verifiable
#print axioms FactoringTrustExt.budget_drop
#print axioms FactoringTrustExt.budget_starve
-- Reflector
#print axioms FactoringTrustExt.once_monotone
#print axioms FactoringTrustExt.hence_monotone
#print axioms FactoringTrustExt.once_adjoint
#print axioms FactoringTrustExt.hence_adjoint
#print axioms FactoringTrustExt.once_within
#print axioms FactoringTrustExt.once_budget_drop
#print axioms FactoringTrustExt.tick_trans
#print axioms FactoringTrustExt.hence_diagonal
#print axioms FactoringTrustExt.hence_not_certifiable
#print axioms FactoringTrustExt.no_best_below_quiet
#print axioms FactoringTrustExt.small_short
#print axioms FactoringTrustExt.small_coded_iff
#print axioms FactoringTrustExt.adjoint_asymmetry
#print axioms FactoringTrustExt.Within.fed
#print axioms FactoringTrustExt.Within.remove
#print axioms FactoringTrustExt.Within.add
#print axioms FactoringTrustExt.best_above_core
#print axioms FactoringTrustExt.best_above_iff
#print axioms FactoringTrustExt.best_below_iff
#print axioms FactoringTrustExt.starved_sides
-- DownLinear
#print axioms FactoringTrustExt.divergence_iff_forkStable
#print axioms FactoringTrustExt.ForkStable.downLinear
#print axioms FactoringTrustExt.forkStable_iff_downLinear
#print axioms FactoringTrustExt.short_path
#print axioms FactoringTrustExt.climb_add
#print axioms FactoringTrustExt.ancestor_trans
#print axioms FactoringTrustExt.ancestor_downLinear
#print axioms FactoringTrustExt.ancestor_forkStable
#print axioms FactoringTrustExt.diamond_heals
