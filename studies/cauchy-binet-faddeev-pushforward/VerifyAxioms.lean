import CauchyBinetFaddeev

/-!
Axiom audit. The headline theorems are printed one by one; the final command walks over *every*
declaration of the package and fails unless its axioms are among `propext`, `Classical.choice`,
`Quot.sound`.
-/

open CauchyBinetFaddeev

#print axioms cauchy_binet
#print axioms weighted_cauchy_binet_charpoly
#print axioms ordered_tuple_pushforward
#print axioms coeff_eq_inv_factorial_smul_tuple_sum
#print axioms pushforward_vanishes_above_dim
#print axioms det_gram_eq_sum_sq
#print axioms weighted_gram_pushforward_nonneg
#print axioms mul_lt_choose_two_iff
#print axioms subset_count_dominates
#print axioms subset_count_dominates_total
#print axioms subset_count_not_dominant
#print axioms tuple_count_dominates_iff
#print axioms det_one_add_X_smul_eq_sum
#print axioms coeff_adjugate
#print axioms faddeevB_eq_sum
#print axioms cayley_hamilton_termination
#print axioms mul_faddeevB_pred
#print axioms adjugate_one_add_X_smul
#print axioms one_add_X_smul_mul_sum
#print axioms derivative_det
#print axioms faddeev_leverrier_trace_recurrence
#print axioms faddeevLeVerrier_eq
#print axioms thomson_schur_quadratic_resolvent
#print axioms det_add_vecMulVec
#print axioms det_rank_one_bordering
#print axioms det_rank_one_bordering_polynomial
#print axioms detCoeff_add_rank_one
#print axioms append_point_update
#print axioms quadratic_eq_krylov_sum
#print axioms quadratic_eq_bordered_gram_sum
#print axioms det_orthogonal
#print axioms det_orthogonal_needs_domain
#print axioms det_chirality_transform
#print axioms moment_rightCovariant
#print axioms moment_leftCovariant
#print axioms moment_two_sided_blind
#print axioms det_special_orthogonal_invariant
#print axioms det_reflection_neg
#print axioms gram_blind_to_chirality
#print axioms scatter_blind_to_chirality
#print axioms exists_reflection
#print axioms det_separates_mirror_image
#print axioms det_not_function_of_gram
#print axioms det_eq_zero_of_achiral
#print axioms det_eq_zero_of_hyperplane
#print axioms det_sq_function_of_gram
#print axioms chirality_witness

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut decls := 0
  let mut thms := 0
  for (name, info) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless (`CauchyBinetFaddeev).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    decls := decls + 1
    if info matches .thmInfo _ then
      unless name.isInternalDetail do thms := thms + 1
    if info matches .axiomInfo _ then throwError "axiom declared: {name}"
    for ax in ← liftCoreM (collectAxioms name) do
      unless allowed.contains ax do throwError "{name} depends on {ax}"
  if decls = 0 then throwError "no declarations found"
  logInfo m!"audited {decls} declarations ({thms} named theorems): only propext, Classical.choice, Quot.sound"
