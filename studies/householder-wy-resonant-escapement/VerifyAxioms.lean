import HouseholderEscapement

/-!
Axiom audit. The headline theorems are printed one by one; the final command walks over *every*
declaration of the package and fails unless its axioms are among `propext`, `Classical.choice`,
`Quot.sound`.
-/

open HouseholderEscapement

#print axioms householder_mul
#print axioms householder_unitary_iff
#print axioms householder_unitary_iff_norm
#print axioms householder_unitary_iff_phase
#print axioms householder_zero_vector
#print axioms det_householder
#print axioms det_householder_phase
#print axioms householder_eigen_action
#print axioms spectrum_householder
#print axioms spectrum_householder_of_subsingleton
#print axioms householder_real_unitary_iff
#print axioms householder_real_obstruction
#print axioms householder_phase_action
#print axioms householder_phase_mul
#print axioms phaseHom_embedding
#print axioms wy_merge
#print axioms wyT_succ
#print axioms wyT_one
#print axioms wyT_upper_triangular
#print axioms householder_product_wy
#print axioms wyProd_mem_unitaryGroup
#print axioms wyT_add_conjTranspose
#print axioms householder_wy_orthogonality
#print axioms householder_wy_inverse_identity
#print axioms wy_orthogonality_fails_at_zero
#print axioms ket_bra_reassociation
#print axioms ket_bra_reassociation_matrix
#print axioms ket_bra_operation_counts
#print axioms ket_bra_crossover
#print axioms ket_bra_crossover_square
#print axioms ket_bra_crossover_in_n
#print axioms oscillator_closed_form
#print axioms oscillator_bibo_bound
#print axioms bibo_bound_sharp
#print axioms oscillator_between
#print axioms amplitude_le_after_impulse
#print axioms periodic_impulse_amplitude
#print axioms tendsto_steadyAmp
#print axioms real_limit_monotone_obstruction
#print axioms real_multiplier_obstruction
#print axioms resonant_period_selectivity
#print axioms selectivity_ratio_asymptotics
#print axioms resonant_global_max
#print axioms resonant_global_max_small
#print axioms resonance_not_global_max
#print axioms product_sphere_crest_bound
#print axioms exists_abs_eq_peak
#print axioms crest_le_sqrt_dim
#print axioms crest_ceiling_reduction
#print axioms crest_smul
#print axioms bloch_crest_bound
#print axioms gridRound_spec
#print axioms sphere_uniform_grid_error
#print axioms roundState_grid_error
#print axioms parity_gap
#print axioms roundState_grid_error_parity
#print axioms grid_error_attained_dim_four
#print axioms bloch_grid_error_127

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut decls := 0
  let mut thms := 0
  for (name, info) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless (`HouseholderEscapement).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    decls := decls + 1
    if info matches .thmInfo _ then
      unless name.isInternalDetail do thms := thms + 1
    if info matches .axiomInfo _ then throwError "axiom declared: {name}"
    for ax in ← liftCoreM (collectAxioms name) do
      unless allowed.contains ax do throwError "{name} depends on {ax}"
  if decls = 0 then throwError "no declarations found"
  logInfo m!"audited {decls} declarations ({thms} named theorems): only propext, Classical.choice, Quot.sound"
