import SpinorWY

/-!
Axiom audit. The first checks print the dependencies of selected results. The final command
counts declarations by module and checks that their combined axiom dependencies are exactly
`propext`, `Classical.choice`, and `Quot.sound`.
-/

open SpinorWY

#print axioms rankOne_mulVec
#print axioms factor_mulVec_self
#print axioms factor_mulVec_orthogonal
#print axioms factor_mul_factor
#print axioms factor_pow
#print axioms factor_conjTranspose_mul_self
#print axioms factor_mul_conjTranspose_self
#print axioms norm_sq_factor_mulVec
#print axioms norm_factor_mulVec_le
#print axioms factor_unitary_iff
#print axioms factor_unitary_iff_sq
#print axioms factor_zero_phase_isHermitian
#print axioms factor_zero_phase_posSemidef
#print axioms one_sub_factor_zero_phase_posSemidef
#print axioms factor_one_pi
#print axioms det_rankOne
#print axioms det_factor
#print axioms det_chronProd
#print axioms det_stdProd
#print axioms det_chronProd_factor
#print axioms norm_det_chronProd
#print axioms isUnit_chronProd_iff
#print axioms det_limit_eq_zero
#print axioms exists_singular_limit
#print axioms factor_pow_tendsto
#print axioms tLow_last_castSucc
#print axioms tUp_castSucc_last
#print axioms tLow_diag
#print axioms tUp_diag
#print axioms tLow_lowerTriangular
#print axioms tUp_upperTriangular
#print axioms tUp_eq_tLow_conjTranspose
#print axioms chronProd_eq
#print axioms stdProd_eq
#print axioms tLow_add_conjTranspose
#print axioms tUp_add_conjTranspose
#print axioms tLow_unitary_identity_iff
#print axioms tUp_unitary_identity_iff
#print axioms unitary_identity_iff_radii
#print axioms one_sub_chronProd_gram
#print axioms unitary_identity_fails_zero_vector
#print axioms unitary_identity_fails_contractive
#print axioms rankOne_commutator
#print axioms rankOne_not_commute
#print axioms rankOne_commute_iff
#print axioms order_matters_witness
#print axioms hopf_dot_self
#print axioms norm_hopf
#print axioms hopf_smul
#print axioms hopf_eq_iff
#print axioms hopf_surjective
#print axioms hopfProj_bijective
#print axioms hopf_eq_pauli
#print axioms exists_su2
#print axioms hopf_equivariant
#print axioms pauliVec_rot
#print axioms rot_mem
#print axioms rotHom
#print axioms rotHom_eq_one_iff
#print axioms rotHom_surjective
#print axioms rot_phaseSU2
#print axioms den_pos
#print axioms den_eq_zero_iff
#print axioms hopf_factor
#print axioms height_factor
#print axioms height_factor_phase_indep
#print axioms transverse_factor
#print axioms one_sub_height_factor
#print axioms rhoPCS_lt_one
#print axioms rhoPCS_strictAntiOn
#print axioms rhoPCS_isLeast
#print axioms rhoPCS_isGreatest
#print axioms rhoPCS_tendsto_north
#print axioms sphereMap_comp
#print axioms polar_cap_contraction
#print axioms polar_cap_iterate
#print axioms iterate_tendsto_north
#print axioms sphereMap_south
#print axioms not_global_contraction
#print axioms south_repels
#print axioms chordSq_sphereMap
#print axioms cap_pairwise_contraction_iff
#print axioms cayley_spec
#print axioms cayley_normSq
#print axioms cayleyStep_height
#print axioms cayleyStep_ratio
#print axioms cayleyPole_lt_one_iff
#print axioms cayleyStep_up
#print axioms cayleyStep_down
#print axioms IsMidpointStep.normSq_eq
#print axioms IsMidpointStep.transverse
#print axioms midpointPole_tendsto
#print axioms midpointPole_lt_one
#print axioms pade_two
#print axioms pade_neg
#print axioms pade_sq_mono
#print axioms pade_sq_tendsto
#print axioms pade_lt_exp
#print axioms midpoint_faster_small
#print axioms exact_vs_midpoint
#print axioms exact_vs_cayley
#print axioms exact_lt_midpoint_iff
#print axioms exact_lt_cayley_iff
#print axioms exact_faster_of_large_precession
#print axioms exact_unconditional
#print axioms hopf_hasDerivAt
#print axioms flowSL_eq_exp
#print axioms flowSL_add
#print axioms llg_flow
#print axioms flow_step
#print axioms hopf_flow_step
#print axioms IsLLG.normSq_eq
#print axioms IsLLG.unique
#print axioms IsLLG.step_exact
#print axioms IsLLG.step_exact_sphere
#print axioms IsLLG.iterate_exact
#print axioms factor_conj
#print axioms isDown_of_rot
#print axioms exists_isDown
#print axioms IsDown.factor_eq
#print axioms hopf_factor_dir
#print axioms isLLG_conj_flow
#print axioms IsLLG.step_exact_general
#print axioms IsLLG.step_exact_dir
#print axioms exists_unit_direction
#print axioms llg_existsUnique
#print axioms IsLLG.height_hasDerivAt
#print axioms height_rate_nonneg
#print axioms IsLLG.height_monotone
#print axioms IsLLG.height_eq
#print axioms IsLLG.height_precession_indep
#print axioms IsLLG.perp_eq
#print axioms IsLLG.meridian
#print axioms IsLLG.leaves_meridian
#print axioms IsLLG.height_tendsto

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := #[`SpinorWY.CompactWY, `SpinorWY.Factor, `SpinorWY.Flow, `SpinorWY.GeneralField,
    `SpinorWY.Hopf, `SpinorWY.PolarMap, `SpinorWY.Rotation, `SpinorWY.Schemes, `SpinorWY,
    env.mainModule]
  for moduleName in modules do
    unless moduleName == env.mainModule || env.header.moduleNames.contains moduleName do
      throwError "audit module not found: {moduleName}"
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut observed : NameSet := {}
  let mut counts := modules.map fun _ => (0, 0)
  for (name, info) in env.constants do
    let moduleName := match env.getModuleIdxFor? name with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => env.mainModule
    let some idx := modules.idxOf? moduleName | continue
    let (decls, thms) := counts[idx]!
    let namedTheorem := (info matches .thmInfo _) && !name.isInternalDetail
    counts := counts.set! idx (decls + 1, thms + (if namedTheorem then 1 else 0))
    if info matches .axiomInfo _ then throwError "unexpected axiom declaration: {name}"
    for ax in ← liftCoreM (collectAxioms name) do
      unless allowed.contains ax do throwError "{name} depends on {ax}"
      observed := observed.insert ax
  for ax in allowed do
    unless observed.contains ax do throwError "expected axiom dependency absent: {ax}"
  for (moduleName, (decls, thms)) in modules.zip counts do
    logInfo m!"{moduleName}: {decls} declarations ({thms} named theorems)"
  let (decls, thms) := counts.foldl (fun (d, t) (d', t') => (d + d', t + t')) (0, 0)
  if decls = 0 then throwError "no declarations found"
  logInfo m!"audited {decls} declarations ({thms} named theorems): only propext, Classical.choice, Quot.sound"
