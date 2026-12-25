import TusiKashiSchurStiefel

/-!
Axiom audit. Every theorem stated in the package is printed; the final command walks over *every*
declaration of the package, including definitions and auxiliary ones, and fails unless its axioms
are among `propext`, `Classical.choice`, `Quot.sound`.
-/

open TusiKashiSchurStiefel

#print axioms coupleX_two
#print axioms coupleY_two
#print axioms tusi_rectilinear
#print axioms tusi_range
#print axioms tusi_converse
#print axioms rectilinear_iff
#print axioms exists_angle
#print axioms ellipse_locus
#print axioms ellipse_equation
#print axioms ellipse_semiaxes
#print axioms couple_eq_phases
#print axioms phase_pair
#print axioms phase_pair_im
#print axioms single_phase_real_iff
#print axioms phase_pair_real_iff
#print axioms conj_pair_eq_harmonic
#print axioms tusi_hasDerivAt
#print axioms tusi_deriv
#print axioms tusi_hasDerivAt_deriv
#print axioms tusi_hasDerivAt_vertical
#print axioms tusi_harmonic
#print axioms tusi_speed
#print axioms kashiMap_sin
#print axioms kashiMap_eq_self_iff
#print axioms kashiMap_sub
#print axioms maps_to_closed_interval
#print axioms maps_to_closed_interval_iff
#print axioms kashiMap_lipschitz
#print axioms kashiMap_lipschitz_optimal
#print axioms kashi_fixedPoint_unique
#print axioms kashi_fixedPoint_existsUnique
#print axioms kashi_fixedPoint_eq_sin
#print axioms kashi_iterate_bound
#print axioms kashi_tendsto
#print axioms kashi_rounding_sum
#print axioms kashi_rounding_floor
#print axioms kashi_rounding_mem
#print axioms fiftieth_constants
#print axioms sin_three_degrees_mem
#print axioms sin_one_degree_mem
#print axioms sin_one_degree_fixed
#print axioms kashi_fiftieth
#print axioms kashi_sin_one_degree
#print axioms kashi_rounding_fiftieth
#print axioms kashi_rounded_sin_one_degree
#print axioms amplification_bound
#print axioms fiftieth_not_mapsTo_at_top
#print axioms kashi_full_range
#print axioms weinstein_aronszajn
#print axioms schur_det
#print axioms det_fromBlocks_swap
#print axioms schur_det'
#print axioms nuisance_whitened_ratio
#print axioms nuisance_whitened_ratio'
#print axioms det_lt_exp_trace
#print axioms exists_whitener
#print axioms posDef_congr
#print axioms posSemidef_congr
#print axioms det_lt_of_trace_inv_mul_le
#print axioms det_lt_det_of_loewner
#print axioms det_le_det_of_loewner
#print axioms hadamard_lt
#print axioms hadamard_eq_iff
#print axioms hadamard_le
#print axioms inv_sub_inv_eq
#print axioms inv_antitone
#print axioms inv_strictAnti
#print axioms precision_antitone
#print axioms mulVec_inv_mulVec
#print axioms dotProduct_mulVec_symm
#print axioms filter_square
#print axioms filterSnr_le
#print axioms filterSnr_eq_iff
#print axioms isotropic_filter_lt_iff
#print axioms one_le_inv_diag_mul_diag
#print axioms nuisance_posDef
#print axioms signal_posDef
#print axioms schur_posDef
#print axioms inv_toBlocks₂₂
#print axioms coupling_posSemidef
#print axioms coupling_eq_zero_iff
#print axioms whitened_precision_ge
#print axioms whitened_det_lt_iff
#print axioms fischer_lt_iff
#print axioms gain_eq
#print axioms one_lt_gain_iff
#print axioms corrCov_eq
#print axioms corrCov_det
#print axioms diagGain_corrCov
#print axioms diagGain_smul
#print axioms diagGain_scaled
#print axioms witness_rat
#print axioms witness_real
#print axioms one_le_diagGain
#print axioms one_lt_diagGain_iff
#print axioms corrCov_quadratic
#print axioms corrCov_isHermitian
#print axioms corrCov_posDef_iff
#print axioms corrCov_loewner
#print axioms gain_sub_one
#print axioms gain_strictMonoOn
#print axioms gain_strictAntiOn
#print axioms gain_not_loewner_monotone
#print axioms gain_eq_witness_iff
#print axioms corrCov_inv
#print axioms corrCov_inv'
#print axioms corrCov_diagonal
#print axioms precisionRatio_corrCov
#print axioms precisionRatio_coordinate
#print axioms precisionRatio_orthogonal
#print axioms witness_precision
#print axioms witness_filter
#print axioms witness_schur
#print axioms no_right_isometry_of_lt
#print axioms right_isometry_exists_iff
#print axioms inner_toLp_eq_dotProduct
#print axioms dotProduct_mulVec_mulVec
#print axioms left_isometry_tfae
#print axioms left_isometry_inner
#print axioms left_isometry_norm
#print axioms left_isometry_injective
#print axioms left_isometry_card_le
#print axioms ambient_projector
#print axioms transpose_mulVec_eq_zero_iff
#print axioms ambient_decomposition
#print axioms ambient_projector_eq_one_iff
#print axioms det_transfer
#print axioms lift_action
#print axioms finrank_ker_transpose
#print axioms charpoly_transfer

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut decls := 0
  let mut thms := 0
  for (name, info) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless (`TusiKashiSchurStiefel).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    decls := decls + 1
    if info matches .thmInfo _ then
      unless name.isInternalDetail do thms := thms + 1
    if info matches .axiomInfo _ then throwError "axiom declared: {name}"
    for ax in ← liftCoreM (collectAxioms name) do
      unless allowed.contains ax do throwError "{name} depends on {ax}"
  if decls = 0 then throwError "no declarations found"
  logInfo m!"audited {decls} declarations ({thms} named theorems): only propext, Classical.choice, Quot.sound"
