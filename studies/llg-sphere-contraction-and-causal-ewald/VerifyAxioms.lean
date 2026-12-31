import LlgEwald

/-!
# Axiom audit

`#print axioms` for every theorem of the library, followed by a completeness gate that walks the
environment: it fails if any declaration of an `LlgEwald.*` module depends on an axiom other than
`propext`, `Classical.choice`, `Quot.sound` (so also on `sorryAx` or `Lean.ofReduceBool`), or if the
library declares an axiom of its own.
-/

open LlgEwald

-- LlgEwald.Sphere
#print axioms LlgEwald.ext3
#print axioms LlgEwald.cross_zero_apply
#print axioms LlgEwald.cross_one_apply
#print axioms LlgEwald.cross_two_apply
#print axioms LlgEwald.llg_orthogonal
#print axioms LlgEwald.llg_energy_identity
#print axioms LlgEwald.llg_eq_rotation
#print axioms LlgEwald.dot_self_nonneg
#print axioms LlgEwald.dot_self_eq_zero
#print axioms LlgEwald.llg_energy_nonpos
#print axioms LlgEwald.llg_energy_eq_zero_iff_cross
#print axioms LlgEwald.llg_energy_eq_zero_iff_parallel
#print axioms LlgEwald.llg_energy_eq_zero_iff_poles
#print axioms LlgEwald.one_add_dot_self_pos
#print axioms LlgEwald.rodrigues_normSq
#print axioms LlgEwald.rodrigues_normSq_real
#print axioms LlgEwald.rodrigues_normSq_rat
#print axioms LlgEwald.skew_quadratic_form_zero
#print axioms LlgEwald.isUnit_one_sub_smul_skew
#print axioms LlgEwald.cayley_mulVec_spec
#print axioms LlgEwald.skew_midpoint_normSq
#print axioms LlgEwald.cayley_normSq
#print axioms LlgEwald.skew3_mulVec
#print axioms LlgEwald.skew3_transpose
#print axioms LlgEwald.cayley_skew3_eq_rodrigues
#print axioms LlgEwald.midpoint_step_normSq
#print axioms LlgEwald.norm_toLp_sq
#print axioms LlgEwald.norm_toLp_eq_iff
#print axioms LlgEwald.cayley_norm
#print axioms LlgEwald.rodrigues_norm

-- LlgEwald.Dynamics
#print axioms LlgEwald.hasDerivAt_dot
#print axioms LlgEwald.llg_trajectory_normSq
#print axioms LlgEwald.llg_trajectory_mem_sphere
#print axioms LlgEwald.llg_energy_hasDerivAt
#print axioms LlgEwald.llg_energy_antitone
#print axioms LlgEwald.llg_expansion
#print axioms LlgEwald.llgLin_tangent
#print axioms LlgEwald.llgLin_dot_pole
#print axioms LlgEwald.llgLin_rate
#print axioms LlgEwald.tangent_complex_normSq
#print axioms LlgEwald.llg_hasDerivAt_pole
#print axioms LlgEwald.llgLin_flow_normSq
#print axioms LlgEwald.llgLin_flow_norm
#print axioms LlgEwald.llgLin_flow_exists
#print axioms LlgEwald.euler_lin_normSq
#print axioms LlgEwald.euler_lin_lt_one_iff
#print axioms LlgEwald.midpoint_lin_normSq
#print axioms LlgEwald.midpoint_lin_factor_lt_one

-- LlgEwald.CayleyStep
#print axioms LlgEwald.llgStep_normSq
#print axioms LlgEwald.llgStep_eq_poleStep
#print axioms LlgEwald.poleStep_normSq
#print axioms LlgEwald.denom_pos
#print axioms LlgEwald.sphere_dot_bounds
#print axioms LlgEwald.sphere_dist_sq
#print axioms LlgEwald.poleStep_dot
#print axioms LlgEwald.poleStep_dist_sq
#print axioms LlgEwald.rho_one
#print axioms LlgEwald.qStepSq_lt_one_iff
#print axioms LlgEwald.qStepSq_nonneg
#print axioms LlgEwald.rho_le_rhoCap
#print axioms LlgEwald.rhoCap_lt_one
#print axioms LlgEwald.rhoCap_nonneg
#print axioms LlgEwald.poleStep_dot_ge
#print axioms LlgEwald.poleStep_iterate_dist_sq
#print axioms LlgEwald.poleStepLin_normSq
#print axioms LlgEwald.poleStep_hasDerivAt_pole
#print axioms LlgEwald.rho_tendsto_pole
#print axioms LlgEwald.llgStep_tendsto_pole

-- LlgEwald.Rounding
#print axioms LlgEwald.perturbed_iterate_dist_le_on
#print axioms LlgEwald.perturbed_iterate_dist_le
#print axioms LlgEwald.rounding_error_finite_depth
#print axioms LlgEwald.geom_partial_le
#print axioms LlgEwald.rounding_error_uniform
#print axioms LlgEwald.rounding_error_uniform_on
#print axioms LlgEwald.star_contraction_perturbed
#print axioms LlgEwald.kick_recovery
#print axioms LlgEwald.kick_recovery_fraction
#print axioms LlgEwald.kick_recovery_rounded
#print axioms LlgEwald.expanding_escape
#print axioms LlgEwald.affine_iterate
#print axioms LlgEwald.witness_attains_finite_depth
#print axioms LlgEwald.expanding_witness
#print axioms LlgEwald.expanding_witness_diverges
#print axioms LlgEwald.contracting_witness_tendsto
#print axioms LlgEwald.roundQ115_mem
#print axioms LlgEwald.abs_roundQ115_sub_le
#print axioms LlgEwald.roundQ115_one
#print axioms LlgEwald.q115_error_uniform

-- LlgEwald.LlgRounding
#print axioms LlgEwald.norm_sq_ofLp
#print axioms LlgEwald.ofLp_unit
#print axioms LlgEwald.dist_sq_ofLp
#print axioms LlgEwald.field_polar
#print axioms LlgEwald.llgMap_norm
#print axioms LlgEwald.llgMap_axis_fixed
#print axioms LlgEwald.llgMap_not_contraction_sphere
#print axioms LlgEwald.llgMap_not_contraction_ambient
#print axioms LlgEwald.llgMap_radial_drift
#print axioms LlgEwald.qCap_nonneg
#print axioms LlgEwald.qCap_lt_one
#print axioms LlgEwald.llgMap_cap_contraction
#print axioms LlgEwald.llg_rounded_orbit_uniform
#print axioms LlgEwald.normalize_dist_le
#print axioms LlgEwald.roundVec_dist_le
#print axioms LlgEwald.roundVec_ne_zero
#print axioms LlgEwald.q115_llg_uniform

-- LlgEwald.ExpSum
#print axioms LlgEwald.sum_Icc_one_eq_range
#print axioms LlgEwald.modeState_eq_sum
#print axioms LlgEwald.expSum_recurrence_exact
#print axioms LlgEwald.modeState_add
#print axioms LlgEwald.hybrid_exact
#print axioms LlgEwald.causalConv_error_le
#print axioms LlgEwald.hybrid_error_le
#print axioms LlgEwald.modeState_rounded
#print axioms LlgEwald.modeState_rounded_uniform
#print axioms LlgEwald.causalConv_error_sharp
#print axioms LlgEwald.sliding_window_error
#print axioms LlgEwald.harmonic_tail_ge_log
#print axioms LlgEwald.one_div_eq_integral_pow

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let permitted : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut thms := 0
  let mut decls := 0
  for (modName, modData) in env.header.moduleNames.zip env.header.moduleData do
    if (`LlgEwald).isPrefixOf modName then
      for c in modData.constants do
        decls := decls + 1
        if c matches .axiomInfo _ then throwError "custom axiom: {c.name}"
        if c matches .thmInfo _ then
          unless c.name.isInternalDetail do thms := thms + 1
        let bad := (← liftCoreM <| collectAxioms c.name).filter (· ∉ permitted)
        unless bad.isEmpty do throwError "{c.name} depends on {bad.toList}"
  logInfo m!"axiom gate: {decls} declarations, {thms} named theorems, 0 outside [propext, Classical.choice, Quot.sound]"
