import LaplacianPrecession

/-!
Axiom audit. The headline theorems are printed one by one; the final command walks over *every*
declaration of the package and fails unless its axioms are among `propext`, `Classical.choice`,
`Quot.sound`.
-/

open LaplacianPrecession

#print axioms d4_stencil_classification
#print axioms finrank_d4Invariants
#print axioms stencilOp_equivariant_iff
#print axioms d4_zero_sum_stencil
#print axioms finrank_d4ZeroSum
#print axioms zero_sum_normal_form
#print axioms stencilOp_planeWave
#print axioms lap_planeWave
#print axioms symbol_taylor_four
#print axioms symbol_taylor_six
#print axioms homogeneousComponent_symbolPoly
#print axioms p2_normalized_iff
#print axioms nine_point_unique_fourth_order_isotropy
#print axioms nine_point_weights
#print axioms ninePoint_eq
#print axioms ninePoint_expansion
#print axioms five_point_not_isotropic
#print axioms no_sixth_order_isotropy
#print axioms fullSymbol_hasSum
#print axioms isotropic_through_four_iff
#print axioms nine_point_unique
#print axioms symbol_nonpos_iff
#print axioms nine_point_negative_semidefinite
#print axioms checkerboard_undamped
#print axioms ninePoint_symbol_range
#print axioms ninePoint_euler_iff
#print axioms energy_identity
#print axioms energy_nonpos
#print axioms energy_antitone
#print axioms llg_field_orthogonal_to_s
#print axioms llg_energy_derivative
#print axioms zero_precession_field
#print axioms zero_precession_field_mem
#print axioms precession_breaks_meridian_trap
#print axioms llgLin_hasDerivAt
#print axioms area_rate
#print axioms trajectory_normSq
#print axioms trajectory_norm
#print axioms trajectory_energy
#print axioms alignment_independent_of_precession
#print axioms llg_trajectory_unique
#print axioms meridian_trap_of_field_in_plane
#print axioms zero_precession_meridian_trap
#print axioms zero_precession_meridian_trap_discrete
#print axioms zero_precession_explicit_midpoint_mem
#print axioms zero_precession_implicit_midpoint
#print axioms implicit_midpoint_can_escape
#print axioms zero_precession_moving_field
#print axioms precession_preserves_symplectic_area
#print axioms precession_closed_form
#print axioms exists_frame
#print axioms precession_azimuth
#print axioms polar_hasDerivAt
#print axioms llg_azimuth_law
#print axioms carrier_demod_bijection
#print axioms carrier_demod_norm
#print axioms demod_add_two_pi
#print axioms carrier_demod_diff
#print axioms carrier_demod_diff_iterate
#print axioms carrier_demod_second_diff
#print axioms pure_carrier
#print axioms envelope_recurrence
#print axioms precession_envelope

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut decls := 0
  let mut thms := 0
  for (name, info) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless (`LaplacianPrecession).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    decls := decls + 1
    if info matches .thmInfo _ then
      unless name.isInternalDetail do thms := thms + 1
    if info matches .axiomInfo _ then throwError "axiom declared: {name}"
    for ax in ← liftCoreM (collectAxioms name) do
      unless allowed.contains ax do throwError "{name} depends on {ax}"
  if decls = 0 then throwError "no declarations found"
  logInfo m!"audited {decls} declarations ({thms} named theorems): only propext, Classical.choice, Quot.sound"
