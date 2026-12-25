import D4OrbitSchur

/-!
Axiom audit. The headline theorems are printed one by one; the final command walks over *every*
declaration of the package and fails unless its axioms are among `propext`, `Classical.choice`,
`Quot.sound`.
-/

open D4OrbitSchur

#print axioms grid_action_formulas
#print axioms grid_action_faithful
#print axioms fixed_point_counts
#print axioms burnside_count
#print axioms card_orbit_quotient
#print axioms card_orbit
#print axioms orbit_size_census
#print axioms board_gram
#print axioms orbitIso_transpose_mul_self
#print axioms orbitIso_mul_transpose
#print axioms mul_orbitIso_eq
#print axioms compress_mul
#print axioms board_compression
#print axioms board_compression_ratio
#print axioms board_compression_not_faithful
#print axioms char_row_orthogonality
#print axioms char_column_orthogonality
#print axioms irr_census
#print axioms irr_irreducible
#print axioms d4_proj_eq
#print axioms board_mult
#print axioms board_projectors
#print axioms board_decomposition
#print axioms board_orthogonal_block_diagonalization
#print axioms board_cubic_cost_ratio
#print axioms exists_unitSystem
#print axioms UnitSystem.exists_adapted
#print axioms UnitSystem.Adapted.V_mul_mul_U
#print axioms UnitSystem.Adapted.det_eq_prod
#print axioms UnitSystem.Adapted.charpoly_eq_prod
#print axioms schur_equivariant
#print axioms block_schur
#print axioms det_schur_isotypic
#print axioms woodbury_isotypic
#print axioms posDef_pivot_and_schur
#print axioms schur_factorization_finite_group
#print axioms schur_factorization_D4
#print axioms lp_reynolds_preserves
#print axioms lp_values_eq
#print axioms lp_optimum_on_invariants
#print axioms lp_orbit_reduction
#print axioms board_lp_reduction
#print axioms lipschitz_orbit_bridge

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut decls := 0
  let mut thms := 0
  for (name, info) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless (`D4OrbitSchur).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    decls := decls + 1
    if info matches .thmInfo _ then
      unless name.isInternalDetail do thms := thms + 1
    if info matches .axiomInfo _ then throwError "axiom declared: {name}"
    for ax in ← liftCoreM (collectAxioms name) do
      unless allowed.contains ax do throwError "{name} depends on {ax}"
  if decls = 0 then throwError "no declarations found"
  logInfo m!"audited {decls} declarations ({thms} named theorems): only propext, Classical.choice, Quot.sound"
