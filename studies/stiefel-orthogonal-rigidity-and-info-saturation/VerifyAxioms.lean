import StiefelSaturation

/-!
Axiom audit. The headline theorems are printed one by one; the final command walks over *every*
declaration of the package and fails unless its axioms are among `propext`, `Classical.choice`,
`Quot.sound`.
-/

open StiefelSaturation

#print axioms frobSq_eq_norm_sq
#print axioms stiefel_transpose_isometry
#print axioms stiefel_projector
#print axioms stiefel_dim_le
#print axioms procrustes_frobenius_eq
#print axioms procrustes_von_neumann_bound
#print axioms exists_svd
#print axioms procrustes_isLeast
#print axioms exists_eigendecomposition
#print axioms IsEigendecomposition.eq_sortedEig
#print axioms ky_fan_le
#print axioms ky_fan_attained
#print axioms maximizer_projector
#print axioms spectral_gap_orthogonal_rigidity
#print axioms maximizers_eq_orbit
#print axioms gap_collapse_nonunique
#print axioms unique_maximizer_iff_gap
#print axioms spectral_gap_collapse_nonunique
#print axioms gl_pairing_invariant
#print axioms frobSq_gauge
#print axioms gl_gauge_unbounded_distortion
#print axioms gauge_distorts_every_nonzero
#print axioms gibbs
#print axioms FinDist.condEntropy_eq
#print axioms FinDist.condEntropy_eq_avg
#print axioms FinDist.condIndep_iff_mul
#print axioms FinDist.condMutualInfo_eq_relEntropy
#print axioms FinDist.condMutualInfo_nonneg_iff
#print axioms FinDist.condMutualInfo_symm
#print axioms FinDist.condMutualInfo_le_log_card
#print axioms FinDist.info_chain_identity
#print axioms FinDist.info_side_budget_saturation
#print axioms FinDist.condEntropy_comp
#print axioms FinDist.mutualInfo_comp
#print axioms FinDist.condMutualInfo_eq_zero_of_comp
#print axioms prefix_omission_paradox
#print axioms fiber_bijection_mi_conserved_coord_collapse

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut decls := 0
  let mut thms := 0
  for (name, info) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless (`StiefelSaturation).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    decls := decls + 1
    if info matches .thmInfo _ then
      unless name.isInternalDetail do thms := thms + 1
    if info matches .axiomInfo _ then throwError "axiom declared: {name}"
    for ax in ← liftCoreM (collectAxioms name) do
      unless allowed.contains ax do throwError "{name} depends on {ax}"
  if decls = 0 then throwError "no declarations found"
  logInfo m!"audited {decls} declarations ({thms} named theorems): only propext, Classical.choice, Quot.sound"
