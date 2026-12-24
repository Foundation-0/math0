import Lean
import PolarSubspace

/-!
Fails unless every declaration of the library uses only the three standard axioms.
The list is read from the compiled library, so a new theorem cannot be missed.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut theorems : Nat := 0
  let mut declarations : Nat := 0
  let mut bad : Array MessageData := #[]
  for (moduleName, data) in env.header.moduleNames.zip env.header.moduleData do
    unless (`PolarSubspace).isPrefixOf moduleName do continue
    for name in data.constNames do
      let some info := env.find? name | throwError "missing {name}"
      declarations := declarations + 1
      if info matches .axiomInfo _ then bad := bad.push m!"{name} is a declared axiom"
      let extra := (← liftCoreM (collectAxioms name)).toList.filter (!allowed.contains ·)
      unless extra.isEmpty do bad := bad.push m!"{name} uses {extra}"
      if info matches .thmInfo _ then
        if !name.isInternalDetail && (← liftCoreM (findDeclarationRanges? name)).isSome then
          theorems := theorems + 1
  if theorems == 0 then throwError "no theorem found"
  unless bad.isEmpty do throwError MessageData.joinSep bad.toList "\n"
  logInfo m!"{theorems} theorems, {declarations} declarations, axioms within {allowed}"

#print axioms PolarSubspace.IsPolar.unique
#print axioms PolarSubspace.IsPolar.partial_complex_structure
#print axioms PolarSubspace.IsPolar.right_null
#print axioms PolarSubspace.isPolar_svd
#print axioms PolarSubspace.oddPoly_right_null
#print axioms PolarSubspace.oddPoly_left_null
#print axioms PolarSubspace.oddPoly_symmetric
#print axioms PolarSubspace.oddPoly_skew
#print axioms PolarSubspace.oddPoly_svd
#print axioms PolarSubspace.polar_leak_bound
#print axioms PolarSubspace.polar_leak_attained
#print axioms PolarSubspace.polar_leak_strict
#print axioms PolarSubspace.witness_rank_two
#print axioms PolarSubspace.witness_rank_four
#print axioms PolarSubspace.weight_conservation
#print axioms PolarSubspace.weight_quarter
#print axioms PolarSubspace.polar_conservation
#print axioms PolarSubspace.matrix_quarter
#print axioms PolarSubspace.symmetric_part_censored
#print axioms PolarSubspace.skew_part_censored
#print axioms PolarSubspace.polar_jump
#print axioms PolarSubspace.polar_two_by_two
#print axioms PolarSubspace.cubic_split
#print axioms PolarSubspace.ThreeByThree.new_axis
#print axioms PolarSubspace.ThreeByThree.coupling_entry
#print axioms PolarSubspace.separate_channels_keep_zero
#print axioms PolarSubspace.cayley_left
#print axioms PolarSubspace.cayley_right
#print axioms PolarSubspace.cayley_unique
#print axioms PolarSubspace.rodrigues_orthogonal
#print axioms PolarSubspace.rodrigues_orthogonal'
#print axioms PolarSubspace.rodrigues_fixes
#print axioms PolarSubspace.rodrigues_defect
#print axioms PolarSubspace.rodrigues_orthogonal_iff
#print axioms PolarSubspace.quotient_lt
#print axioms PolarSubspace.crossing_located
#print axioms PolarSubspace.fixed_iff
#print axioms PolarSubspace.band_invariant
#print axioms PolarSubspace.never_settles_at_one
#print axioms PolarSubspace.leaves_bracket
#print axioms PolarSubspace.escape_unbounded
#print axioms PolarSubspace.h_sub
#print axioms PolarSubspace.h_strictMono
#print axioms PolarSubspace.h_error
#print axioms PolarSubspace.h_two_steps
#print axioms PolarSubspace.h_iter
#print axioms PolarSubspace.g5_error
#print axioms PolarSubspace.g5_contracts
#print axioms PolarSubspace.matrix_g5_near_polar
