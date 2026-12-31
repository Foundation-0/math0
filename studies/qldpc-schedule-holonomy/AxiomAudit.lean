import Lean
import QldpcHolonomy
open Lean Elab Command

/-- Check every constant defined in a `QldpcHolonomy` module, including private and generated ones:
the only axioms allowed are `propext` and `Quot.sound`. -/
elab "#audit_qldpc_holonomy" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Quot.sound]
  let mut n : Nat := 0
  let mut thms : Nat := 0
  let mut mods : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  let mut used : NameSet := {}
  for (m, i) in env.header.moduleNames.toList.zipIdx do
    unless m.getRoot == `QldpcHolonomy do continue
    mods := mods + 1
    for nm in env.header.moduleData[i]!.constNames do
      n := n + 1
      if let some (.thmInfo _) := env.find? nm then thms := thms + 1
      let axs ← liftCoreM <| collectAxioms nm
      for a in axs do used := used.insert a
      let off := axs.filter (fun a => !allowed.contains a)
      unless off.isEmpty do bad := bad.push (nm, off)
  if mods < 16 then throwError "expected 16 modules, found {mods}"
  unless bad.isEmpty do
    throwError m!"axiom audit FAILED for {bad.size} constants: {bad.toList}"
  logInfo m!"axiom audit OK: {n} constants ({thms} theorems) in {mods} modules; axioms used: {used.toList}"

#audit_qldpc_holonomy

/-! Main theorems, printed one by one (a missing name is an error). -/
-- Theorem A
#print axioms QldpcHolonomy.holonomy_criterion
#print axioms QldpcHolonomy.lift_orth_iff
#print axioms QldpcHolonomy.lift_commutes_iff
#print axioms QldpcHolonomy.orth_of_lift
#print axioms QldpcHolonomy.commutes_of_lift
#print axioms QldpcHolonomy.sequential_lifts
#print axioms QldpcHolonomy.Tanner.checkDeg_lift
#print axioms QldpcHolonomy.Tanner.qubitDeg_lift
-- Theorem B
#print axioms QldpcHolonomy.minimal_obstruction
#print axioms QldpcHolonomy.fourQubit_obstructed
#print axioms QldpcHolonomy.fourQubit_good
#print axioms QldpcHolonomy.oneQubit_obstructed
#print axioms QldpcHolonomy.twoQubit_obstructed
#print axioms QldpcHolonomy.obstruction_two_fibres
#print axioms QldpcHolonomy.obstruction_min_general
#print axioms QldpcHolonomy.obstruction_min_simple
#print axioms QldpcHolonomy.commutes_lift_of_small_overlap
-- Theorem C
#print axioms QldpcHolonomy.twoBlock_orth
#print axioms QldpcHolonomy.universal_iff_paired
#print axioms QldpcHolonomy.not_paired_fails
#print axioms QldpcHolonomy.twoBlock_proper_iff
#print axioms QldpcHolonomy.no_degree_optimal_odd
#print axioms QldpcHolonomy.universal_depth
#print axioms QldpcHolonomy.bravyi_universal
#print axioms QldpcHolonomy.bravyi_optimal
#print axioms QldpcHolonomy.star_universal_iff
#print axioms QldpcHolonomy.star_gap
-- Theorem D
#print axioms QldpcHolonomy.first_round_odd
#print axioms QldpcHolonomy.cross_linked_obstruction
#print axioms QldpcHolonomy.pullback_gap
#print axioms QldpcHolonomy.odd_order_gap
#print axioms QldpcHolonomy.gap_family
#print axioms QldpcHolonomy.twin_two_iff
#print axioms QldpcHolonomy.z4_gap
#print axioms QldpcHolonomy.z2_gap
#print axioms QldpcHolonomy.klein_symmetry_breaking
-- Theorem E
#print axioms QldpcHolonomy.proper_lift_iff
#print axioms QldpcHolonomy.strong_lift
#print axioms QldpcHolonomy.not_strong_of_parallel
#print axioms QldpcHolonomy.strong_lift_iff
#print axioms QldpcHolonomy.local_global_dichotomy
