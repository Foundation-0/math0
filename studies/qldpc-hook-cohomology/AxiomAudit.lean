import Lean
import QldpcHook
open Lean Elab Command

/-- Check every constant defined in a `QldpcHook` module, including private and generated ones:
the only axioms allowed are `propext` and `Quot.sound`. -/
elab "#audit_qldpc_hook" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Quot.sound]
  let mut n : Nat := 0
  let mut thms : Nat := 0
  let mut fresh : Nat := 0
  let mut mods : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  let mut used : NameSet := {}
  for (m, i) in env.header.moduleNames.toList.zipIdx do
    unless m.getRoot == `QldpcHook do continue
    mods := mods + 1
    let reused := (`QldpcHook.Base).isPrefixOf m
    for nm in env.header.moduleData[i]!.constNames do
      n := n + 1
      if let some (.thmInfo _) := env.find? nm then
        thms := thms + 1
        unless reused do fresh := fresh + 1
      let axs ← liftCoreM <| collectAxioms nm
      for a in axs do used := used.insert a
      let off := axs.filter (fun a => !allowed.contains a)
      unless off.isEmpty do bad := bad.push (nm, off)
  if mods != 25 then throwError "expected 25 modules, found {mods}"
  unless bad.isEmpty do
    throwError m!"axiom audit FAILED for {bad.size} constants: {bad.toList}"
  logInfo m!"axiom audit OK: {n} constants ({thms} theorems, {fresh} outside Base) in {mods} modules; axioms used: {used.toList}"

#audit_qldpc_hook

/-! Main theorems, printed one by one (a missing name is an error). -/
-- Groups and depth four
#print axioms QldpcHook.colouring_iff_character
#print axioms QldpcHook.character_iff_no_odd_word
#print axioms QldpcHook.twin_depth_four_iff_character
#print axioms QldpcHook.twin_depth_four_iff_words
#print axioms QldpcHook.twin_exact_depth
#print axioms QldpcHook.global_character_suffices
#print axioms QldpcHook.global_character_iff
#print axioms QldpcHook.alt4_separates
#print axioms QldpcHook.dih4_separates
#print axioms QldpcHook.separation_order
-- Circuits and hooks
#print axioms QldpcHook.Pauli.symp_cnot
#print axioms QldpcHook.circuit_correct_iff
#print axioms QldpcHook.x_clean_iff
#print axioms QldpcHook.circuit_commutes_iff_holonomy
#print axioms QldpcHook.syndrome_exact
#print axioms QldpcHook.hook_propagation
#print axioms QldpcHook.fault_insertion
#print axioms QldpcHook.hook_support_eq
#print axioms QldpcHook.hook_reduced
#print axioms QldpcHook.hook_distance_bound
#print axioms QldpcHook.hook_effective_distance
#print axioms QldpcHook.hook_safe_preserves_distance
-- Depth against distance
#print axioms QldpcHook.twin_distance
#print axioms QldpcHook.twin_shallow_hook
#print axioms QldpcHook.twin_hook_depth
#print axioms QldpcHook.mixed_hook
#print axioms QldpcHook.five_shallow
#print axioms QldpcHook.five_tradeoff
-- Lifted products
#print axioms QldpcHook.lp_orth
#print axioms QldpcHook.commutes_of_paired
#print axioms QldpcHook.paired_of_commutes
#print axioms QldpcHook.lp_universal_iff
#print axioms QldpcHook.colour_schedule
#print axioms QldpcHook.square_nonneg
#print axioms QldpcHook.total_nonneg
#print axioms QldpcHook.checks_balanced
#print axioms QldpcHook.saturated_balanced
#print axioms QldpcHook.no_paired_schedule_odd
#print axioms QldpcHook.lp_exact_depth
#print axioms QldpcHook.lp_label_suffices
#print axioms QldpcHook.block_order_depth
#print axioms QldpcHook.block_order_exact
#print axioms QldpcHook.two_block_exact_depth
#print axioms QldpcHook.bicycle_exact_depth
#print axioms QldpcHook.gross_depth
#print axioms QldpcHook.collision_depth_six
