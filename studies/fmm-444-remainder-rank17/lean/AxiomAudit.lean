import Lean
import TcoreRank
open Lean Elab Command

/-- Sweep every constant whose name lies in namespace `TcoreRank` and check that the only axioms
it depends on are `propext` and `Quot.sound`. Fails with an error otherwise. -/
elab "#audit_tcore" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Quot.sound]
  let mut n := 0
  let mut thms := 0
  let mut bad : Array (Name × Array Name) := #[]
  let mut used : NameSet := {}
  for (nm, ci) in env.constants.toList do
    unless (`TcoreRank).isPrefixOf nm do continue
    n := n + 1
    if ci matches .thmInfo _ then thms := thms + 1
    let axs ← liftCoreM <| collectAxioms nm
    for a in axs do used := used.insert a
    let off := axs.filter (fun a => !allowed.contains a)
    unless off.isEmpty do bad := bad.push (nm, off)
  if n == 0 then throwError "no constants found in namespace TcoreRank"
  unless bad.isEmpty do
    throwError m!"axiom audit FAILED for {bad.size} constants: {bad.toList}"
  logInfo m!"axiom audit OK: {n} constants ({thms} theorems) in TcoreRank; axioms used: {used.toList}"

#audit_tcore
#print axioms TcoreRank.summary
