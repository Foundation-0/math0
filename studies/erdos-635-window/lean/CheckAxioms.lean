import Lean
import Erdos635Window

/-!
Prints the axioms of every theorem in the four `Erdos635Window` modules and fails unless each
list is contained in `[propext, Classical.choice, Quot.sound]`.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  let mut stated : Nat := 0
  for m in [`Erdos635Window.Basic, `Erdos635Window.Upper, `Erdos635Window.Lower,
      `Erdos635Window.Main] do
    let some idx := env.getModuleIdx? m | throwError "missing module {m}"
    for n in env.header.moduleData[idx.toNat]!.constNames do
      if let some (.thmInfo _) := env.find? n then
        let deps := (← collectAxioms n).toList
        unless deps.all allowed.contains do throwError "unexpected axioms in {n}: {deps}"
        count := count + 1
        unless n.isInternal || (n.toString.splitOn ".eq_").length > 1 do
          logInfo m!"{n} {deps}"
          stated := stated + 1
  if stated = 0 then throwError "incomplete scan"
  logInfo m!"{stated} stated theorems ({count} theorem declarations including auxiliary ones) checked"

#print axioms Erdos635Window.exact_window
#print axioms Erdos635Window.boundary_exact
#print axioms Erdos635Window.boundary_drop
#print axioms Erdos635Window.boundary_iff
#print axioms Erdos635Window.upper_six
#print axioms Erdos635Window.t8_N40
