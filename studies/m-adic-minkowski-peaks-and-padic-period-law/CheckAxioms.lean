import Lean
import MinkowskiPeaks
import PadicPeriodLaw

open Lean in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for modName in [`MinkowskiPeaks, `PadicPeriodLaw] do
    let some idx := env.getModuleIdx? modName | throwError "missing module {modName}"
    for n in env.header.moduleData[idx.toNat]!.constNames do
      if let some (.thmInfo _) := env.find? n then
        let deps := (← collectAxioms n).toList
        logInfo m!"{n} {deps}"
        for d in deps do
          unless allowed.contains d do throwError "unexpected dependency {d} in {n}"
        count := count + 1
  if count = 0 then throwError "incomplete scan"
  logInfo m!"{count} theorem declarations checked"
