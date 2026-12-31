import Lean
import KrawtchoukZero

/-! The default audit requires the constructive axiom set. Setting
`KRAWTCHOUK_AUDIT_ALLOW_CHOICE=1` selects the broader three-axiom inventory. -/

open Lean Elab Command

elab "#audit_krawtchouk" : command => do
  let env ← getEnv
  let allowChoice := (← IO.getEnv "KRAWTCHOUK_AUDIT_ALLOW_CHOICE") == some "1"
  let allowed := [``propext, ``Quot.sound] ++ if allowChoice then [``Classical.choice] else []
  let mut constants : Nat := 0
  let mut declarations : Nat := 0
  let mut theorems : Nat := 0
  let mut choiceCount : Nat := 0
  let mut observed : NameSet := {}
  let mut bad : NameSet := {}
  for (name, info) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if (`KrawtchoukZero).isPrefixOf env.header.moduleNames[idx.toNat]! then
        constants := constants + 1
        let sourceTheorem := match info with
          | .thmInfo _ => ((privateToUserName? name).getD name).getPrefix == `KrawtchoukZero
          | _ => false
        if let .thmInfo _ := info then
          theorems := theorems + 1
        if sourceTheorem then
          declarations := declarations + 1
        let axioms ← collectAxioms name
        if sourceTheorem && axioms.contains ``Classical.choice then
          choiceCount := choiceCount + 1
        for axiomName in axioms do
          observed := observed.insert axiomName
          unless allowed.contains axiomName do
            bad := bad.insert axiomName
  if declarations != 101 then
    throwError "expected 101 source theorems, found {declarations}"
  logInfo m!"{declarations} source theorems, {theorems} theorem constants, {constants} package constants"
  logInfo m!"Observed axioms {observed.toList}. Source theorems using choice {choiceCount}."
  if bad.isEmpty then
    logInfo "AXIOM_AUDIT_OK"
  else
    throwError "AXIOM_AUDIT_FAILED: unexpected axioms {bad.toList}"

#audit_krawtchouk
