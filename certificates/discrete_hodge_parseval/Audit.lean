import Lean
import HodgeParseval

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
    unless (`HodgeParseval).isPrefixOf moduleName do continue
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

#print axioms HodgeParseval.parseval
#print axioms HodgeParseval.parseval_curl
#print axioms HodgeParseval.kernel_characterization
#print axioms HodgeParseval.split_pythagoras
#print axioms HodgeParseval.curl_energy_is_distance
#print axioms HodgeParseval.square_three_curl
#print axioms HodgeParseval.zero_work_channels
#print axioms HodgeParseval.wsplit_unique
#print axioms HodgeParseval.mixThenNormalize_balanced
#print axioms HodgeParseval.step_rate
#print axioms HodgeParseval.worst_case_iff
#print axioms HodgeParseval.nonexpansive_iff
#print axioms HodgeParseval.runaway_grows
#print axioms HodgeParseval.symmetric_rule_blind_normalized
#print axioms HodgeParseval.skewRule_separates
