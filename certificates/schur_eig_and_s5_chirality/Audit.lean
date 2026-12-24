import Lean
import ExactMatrix
import SchurEig
import S5Chirality

/-!
Fails unless every declaration of the three libraries uses only the standard axioms. The list is read
from the compiled files, so a new theorem cannot be missed.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut bad : Array MessageData := #[]
  let mut total : Nat := 0
  for root in [`ExactMatrix, `SchurEig, `S5Chirality] do
    let mut theorems : Nat := 0
    let mut declarations : Nat := 0
    for (moduleName, data) in env.header.moduleNames.zip env.header.moduleData do
      unless root.isPrefixOf moduleName do continue
      for name in data.constNames do
        let some info := env.find? name | throwError "missing {name}"
        declarations := declarations + 1
        if info matches .axiomInfo _ then bad := bad.push m!"{name} is a declared axiom"
        let extra := (← liftCoreM (collectAxioms name)).toList.filter (!allowed.contains ·)
        unless extra.isEmpty do bad := bad.push m!"{name} uses {extra}"
        if info matches .thmInfo _ then
          if !name.isInternalDetail && (← liftCoreM (findDeclarationRanges? name)).isSome then
            theorems := theorems + 1
    if theorems == 0 then throwError "no theorem found in {root}"
    total := total + theorems
    logInfo m!"{root}: {theorems} theorems, {declarations} declarations"
  unless bad.isEmpty do throwError MessageData.joinSep bad.toList "\n"
  logInfo m!"total: {total} theorems, axioms within {allowed}"

#print axioms ExactMatrix.det_mul
#print axioms SchurEig.schur_downdate_comm
#print axioms SchurEig.gains_eq_det_ratio
#print axioms SchurEig.gains_eq_batch_ratio
#print axioms SchurEig.Example.three_steps
#print axioms SchurEig.Nuisance.best_is_max
#print axioms SchurEig.Nuisance.max_variance_collapse
#print axioms SchurEig.Nuisance.reversal
#print axioms SchurEig.target_invariance
#print axioms SchurEig.sensor_invariance
#print axioms SchurEig.nuisance_invariance
#print axioms SchurEig.Nuisance.loss_eq
#print axioms SchurEig.Nuisance.underestimate_safe
#print axioms SchurEig.Nuisance.overestimate_collapse
#print axioms SchurEig.Minimax.first_minimax
#print axioms SchurEig.Minimax.second_minimax
#print axioms SchurEig.Minimax.third_six_times
#print axioms S5Chirality.frobenius_det
#print axioms S5Chirality.s5_dim_four_dichotomy
#print axioms S5Chirality.s5_hom_sl4_kills_a5
#print axioms S5Chirality.four_versus_five
#print axioms S5Chirality.stdRep_facts
