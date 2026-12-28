import Lean
import LubellRigidity
import Eim1Cert

open Lean

run_meta do
  let env ← getEnv
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless m.getRoot == `LubellRigidity || m.getRoot == `Eim1Cert do continue
    if let .axiomInfo _ := ci then throwError "local axiom {n}"
    let ax ← collectAxioms n
    for a in ax do
      unless a == `propext || a == `Quot.sound do throwError "unexpected axiom {a} in {n}"
    let kind := if ci matches .thmInfo _ then "theorem" else "other"
    IO.println <| Json.compress <| toJson (m.toString, n.toString, kind, ax.map (·.toString))
