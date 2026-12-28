import Lean
import ROOT

open Lean

run_meta do
  let env ← getEnv
  let mut bad := 0
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless m.getRoot == `ROOT do continue
    let ax ← collectAxioms n
    let kind := if ci matches .thmInfo _ then "theorem" else
      if ci matches .axiomInfo _ then "axiom" else "other"
    if kind == "axiom" || ax.any (fun a => a != `propext && a != `Quot.sound) then
      bad := bad + 1
    IO.println <| Json.compress <| toJson (m.toString, n.toString, kind, ax.map (·.toString))
  if bad > 0 then throwError "axiom policy failed on {bad} constants"
