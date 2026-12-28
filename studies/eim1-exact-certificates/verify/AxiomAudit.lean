import Lean
import Eim1Cert
/-! Lists the axioms behind every theorem of the library, and fails if any is outside the two allowed.
Run from the `lean` folder with `lake env lean ../verify/AxiomAudit.lean`. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let ours (n : Name) : Bool := match env.getModuleIdxFor? n with
    | some i => (`Eim1Cert).isPrefixOf env.header.moduleNames[i.toNat]!
    | none => false
  let mut names : Array Name := #[]
  let mut others := 0
  let mut declared : Array Name := #[]
  let mut native : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if ours n then
      match ci with
      | .axiomInfo _ => declared := declared.push n
      | .thmInfo _ => if n.isInternalDetail then others := others + 1 else names := names.push n
      | _ => others := others + 1
      let used := ci.getUsedConstantsAsSet
      if used.toArray.any fun a => a == ``sorryAx || a == `Lean.ofReduceBool || a == `Lean.trustCompiler then native := native.push n
  names := names.qsort (·.toString < ·.toString)
  let mut groups : Std.HashMap String Nat := {}
  let mut bad : Array Name := #[]
  let mut lines := ""
  for n in names do
    let ax := (← liftCoreM (collectAxioms n)).qsort (·.toString < ·.toString)
    let s := toString ax.toList
    groups := groups.insert s (groups.getD s 0 + 1)
    if ax.any fun a => a != ``propext && a != ``Quot.sound then bad := bad.push n
    lines := lines ++ s!"{n}: {s}\n"
  -- definitions and generated lemmas as well
  for (n, ci) in env.constants.toList do
    if ours n then
      unless ci matches .axiomInfo _ do
        if (← liftCoreM (collectAxioms n)).any fun a => a != ``propext && a != ``Quot.sound then
          unless bad.contains n do bad := bad.push n
  IO.println s!"theorems: {names.size}"
  IO.println s!"definitions and generated declarations: {others}"
  for (s, k) in groups.toList.toArray.qsort (fun a b => a.1 < b.1) do IO.println s!"axioms {s}: {k} theorems"
  IO.println s!"axioms declared by the library: {declared.toList}"
  IO.println s!"uses of sorryAx or ofReduceBool: {native.toList}"
  IO.println s!"declarations that reach any other axiom: {bad.toList}"
  IO.println ""
  IO.print lines
  unless bad.isEmpty && declared.isEmpty && native.isEmpty do throwError "axiom audit failed"
