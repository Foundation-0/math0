import Lean

open Lean Elab

def first (s : Syntax) := (s.getPos?.getD 0).byteIdx
def lastByte (s : Syntax) := (s.getTailPos?.getD 0).byteIdx

partial def findTheorem (s : Syntax) : Option Syntax :=
  if s.isOfKind `Lean.Parser.Command.theorem then some s
  else s.getArgs.findSome? findTheorem

partial def steps (s : Syntax) : Array (String × Nat × Nat) := Id.run do
  let mut r := #[]
  if s.isOfKind `Lean.Parser.Tactic.tacticSeq1Indented then
    for t in s[0].getArgs do
      if !t.isAtom && first t > 0 then r := r.push (t.getKind.toString, first t, lastByte t)
  if s.isOfKind `Lean.Parser.Term.structInstField || s.isOfKind `Lean.Parser.Term.matchAlt || s.isOfKind `Lean.Parser.Term.calcStep ||
     s.isOfKind `Lean.Parser.Tactic.calcStep then
    r := r.push (s.getKind.toString, first s, lastByte s)
  for t in s.getArgs do
    r := r ++ steps t
  return r

def references (cs : Command.State) (lo hi : Nat) : Array (Nat × Nat × String) := Id.run do
  let mut refs := #[]
  for tree in cs.infoState.trees do
    refs := tree.foldInfo (fun _ info acc => Id.run do
      let .ofTermInfo ti := info | return acc
      if !ti.stx.isIdent || first ti.stx < lo || lastByte ti.stx > hi then return acc
      let .const n _ := ti.expr.getAppFn | return acc
      let some (.thmInfo _) := cs.env.find? n | return acc
      return acc.push (first ti.stx, lastByte ti.stx, n.toString)) refs
  return refs

def reportErrors (ms : MessageLog) : IO (Array String) := do
  let mut errors := #[]
  for msg in ms.toList do
    if msg.severity == .error then errors := errors.push (← msg.toString)
  return errors

unsafe def main (args : List String) : IO Unit := do
  let [file, mod] := args | throw (IO.userError "expected file and module")
  initSearchPath (← findSysroot)
  Lean.enableInitializersExecution
  let text ← IO.FS.readFile file
  let ctx := Parser.mkInputContext text file
  let opts := ({} : Options).setBool `Elab.async false |>.setBool `autoImplicit (!mod.startsWith "Lubell")
  let (header, ps, ms) ← Parser.parseHeader ctx
  let (env, ms) ← processHeader header opts ms ctx (mainModule := mod.toName)
  if ms.hasErrors then throw (IO.userError (toString (← reportErrors ms)))
  let plan ← IO.FS.readFile "plan.json"
  let .ok json := Json.parse plan | throw (IO.userError "plan")
  let .ok edits := fromJson? (α := Array (Nat × Nat × Nat × String)) json | throw (IO.userError "edits")
  -- The eight table modules each contain just one kernel computation.
  -- They have already compiled. No hints or mutations apply to their single step.
  if mod.startsWith "Eim1Cert.ClockTable" || mod.startsWith "LubellRigidity.Parity.Part" then
    unless edits.isEmpty do throw (IO.userError "table mutation")
    let tree ← Parser.testParseModule env file text
    let some th := findTheorem tree | throw (IO.userError "missing table")
    let ns := if mod.startsWith "Eim1" then `Eim1.Clock else `LubellRigidity
    let start := lastByte th[3][0]
    let stop := lastByte th
    unless (String.Pos.Raw.extract text ⟨start⟩ ⟨stop⟩).trimAscii.toString == "by decide +kernel" do
      throw (IO.userError "unexpected table proof")
    IO.println <| Json.compress <| Json.mkObj [
      ("name", toJson (ns ++ th[1][0].getId).toString), ("start", toJson start),
      ("stop", toJson stop), ("decl", toJson (first th)), ("eqns", toJson false),
      ("refs", Json.arr #[]), ("steps", toJson (steps th[3]))]
    return
  let mut state : Frontend.State := { commandState := Command.mkState env ms opts, parserState := ps, cmdPos := ps.pos }
  repeat
    let before := state
    let (done, next) ← (Frontend.processCommand.run { inputCtx := ctx }).run before
    state := next
    if state.commandState.messages.hasErrors then
      throw (IO.userError (toString (← reportErrors state.commandState.messages)))
    if done then break
    let some th := findTheorem next.commands.back! | continue
    let rhs := th[3]
    let eqns := rhs.isOfKind `Lean.Parser.Command.declValEqns
    let start := if eqns then first rhs else lastByte rhs[0]
    let stop := lastByte th
    let name := before.commandState.scopes.head!.currNamespace ++ th[1][0].getId
    let refs := references next.commandState start stop
    let nodes := steps rhs
    for (key, a, b, replacement) in edits do
      if key != first th then continue
      unless start ≤ a && a < b && b ≤ stop do throw (IO.userError "bad splice")
      let broken := (String.Pos.Raw.extract text 0 ⟨a⟩) ++ replacement ++
        (String.Pos.Raw.extract text ⟨b⟩ text.rawEndPos)
      let inputCtx := Parser.mkInputContext broken file
      let t ← IO.monoNanosNow
      let (_, trial) ← (Frontend.processCommand.run { inputCtx }).run before
      let elapsed := (← IO.monoNanosNow) - t
      let errs ← reportErrors trial.commandState.messages
      IO.println <| Json.compress <| Json.mkObj [
        ("trial", toJson name.toString), ("at", toJson a), ("errors", toJson errs),
        ("elapsed_ns", toJson elapsed)]
      if !errs.isEmpty then break
    IO.println <| Json.compress <| Json.mkObj [
      ("name", toJson name.toString), ("start", toJson start), ("stop", toJson stop),
      ("decl", toJson (first th)), ("eqns", toJson eqns), ("refs", toJson refs),
      ("steps", toJson nodes)]
