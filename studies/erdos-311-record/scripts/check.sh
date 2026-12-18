#!/usr/bin/env bash
# Re-run every machine check of this package. Needs elan (the toolchain is pinned by
# lean-toolchain), network access for `lake exe cache get` on a fresh clone, and python3.
#
#   scripts/check.sh           all checks
#   scripts/check.sh --quick   skip the from-scratch kernel replay of Mathlib and the package
set -euo pipefail
cd "$(dirname "$0")/.."

quick=0
[ "${1:-}" = "--quick" ] && quick=1

step() { printf '\n=== %s\n' "$*"; }
fail() { printf 'FAILED: %s\n' "$*" >&2; exit 1; }

step "1/8  Mathlib cache and lake build (Challenge, Solution, Erdos311)"
lake exe cache get
lake build

step "2/8  source hygiene"
proofs=(Solution.lean Erdos311.lean Erdos311/*.lean)
if grep -nE '(^|[^`A-Za-z_.])(sorry|admit|native_decide|implemented_by|extern|ofReduceBool)([^`A-Za-z_]|$)' \
     "${proofs[@]}"; then
  fail "escape hatch in proof sources"
fi
if grep -nE '^[[:space:]]*(private |protected )?(axiom|opaque|unsafe)[[:space:]]' \
     "${proofs[@]}" Challenge.lean; then
  fail "axiom, opaque or unsafe declaration"
fi
if grep -nE '^[[:space:]]*set_option[[:space:]]' Challenge.lean Solution.lean Erdos311/Defs.lean; then
  fail "set_option in Challenge.lean, Solution.lean or Erdos311/Defs.lean"
fi
echo "no sorry, admit, native_decide, axiom, opaque or unsafe in ${#proofs[@]} proof files"

step "3/8  Challenge.lean = Erdos311/Defs.lean + target statements"
n=$(wc -c < Erdos311/Defs.lean)
cmp <(head -c "$n" Challenge.lean) Erdos311/Defs.lean \
  || fail "Challenge.lean does not begin with Erdos311/Defs.lean verbatim"
if tail -c +"$((n + 1))" Challenge.lean | grep -nE '^[[:space:]]*(noncomputable )?(def|abbrev|structure|inductive|class|instance|axiom)[[:space:]]'; then
  fail "Challenge.lean declares something other than theorems after the definitions"
fi
python3 -I -B - << 'PY'
import json, re, sys
names = json.load(open("comparator.json", encoding="utf-8"))["theorem_names"]
text = open("Challenge.lean", encoding="utf-8").read()
ns, found = None, []
for line in text.splitlines():
    m = re.match(r"namespace (\S+)", line)
    if m: ns = m.group(1)
    if re.match(r"end \S+", line): ns = None
    m = re.match(r"theorem (\S+)", line)
    if m: found.append(f"{ns}.{m.group(1)}")
if found != names:
    sys.exit(f"Challenge theorems {found} differ from comparator.json {names}")
if text.count(":= by sorry\n") != len(names) or text.count("sorry") != len(names):
    sys.exit("every Challenge theorem, and nothing else, must end in ':= by sorry'")
print(f"{len(names)} Challenge theorems match comparator.json in order, each ':= by sorry'")
PY

step "4/8  axiom audit of all 72 theorems"
{ echo "import Solution"; sed 's/^/#print axioms /' scripts/theorems.txt; } \
  | lake env lean --stdin | tee /tmp/erdos311_axioms.$$
python3 -I -B - /tmp/erdos311_axioms.$$ << 'PY'
import re, sys
ok = {"propext", "Classical.choice", "Quot.sound"}
lines = [l for l in open(sys.argv[1], encoding="utf-8").read().splitlines() if l.strip()]
count = 0
for l in lines:
    m = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", l)
    if m:
        extra = {a.strip() for a in m.group(2).split(",")} - ok
        if extra: sys.exit(f"forbidden axioms {extra} on {m.group(1)}")
    elif not re.match(r"^'[^']+' does not depend on any axioms$", l):
        sys.exit(f"unexpected output: {l}")
    count += 1
if count != 72: sys.exit(f"expected 72 axiom records, saw {count}")
print("72/72 theorems within [propext, Classical.choice, Quot.sound]")
PY
rm -f /tmp/erdos311_axioms.$$

step "5/8  kernel parity of Challenge and Solution"
lake env lean --stdin << 'LEAN'
import Lean
open Lean

/-! Kernel-level comparison of `Challenge` and `Solution`, run by this script on standard
input. For every name in `comparator.json` it requires equal
universe parameters and equal elaborated types, the same set of local constants reachable
from the type, and identical kinds, types and values for each of those constants. Constants
from Mathlib and its dependencies come from the same compiled files in both environments and
are not compared. It also checks the axioms of every local declaration in `Solution`. -/

def localRoots : List Name := [`Erdos311, `Challenge, `Solution]

def isLocal (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => localRoots.contains (env.header.moduleNames[idx.toNat]!.getRoot)
  | none => true

partial def reach (env : Environment) (e : Expr) (acc : NameSet) : NameSet := Id.run do
  let mut acc := acc
  for c in e.getUsedConstants do
    if acc.contains c || !isLocal env c then continue
    acc := acc.insert c
    match env.find? c with
    | some ci =>
      acc := reach env ci.type acc
      match ci with
      | .defnInfo d => acc := reach env d.value acc
      | .inductInfo i =>
        for ctor in i.ctors do
          if let some cc := env.find? ctor then
            acc := reach env cc.type (acc.insert ctor)
      | _ => pure ()
    | none => pure ()
  return acc

def kind : ConstantInfo → String
  | .defnInfo _ => "def" | .thmInfo _ => "theorem" | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque" | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor" | .quotInfo _ => "quot"

def mismatch (a b : ConstantInfo) : Option String :=
  if kind a != kind b then some s!"kind ({kind a} vs {kind b})"
  else if a.levelParams != b.levelParams then some "universe parameters"
  else if a.type != b.type then some "type"
  else match a, b with
    | .defnInfo x, .defnInfo y => if x.value != y.value then some "value" else none
    | .inductInfo x, .inductInfo y =>
      if x.ctors != y.ctors || x.numParams != y.numParams || x.numIndices != y.numIndices then
        some "inductive signature"
      else none
    | .axiomInfo _, .axiomInfo _ => some "is an axiom"
    | .opaqueInfo _, .opaqueInfo _ => some "is opaque"
    | _, _ => none

instance : MonadEnv (StateM Environment) where
  getEnv := get
  modifyEnv f := modify f

def axiomsOf (env : Environment) (n : Name) : List String :=
  ((collectAxioms n : StateM Environment (Array Name)).run' env).toList.map toString

#eval show IO Unit from do
  let cfg ← IO.ofExcept (Json.parse (← IO.FS.readFile "comparator.json"))
  let names ← IO.ofExcept (cfg.getObjValAs? (Array String) "theorem_names")
  let permitted ← IO.ofExcept (cfg.getObjValAs? (Array String) "permitted_axioms")
  let chalMod ← IO.ofExcept (cfg.getObjValAs? String "challenge_module")
  let solMod ← IO.ofExcept (cfg.getObjValAs? String "solution_module")
  initSearchPath (← findSysroot)
  let envC ← importModules #[{ module := chalMod.toName }] {} (loadExts := false)
  let envS ← importModules #[{ module := solMod.toName }] {} (loadExts := false)
  let mut seen : NameSet := {}
  for s in names do
    let n := s.toName
    let some ciC := envC.find? n | throw <| IO.userError s!"missing {n} in {chalMod}"
    let some ciS := envS.find? n | throw <| IO.userError s!"missing {n} in {solMod}"
    unless kind ciS == "theorem" do
      throw <| IO.userError s!"{n} is not a theorem in {solMod}"
    if ciC.levelParams != ciS.levelParams then
      throw <| IO.userError s!"universe parameters differ for {n}"
    if ciC.type != ciS.type then
      throw <| IO.userError s!"elaborated type differs for {n}"
    let depsC := reach envC ciC.type {}
    let depsS := reach envS ciS.type {}
    for x in depsC do
      unless depsS.contains x do
        throw <| IO.userError s!"{x} used only in {chalMod} for {n}"
    for x in depsS do
      unless depsC.contains x do
        throw <| IO.userError s!"{x} used only in {solMod} for {n}"
      seen := seen.insert x
      if let (some a, some b) := (envC.find? x, envS.find? x) then
        if let some what := mismatch a b then
          throw <| IO.userError s!"{x}: {what} differs between {chalMod} and {solMod}"
    for a in axiomsOf envS n do
      unless permitted.contains a do
        throw <| IO.userError s!"forbidden axiom {a} on {n} in {solMod}"
  let mut total := 0
  let mut offenders : Array Name := #[]
  for (n, _) in envS.constants.toList do
    let some idx := envS.getModuleIdxFor? n | continue
    unless (envS.header.moduleNames[idx.toNat]!.getRoot) == `Erdos311 do continue
    total := total + 1
    for a in axiomsOf envS n do
      unless permitted.contains a do offenders := offenders.push n
  unless offenders.isEmpty do
    throw <| IO.userError s!"declarations with forbidden axioms: {offenders.toList.take 10}"
  IO.println s!"PARITY PASS: {names.size} statements and {seen.size} local dependencies identical in {chalMod} and {solMod}"
  IO.println s!"AXIOMS PASS: all {total} declarations in Erdos311.* within {permitted.toList}"
LEAN

if [ "$quick" = 1 ]; then
  step "6/8  kernel replay skipped (--quick)"
else
  step "6/8  leanchecker --fresh on Solution and Challenge (replays Mathlib too)"
  lake env leanchecker --fresh Solution
  lake env leanchecker --fresh Challenge
  echo "replayed"
fi

step "7/8  exact-arithmetic checkers (each runs both oracles in -I -B, -I -O -B, -I -B -W error)"
export PYTHONDONTWRITEBYTECODE=1
(cd verification/record && timeout -k 5 600 python3 -I -B -W error verify.py)
(cd verification/dual && timeout -k 5 300 python3 -I -B -W error verify_dual.py)
if find verification -name '__pycache__' -o -name '*.pyc' | grep -q .; then
  fail "bytecode cache in verification/"
fi

step "8/8  SHA256SUMS"
sha256sum --quiet -c SHA256SUMS
echo "all $(wc -l < SHA256SUMS) files match"

printf '\nALL CHECKS PASSED\n'
