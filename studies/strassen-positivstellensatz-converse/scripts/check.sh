#!/usr/bin/env bash
# Re-run every machine check for studies/strassen-positivstellensatz-converse.
# Needs: elan (pinned by lean-toolchain to v4.36.0), python3, and a C11 compiler (cc).
# No network access beyond the toolchain download, no Mathlib, no external Lean packages.
#
#   scripts/check.sh                all checks
#   scripts/check.sh --quick        skip the from-scratch kernel replay
#   LAKE_SERIAL=1 scripts/check.sh  build Lean modules sequentially on memory-constrained hosts
set -euo pipefail
cd "$(dirname "$0")/.."

quick=0
[ "${1:-}" = "--quick" ] && quick=1

step() { printf '\n=== %s\n' "$*"; }
fail() { printf 'FAILED: %s\n' "$*" >&2; exit 1; }

step "1/6  lake build (Challenge, Solution, all proof modules)"
if [ "${LAKE_SERIAL:-0}" = "1" ]; then
  for mod in \
    StrassenPositivstellensatz.Defs \
    StrassenPositivstellensatz.RatQ \
    StrassenPositivstellensatz.FarkasStrong \
    StrassenPositivstellensatz.StrassenConverse \
    StrassenPositivstellensatz.SumOrGapStrassenBraid \
    StrassenPositivstellensatz.Bridge \
    StrassenPositivstellensatz \
    Challenge \
    Solution; do
    lake build "$mod"
  done
else
  lake build
fi

step "2/6  source hygiene"
proofs=(Solution.lean StrassenPositivstellensatz.lean StrassenPositivstellensatz/*.lean)
# Escape hatches must not occur in proof sources (mentions inside `backticks` are prose).
if grep -nE '(^|[^`A-Za-z_.])(sorry|native_decide|implemented_by|extern|ofReduceBool)([^`A-Za-z_]|$)' \
     "${proofs[@]}"; then
  fail "escape hatch found in proof sources"
fi
if grep -nE '^[[:space:]]*(private |protected |public )?(axiom|opaque|unsafe|set_option)[[:space:]]' \
     "${proofs[@]}" Challenge.lean; then
  fail "axiom / opaque / unsafe / set_option declaration found"
fi
if grep -nE '^[[:space:]]*import ' Challenge.lean; then
  fail "Challenge.lean must not import anything (it is the self-contained specification)"
fi
# Every Lean source must begin with the `module` header (ordinary comments may precede it).
for f in Challenge.lean "${proofs[@]}"; do
  first=$(awk 'BEGIN { c = 0 }
    { if (c == 0 && $0 ~ /^\/-/) c = 1
      if (c == 1) { if ($0 ~ /-\/[[:space:]]*$/) c = 0; next }
      if ($0 ~ /^[[:space:]]*$/ || $0 ~ /^--/) next
      print; exit }' "$f")
  [ "$first" = "module" ] || fail "$f does not begin with the module header"
done
echo "no sorry, native_decide, axiom, opaque, unsafe or set_option in ${#proofs[@]} proof files; every Lean file is a module"

step "3/6  Challenge.lean: review surface, Defs.lean identity, and dynamic theorem parity"
lines=$(wc -l < Challenge.lean | tr -d ' ')
bytes=$(wc -c < Challenge.lean | tr -d ' ')
[ "$lines" -le 300 ] || fail "Challenge.lean has $lines lines; review-surface target is <= 300"
[ "$bytes" -le 32768 ] || fail "Challenge.lean has $bytes bytes; review-surface target is <= 32 KiB"
n=$(grep -n '^end StrassenConverse$' StrassenPositivstellensatz/Defs.lean | head -1 | cut -d: -f1)
[ -n "$n" ] || fail "cannot locate the end of the definitions in StrassenPositivstellensatz/Defs.lean"
n=$((n - 1))
cmp <(head -n "$n" StrassenPositivstellensatz/Defs.lean) <(head -n "$n" Challenge.lean) \
  || fail "the definition block of Challenge.lean differs from StrassenPositivstellensatz/Defs.lean"
if tail -n +"$((n + 1))" Challenge.lean \
     | grep -nE '^[[:space:]]*(def|abbrev|structure|class|instance|inductive|notation|macro|syntax|attribute)[[:space:]]'; then
  fail "Challenge.lean declares something other than theorems after the shared definitions"
fi
names() { grep -E '^theorem ' "$1" | sed -E 's/^theorem ([A-Za-z0-9_'"'"']+).*/\1/'; }
cfg=$(python3 -I -B -c 'import json; [print(n.split(".", 1)[1]) for n in json.load(open("comparator.json"))["theorem_names"]]')
expected_count=$(printf '%s\n' "$cfg" | wc -l | tr -d ' ')
[ "$(names Challenge.lean)" = "$cfg" ] || fail "Challenge.lean theorems and comparator.json theorem_names differ"
[ "$(names Solution.lean)" = "$cfg" ] || fail "Solution.lean theorems and comparator.json theorem_names differ"
[ "$(grep -c ':= by sorry$' Challenge.lean)" = "$expected_count" ] \
  || fail "every Challenge theorem must end in ':= by sorry'"
meta() { grep -oE "^ *(- )?$1: \"StrassenConverse\.[A-Za-z0-9_']+\"" formalization.yaml \
           | sed -E 's/.*StrassenConverse\.([^"]+)"/\1/'; }
[ "$(meta declaration)" = "$cfg" ] || fail "formalization.yaml main_results and comparator.json differ"
[ "$(meta lean)" = "$cfg" ] || fail "formalization.yaml alignment.statements and comparator.json differ"
python3 -I -B - << 'PY'
import json, re, sys

cfg = json.load(open("comparator.json", encoding="utf-8"))
expected = [name.split(".", 1)[1] for name in cfg["theorem_names"]]

def extract_sigs(path, end):
    text = open(path, encoding="utf-8").read()
    sigs = {}
    for m in re.finditer(r"(?ms)^theorem\s+([A-Za-z0-9_']+)(.*?)" + end, text):
        sigs[m.group(1)] = re.sub(r"\s+", " ", m.group(2)).strip()
    return sigs

c = extract_sigs("Challenge.lean", r":= by sorry$")
s = extract_sigs("Solution.lean", r":=\s*\n\s+StrassenBridge\.")
if list(c.keys()) != expected or list(s.keys()) != expected:
    print(f"Signature extraction count/order mismatch: expected {len(expected)}, "
          f"Challenge={len(c)}, Solution={len(s)}", file=sys.stderr)
    sys.exit(1)
if c != s:
    for k in expected:
        if c.get(k) != s.get(k):
            print(f"Signature mismatch on {k}:\n  Challenge: {c.get(k)}\n  Solution : {s.get(k)}", file=sys.stderr)
    sys.exit(1)
print(f"Challenge.lean and Solution.lean match on all {len(c)} full theorem signatures")
PY
echo "Challenge.lean: $lines lines, $bytes bytes; $n definition lines identical to Defs.lean; $expected_count theorems aligned across all 4 files"

step "4/6  kernel statement parity, exported axiom audit, and constructive-core zero-Classical.choice check"
axiom_out=$(
  {
    echo "import Solution"
    for t in $cfg; do
      echo "#print axioms StrassenConverse.$t"
    done
  } | lake env lean --stdin
)
printf '%s\n' "$axiom_out"
python3 -I -B - "$axiom_out" << 'PY'
import json, re, sys

cfg = json.load(open("comparator.json", encoding="utf-8"))
expected_names = cfg["theorem_names"]
permitted = set(cfg["permitted_axioms"])
text = sys.argv[1]

records = []
for line in text.splitlines():
    if line.startswith("'"):
        records.append(line.strip())
    elif records and line.strip():
        records[-1] += " " + line.strip()
    elif line.strip():
        print(f"Unexpected #print axioms output: {line}", file=sys.stderr)
        sys.exit(1)

seen = []
for rec in records:
    m_none = re.match(r"^'([^']+)' does not depend on any axioms$", rec)
    if m_none:
        seen.append(m_none.group(1))
        continue
    m_dep = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", rec)
    if m_dep:
        name = m_dep.group(1)
        axs = [a.strip() for a in m_dep.group(2).split(",") if a.strip()]
        extra = set(axs) - permitted
        if extra:
            print(f"Forbidden axiom(s) {sorted(extra)} on {name}", file=sys.stderr)
            sys.exit(1)
        if name == "StrassenConverse.concrete_semirings_valid" and "Classical.choice" in axs:
            print(f"Unexpected Classical.choice on {name}: {axs}", file=sys.stderr)
            sys.exit(1)
        seen.append(name)
        continue
    print(f"Unparseable #print axioms output: {rec}", file=sys.stderr)
    sys.exit(1)

if seen != expected_names:
    print(f"Expected {len(expected_names)} axiom records matching comparator.json, saw {len(seen)}", file=sys.stderr)
    sys.exit(1)
print(f"Exported theorem axiom audit passed ({len(seen)}/{len(expected_names)} declarations strictly within {sorted(permitted)})")
PY

lake env lean --stdin << 'LEAN'
import Lean
open Lean

def isCore (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx =>
    let root := env.header.moduleNames[idx.toNat]!.getRoot
    root == `Init || root == `Std || root == `Lean
  | none => false

partial def reach (env : Environment) (e : Expr) (acc : NameSet) : NameSet := Id.run do
  let mut acc := acc
  for c in e.getUsedConstants do
    if acc.contains c || isCore env c then continue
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
    |>.mergeSort (· < ·)

def coreModules : List Name :=
  [`StrassenPositivstellensatz.RatQ,
   `StrassenPositivstellensatz.FarkasStrong,
   `StrassenPositivstellensatz.StrassenConverse,
   `StrassenPositivstellensatz.SumOrGapStrassenBraid]

def allLocalModules : List Name :=
  [`StrassenPositivstellensatz.Defs,
   `StrassenPositivstellensatz.RatQ,
   `StrassenPositivstellensatz.FarkasStrong,
   `StrassenPositivstellensatz.StrassenConverse,
   `StrassenPositivstellensatz.SumOrGapStrassenBraid,
   `StrassenPositivstellensatz.Bridge,
   `Solution]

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
    if ciC.levelParams != ciS.levelParams then
      throw <| IO.userError s!"levelParams differ for {n}"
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
    for a in axiomsOf envC n do
      unless permitted.contains a || a == "sorryAx" do
        throw <| IO.userError s!"forbidden axiom {a} on {n} in {chalMod}"
  let mut perMod : Std.HashMap Name Nat := {}
  let mut coreCount := 0
  let mut totalCount := 0
  let mut coreOffenders : Array Name := #[]
  let mut pkgOffenders : Array Name := #[]
  for (n, _) in envS.constants.toList do
    let some idx := envS.getModuleIdxFor? n | continue
    let modName := envS.header.moduleNames[idx.toNat]!
    unless allLocalModules.contains modName do continue
    perMod := perMod.insert modName (perMod.getD modName 0 + 1)
    totalCount := totalCount + 1
    let axs := axiomsOf envS n
    for a in axs do
      unless permitted.contains a do
        pkgOffenders := pkgOffenders.push n
    if coreModules.contains modName then
      coreCount := coreCount + 1
      for a in axs do
        unless a == "propext" || a == "Quot.sound" do
          coreOffenders := coreOffenders.push n
  for m in allLocalModules do
    if perMod.getD m 0 == 0 then
      throw <| IO.userError s!"local module {m} had 0 declarations in {solMod}"
  if !pkgOffenders.isEmpty then
    throw <| IO.userError s!"local declarations using forbidden axioms: {pkgOffenders.toList.take 10}"
  if !coreOffenders.isEmpty then
    throw <| IO.userError s!"constructive core declarations using Classical.choice or other axioms beyond [propext, Quot.sound]: {coreOffenders.toList.take 10}"
  IO.println s!"Kernel parity passed: {names.size} elaborated statements and {seen.size} local dependencies identical in {chalMod} and {solMod}."
  IO.println s!"Constructive core audit passed: all {coreCount} kernel declarations across {coreModules.length} core modules use strictly [propext, Quot.sound] (0 Classical.choice); all {totalCount} local declarations across {allLocalModules.length} modules strictly within {permitted.toList}."
LEAN

if [ "$quick" = 1 ]; then
  step "5/6  kernel replay skipped (--quick)"
else
  step "5/6  independent kernel replay of Solution and all its imports (leanchecker --fresh)"
  lake env leanchecker --fresh Solution
  echo "replayed"
fi

step "6/6  independent exact-rational Python (3-mode + 24 mutants) and ISO C11 (O3 + ASan/UBSan) verification"
export PYTHONHASHSEED=0
export PYTHONDONTWRITEBYTECODE=1
export TMPDIR="${TMPDIR:-/var/tmp}"
python3 -I -B strassen_pos_verify.py --check --verbose
python3 -I -O -B strassen_pos_verify.py --check --verbose
python3 -I -B -W error strassen_pos_verify.py --check --verbose
python3 -I -B strassen_pos_verify.py --check-c11-parity --verbose
python3 -I -B test_strassen_pos.py
python3 -I -O -B test_strassen_pos.py
python3 -I -B -W error test_strassen_pos.py
if command -v cc >/dev/null 2>&1; then
  tmp_dir=$(mktemp -d "${TMPDIR:-/var/tmp}/strassen-check.XXXXXX")
  trap 'rm -rf "$tmp_dir"' EXIT
  cc -std=c11 -O3 -Wall -Wextra -Werror -pedantic src/strassen_pos_cert.c -o "$tmp_dir/cert_o3"
  "$tmp_dir/cert_o3" > "$tmp_dir/cert_o3.json"
  cmp -s certificate.json "$tmp_dir/cert_o3.json" || fail "C11 -O3 output differs from certificate.json"
  cc -std=c11 -O1 -g -Wall -Wextra -Werror -pedantic -fsanitize=address,undefined -fno-omit-frame-pointer \
    src/strassen_pos_cert.c -o "$tmp_dir/cert_asan"
  "$tmp_dir/cert_asan" > "$tmp_dir/cert_asan.json"
  cmp -s certificate.json "$tmp_dir/cert_asan.json" || fail "C11 ASan/UBSan output differs from certificate.json"
  echo "Direct C11 -O3 and ASan/UBSan outputs match certificate.json byte-for-byte"
fi

printf '\nAll checks passed.\n'
