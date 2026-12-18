#!/usr/bin/env bash
# Re-run every machine check of this package. Needs elan (the toolchain is pinned by
# lean-toolchain) and python3. No Mathlib, no network beyond the toolchain download.
#
#   scripts/check.sh            all checks
#   scripts/check.sh --quick    skip the from-scratch kernel replay
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1

quick=0
[ "${1:-}" = "--quick" ] && quick=1

step() { printf '\n=== %s\n' "$*"; }
fail() { printf 'FAILED: %s\n' "$*" >&2; exit 1; }

step "1/6  lake build (Challenge, Solution, Erdos1082)"
lake build

step "2/6  source hygiene"
proofs=(Solution.lean Erdos1082.lean Erdos1082/Defs.lean Erdos1082/Internal/*.lean)
if grep -nE '(^|[^`A-Za-z_.])(sorry|admit|native_decide|implemented_by|extern|ofReduceBool)([^`A-Za-z_]|$)' \
     "${proofs[@]}"; then
  fail "escape hatch found in proof sources"
fi
if grep -nE '^[[:space:]]*(private |protected |public )?(axiom|opaque|unsafe)[[:space:]]' \
     "${proofs[@]}" Challenge.lean; then
  fail "axiom / opaque / unsafe declaration found"
fi
if grep -nE '^[[:space:]]*set_option[[:space:]]' Challenge.lean Solution.lean Erdos1082/Defs.lean; then
  fail "set_option is not allowed in Challenge.lean, Solution.lean or Defs.lean"
fi
if grep -nE '^[[:space:]]*import ' Challenge.lean; then
  fail "Challenge.lean must not import anything"
fi
for f in Challenge.lean "${proofs[@]}"; do
  first=$(awk 'BEGIN { c = 0 }
    { if (c == 0 && $0 ~ /^\/-/) c = 1
      if (c == 1) { if ($0 ~ /-\/[[:space:]]*$/) c = 0; next }
      if ($0 ~ /^[[:space:]]*$/ || $0 ~ /^--/) next
      print; exit }' "$f")
  [ "$first" = "module" ] || fail "$f does not begin with the module header"
done
echo "hygiene passed: ${#proofs[@]} proof files + Challenge.lean, every file a module"

step "3/6  Challenge / Defs identity and comparator name parity"
n=$(grep -n '^end Erdos1082$' Erdos1082/Defs.lean | tail -1 | cut -d: -f1)
[ -n "$n" ] || fail "cannot locate the end of Erdos1082/Defs.lean"
n=$((n - 1))
cmp <(head -n "$n" Erdos1082/Defs.lean) <(head -n "$n" Challenge.lean) \
  || fail "the definition block of Challenge.lean differs from Erdos1082/Defs.lean"
if tail -n +"$((n + 1))" Challenge.lean \
     | grep -nE '^[[:space:]]*(def|abbrev|structure|class|instance|inductive|notation|macro|syntax|attribute)[[:space:]]'; then
  fail "Challenge.lean declares something other than theorems after the shared definitions"
fi
python3 -I -B - << 'PY'
import json, re, sys
names = json.load(open("comparator.json", encoding="utf-8"))["theorem_names"]
def qualified(path):
    out, ns = [], []
    for line in open(path, encoding="utf-8"):
        m = re.match(r"namespace (\S+)", line)
        if m:
            ns.append(m.group(1))
        elif re.match(r"end (\S+)", line):
            ns.pop()
        m = re.match(r"theorem ([A-Za-z0-9_']+)", line)
        if m:
            out.append(".".join(ns + [m.group(1)]))
    return out
c, s = qualified("Challenge.lean"), qualified("Solution.lean")
if c != names or s != names:
    sys.exit("theorem lists of Challenge.lean, Solution.lean and comparator.json differ")
meta = open("formalization.yaml", encoding="utf-8").read()
declared = re.findall(r'declaration: "([^"]+)"', meta)
aligned = re.findall(r'lean: "([^"]+)"', meta)
if declared != names or aligned != names:
    sys.exit("formalization.yaml main_results / alignment differ from comparator.json")
print(f"{len(names)} theorems aligned across Challenge.lean, Solution.lean, comparator.json and formalization.yaml")
PY

step "4/6  axiom audit of every exported theorem"
lake env lean --stdin << 'EOF'
import Solution
import Lean
open Lean in
#eval show MetaM Unit from do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile "comparator.json"))
  let names ← IO.ofExcept (json.getObjValAs? (Array String) "theorem_names")
  let allowed ← IO.ofExcept (json.getObjValAs? (Array String) "permitted_axioms")
  for s in names do
    let axs ← collectAxioms s.toName
    for a in axs do
      unless allowed.contains a.toString do
        throwError s!"{s} uses disallowed axiom {a}"
    IO.println s!"{s}: {axs}"
EOF

if [ "$quick" = 1 ]; then
  step "5/6  kernel replay skipped (--quick)"
else
  step "5/6  independent kernel replay (leanchecker --fresh)"
  for mod in Challenge Solution Erdos1082; do
    lake env leanchecker --fresh "$mod"
    echo "$mod replayed"
  done
fi

step "6/6  exact-arithmetic oracles in three interpreter modes"
(
  cd verification
  for opts in "-I -B" "-I -B -O" "-I -B -W error"; do
    for oracle in rational integer; do
      # shellcheck disable=SC2086
      python3 $opts "$oracle.py" | cmp - expected.log
    done
    # shellcheck disable=SC2086
    python3 $opts controls.py
    echo "PASS python3 $opts"
  done
)
if find . -name __pycache__ -o -name '*.pyc' | grep -v '/.lake/' | grep -q .; then
  fail "bytecode cache found"
fi
echo
echo "ALL CHECKS PASSED"
