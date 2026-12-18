#!/usr/bin/env bash
# Compile each module with core Lean only, replay it in a fresh kernel and
# list the axioms used by every declaration it defines.
set -euo pipefail
cd -- "$(dirname -- "$0")"
toolchain=$(sed 's|.*:||' lean-toolchain)
if command -v elan >/dev/null; then
  run() { elan run "leanprover/lean4:$toolchain" "$@"; }
else
  run() { "$@"; }
fi
holes='sor''ry|admit|axiom|native_decide'  # split so this script does not match itself
if grep -nwE "$holes" ./*.lean; then
  echo 'forbidden token' >&2
  exit 1
fi
work=$(mktemp -d "${TMPDIR:-/tmp}/lean1160.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
export LEAN_PATH="$work"
run lean --version
modules=("$@")
[ "${#modules[@]}" -gt 0 ] || modules=(Finite Early Growth Wide Bridge)
for module in "${modules[@]}"; do
  if command -v elan >/dev/null; then
    timeout -k 5 600 elan run "leanprover/lean4:$toolchain" lean -o "$work/$module.olean" "$module.lean"
    timeout -k 5 600 elan run "leanprover/lean4:$toolchain" leanchecker --fresh "$module"
  else
    timeout -k 5 600 lean -o "$work/$module.olean" "$module.lean"
    timeout -k 5 600 leanchecker --fresh "$module"
  fi
  echo "leanchecker --fresh $module RC=0"
  cat > "$work/Axioms$module.lean" <<LEAN
import Lean
import $module
open Lean Elab Command
#eval show CommandElabM Unit from do
  let env ← getEnv
  let some idx := env.getModuleIdx? \`$module | throwError "module not loaded"
  let mut used : NameSet := {}
  let mut count : Nat := 0
  for name in env.header.moduleData[idx.toNat]!.constNames do
    unless name.isInternal do
      count := count + 1
      for ax in (← collectAxioms name) do
        used := used.insert ax
  let names := used.toList.map toString |>.toArray.qsort (· < ·)
  logInfo m!"$module: {count} declarations, axioms {names}"
  for ax in names do
    unless ax ∈ #["propext", "Classical.choice", "Quot.sound"] do
      throwError "nonstandard axiom {ax}"
LEAN
  run lean "$work/Axioms$module.lean" 2>&1 | sed "s|$work/||"
done
