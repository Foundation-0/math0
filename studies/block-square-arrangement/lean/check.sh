#!/usr/bin/env bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" LEAN_NUM_THREADS=1 OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=1
export ELAN_TOOLCHAIN=leanprover/lean4:v4.37.1
unset LEAN_PATH LEAN_SRC_PATH
cd "$(dirname "$0")"
stage=$(mktemp -d "${TMPDIR:-$PWD}/block-square.XXXXXXXX")
trap 'rm -rf -- "$stage"' EXIT
cp BlockSquare.lean lakefile.toml lake-manifest.json lean-toolchain "$stage/"
cd "$stage"
export TMPDIR="$stage"
test "$(cat lean-toolchain)" = "$ELAN_TOOLCHAIN"
lean --version | tee version
grep -q 'version 4\.37\.1,' version
test "$(grep -E '^[[:space:]]*import' BlockSquare.lean)" = 'import Init'
if grep -nEw 'axiom|sorry|unsafe|admit|implemented_by|extern|native_decide|sorryAx' BlockSquare.lean; then
  exit 1
fi
lake build --wfail
sed -nE 's/^theorem ([[:alnum:]_]+).*/BlockSquare.\1/p' BlockSquare.lean > names
count=$(wc -l < names)
test "$count" -eq 84
test "$count" -eq "$(grep -Ecw 'theorem|lemma' BlockSquare.lean)"
test "$count" -eq "$(sort -u names | wc -l)"
{
  echo 'import BlockSquare'
  sed 's/^/#print axioms /' names
} > Audit.lean
sed "s/.*/'&' does not depend on any axioms/" names > expected
export LEAN_PATH="$stage/.lake/build/lib/lean"
lean -j1 -M480 -DwarningAsError=true Audit.lean | tee actual
diff -u expected actual
printf '%s/%s named theorems without axioms\n' "$count" "$count"
"$HOME/.local/bin/leanchecker" --fresh -v BlockSquare
echo 'leanchecker --fresh returned 0'
