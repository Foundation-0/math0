#!/usr/bin/env bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=4 LEAN_NUM_THREADS=3 PYTHONDONTWRITEBYTECODE=1
export ELAN_TOOLCHAIN=leanprover/lean4:v4.37.1
unset LEAN_PATH LEAN_SRC_PATH
cd "$(dirname "$0")"
# Build only the shipped sources, in a clean directory on every run.
stage=$(mktemp -d)
trap 'rm -rf -- "$stage"' EXIT
cp CubeGlue.lean lakefile.toml lake-manifest.json lean-toolchain "$stage/"
cd "$stage"
lean --version
test "$(grep -E '^[[:space:]]*import' CubeGlue.lean)" = 'import Init'
if grep -nEw 'sorry|axiom|admit|unsafe|implemented_by|extern|native_decide' CubeGlue.lean; then
    exit 1
fi
lake build --wfail
# All named statements in this module have their own top-level theorem line.
sed -nE 's/^theorem ([[:alnum:]_]+) .*/CubeGlue.\1/p' CubeGlue.lean > names
count=$(wc -l < names)
test "$count" -gt 0
test "$count" -eq "$(grep -Ewc 'theorem|lemma' CubeGlue.lean)"
test "$count" -eq "$(sort -u names | wc -l)"
{
    echo 'import CubeGlue'
    sed 's/^/#print axioms /' names
} > Audit.lean
sed "s/.*/'&' does not depend on any axioms/" names > expected
lake env lean -DwarningAsError=true Audit.lean | tee actual
diff -u expected actual
printf '%d of %d theorems have no axioms\n' "$count" "$count"
lake env "$HOME/.local/bin/leanchecker" --fresh -v CubeGlue
printf 'Fresh replay passed.\n'
