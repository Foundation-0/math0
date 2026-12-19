#!/usr/bin/env bash
# Compile the four Lean files against the Mathlib pinned in ../../lean-env and
# print their axiom reports. Set LEAN_PATH_OVERRIDE to reuse another build of
# the same Mathlib revision.
set -euo pipefail
cd "$(dirname "$0")"
if grep -nE '\b(sorry|admit)\b|^[[:space:]]*axiom ' ./*.lean; then
    echo "proof hole or custom axiom" >&2
    exit 1
fi
export LEAN_PATH="${LEAN_PATH_OVERRIDE:-$(cd ../../lean-env && lake env printenv LEAN_PATH)}"
for file in ThreeBlocks Center Blocks Multiplicity; do
    echo "== $file.lean"
    lean +leanprover/lean4:v4.36.0 -DwarningAsError=true "$file.lean"
done
