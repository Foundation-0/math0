#!/usr/bin/env bash
# Compile both Lean files with Lean 4.36.0 and the Mathlib pinned in ../../lean-env.
# Set LEAN_PATH_OVERRIDE to reuse an existing Mathlib v4.36.0 build.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="${LEAN_PATH_OVERRIDE:-$(cd ../../lean-env && lake env printenv LEAN_PATH)}"
if grep -nE '\b(sorry|admit)\b|^[[:space:]]*axiom ' Obstruction.lean Backward.lean; then
    echo "proof hole or custom axiom" >&2
    exit 1
fi
for f in Obstruction.lean Backward.lean; do
    echo "== $f =="
    lean +leanprover/lean4:v4.36.0 -DwarningAsError=true "$f"
    echo "exit=0"
done
