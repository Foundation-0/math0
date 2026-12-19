#!/usr/bin/env bash
# Compile Erdos835.lean with warnings as errors against the shared Mathlib pin.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="${LEAN_PATH_OVERRIDE:-$(cd ../../lean-env && lake env printenv LEAN_PATH)}"
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true Erdos835.lean
