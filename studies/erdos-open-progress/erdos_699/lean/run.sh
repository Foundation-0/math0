#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
file="$PWD"/Reduction.lean
cd "${MATHLIB_PROJECT:-../../lean-env}"
lake env lean "$file"
