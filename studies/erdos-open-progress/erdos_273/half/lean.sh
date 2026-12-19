#!/bin/bash
set -eu
here="$(cd "$(dirname "$0")" && pwd)"
export LEAN_PATH="${LEAN_PATH_OVERRIDE:-$(cd "$here/../../lean-env" && lake env printenv LEAN_PATH)}"
exec lean +leanprover/lean4:v4.36.0 "$here/${1:-Half.lean}"
