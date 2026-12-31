#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
mkdir -p .build/arithmetic
cp Arithmetic.lean .build/arithmetic/
cd .build/arithmetic
lean --version
sha256sum Arithmetic.lean
lean -j2 -o Arithmetic.olean Arithmetic.lean
LEAN_PATH=. leanchecker --fresh -v Arithmetic
echo 'Arithmetic leanchecker --fresh RC=0'
