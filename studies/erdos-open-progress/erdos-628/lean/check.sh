#!/usr/bin/env bash
# Compile Transfer.lean (core Lean only, no Mathlib) and replay it with
# leanchecker --fresh. Uses the toolchain named in lean-toolchain via elan.
set -euo pipefail
cd -- "$(dirname -- "$0")"
tc=$(<lean-toolchain)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
export LEAN_PATH="$work"
timeout -k 5 30 elan run "$tc" lean --version
timeout -k 5 120 elan run "$tc" lean -DwarningAsError=true -o "$work/Transfer.olean" Transfer.lean
timeout -k 5 300 elan run "$tc" leanchecker --fresh Transfer
echo 'leanchecker --fresh Transfer RC=0'
