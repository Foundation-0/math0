#!/usr/bin/env bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2 LEAN_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")/.."
python3 -I -B src/emit.py
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cp lean/{Frontier.lean,lakefile.toml,lake-manifest.json,lean-toolchain} "$tmp"
cd "$tmp"
lean --version | grep 'version 4.37.1,'
lake build --wfail 2>&1 | tee build.txt
echo 'lake build --wfail RC=0'
if grep -E 'sorryAx|ofReduceBool|warning:' build.txt; then exit 1; fi
lake env "$HOME/.local/bin/leanchecker" --fresh Frontier
echo 'lake env leanchecker --fresh Frontier RC=0'
