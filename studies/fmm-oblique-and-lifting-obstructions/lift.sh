#!/usr/bin/env bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2
cd "$(dirname "$0")"
out="$(mktemp -d "${TMPDIR:-.}/lift.XXXXXXXX")"
trap 'rm -rf "$out"' EXIT
out="$(cd "$out" && pwd)"
export TMPDIR="$out"
g++ -std=c++17 -O3 -Wall -Wextra -Werror src/lift.cpp -o "$out/lift"
"$out/lift" "$out" seeds/{atgl,c3,f244,f333,f344,f444,f445,fsym,m233,m234,m244,m333,m334,m344,m345,m444,m445,path47,optf444,optf445,optfsym}.fac > "$out/lift.tsv"
for f in results/lift.tsv results/lift_*.{coeff,rows}; do
    cmp "$f" "$out/${f##*/}"
done
python3 -I -B tests/lift.py "$out"
python3 -I -B src/lift_lean.py "$out" "$out/Lifting.lean"
cmp lean/Lifting.lean "$out/Lifting.lean"
