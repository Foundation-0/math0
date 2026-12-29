#!/bin/sh
set -eu
cd "$(dirname "$0")"/..
export CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
python -I -B verify_flag_turan_exact.py > "$dir/plain"
python -I -O -B verify_flag_turan_exact.py > "$dir/optimized"
python -I -B -W error verify_flag_turan_exact.py > "$dir/strict"
cmp "$dir/plain" "$dir/optimized"
cmp "$dir/plain" "$dir/strict"
sha256sum "$dir/plain" "$dir/optimized" "$dir/strict"
if [ "${1:-}" = --save ]; then
    cp "$dir/plain" R4.txt
else
    cmp "$dir/plain" R4.txt
fi
printf '%s\n' 'R4 3/3 identical'
