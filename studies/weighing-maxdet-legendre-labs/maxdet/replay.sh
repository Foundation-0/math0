#!/bin/sh
# Additional proof checks. The main fast witness verifier is independent.
set -eu
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1
tmp=$(mktemp -d ./proof.XXXXXXXX)
trap 'rm -f "$tmp/blocks.csv"; rmdir "$tmp"' EXIT
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
    echo "python3 $flags"
    python3 $flags regular45.py
    python3 $flags blocks.py > "$tmp/blocks.csv"
    cmp blocks.csv "$tmp/blocks.csv"
    echo "blocks.csv matches"
done
