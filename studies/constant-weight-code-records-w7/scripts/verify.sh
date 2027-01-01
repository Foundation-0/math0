#!/usr/bin/env bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for verifier in masks coordinates; do
    for options in '-I -B' '-I -O -B' '-I -B -W error'; do
        read -ra flags <<< "$options"
        echo "$verifier $options"
        python3 "${flags[@]}" "scripts/$verifier.py" | tee "$tmp/output"
        diff -u data/distances.txt "$tmp/output"
    done
done
python3 -I -B -W error scripts/seal.py
python3 -I -B -W error scripts/reject.py
