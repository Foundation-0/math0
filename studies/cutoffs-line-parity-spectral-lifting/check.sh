#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LEAN_NUM_THREADS=2
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for mode in '-I -B' '-I -O -B' '-I -B -W error'; do
    python3 $mode verify_bedrock.py > "$tmp/out" 2> "$tmp/err" || { cat "$tmp/err"; exit 1; }
    test ! -s "$tmp/err" || { cat "$tmp/err"; exit 1; }
    cmp receipt.json "$tmp/out"
    printf '%s  %s\n' "$(sha256sum < "$tmp/out" | cut -d' ' -f1)" "$mode"
done
