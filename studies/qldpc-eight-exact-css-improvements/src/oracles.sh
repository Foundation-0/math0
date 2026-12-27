#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2
tmp=$(mktemp -d .oracle.XXXXXXXX)
trap 'rm -rf -- "$tmp"' EXIT
for args in '-I -B' '-I -O -B' '-I -B -W error'; do
  read -ra opts <<< "$args"
  for method in exhaust join; do
    python3 "${opts[@]}" "src/$method.py" > "$tmp/out"
    cmp "results/$method.jsonl" "$tmp/out"
    test "$(wc -l < "$tmp/out")" -eq 8
    printf 'python3 %s src/%s.py RC=0 8 codes, 16 sectors, identical output\n' "$args" "$method"
  done
done
