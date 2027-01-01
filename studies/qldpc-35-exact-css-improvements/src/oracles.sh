#!/usr/bin/env bash
# Every pass reads the concrete supports afresh. No cached search states.
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2 LEAN_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
codes=(data/codes/*.json)
count=${#codes[@]}
if (( $# == 0 )); then set -- exhaust join; fi
for program in "$@"; do
    case "$program" in exhaust|join) ;; *) exit 2;; esac
    for args in '-I -B' '-I -O -B' '-I -B -W error'; do
      read -ra opts <<< "$args"
      python3 "${opts[@]}" "src/$program.py" > "$tmp/out"
      cmp "results/$program.jsonl" "$tmp/out"
      test "$(wc -l < "$tmp/out")" -eq "$count"
      printf 'python3 %s src/%s.py RC=0 %d codes, %d sectors, identical output\n' "$args" "$program" "$count" "$((2*count))"
    done
  done
