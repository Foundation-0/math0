#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
mkdir -p logs/generator
cd logs/generator
for run in isolated optimized warnings; do
  case "$run" in
    isolated) opts=(-I -B);;
    optimized) opts=(-I -O -B);;
    warnings) opts=(-I -B -W error);;
  esac
  timeout -k 5 60 python3 "${opts[@]}" ../../../gap/simplex.py > "$run.txt"
  cmp gap.txt ../../../gap/gap.txt
  cmp isolated.txt "$run.txt"
  echo "PASS $run"
done
sha256sum gap.txt
