#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PYTHONDONTWRITEBYTECODE=1
for mode in isolated optimized warnings; do
  case "$mode" in
    isolated) opts=(-I -B);;
    optimized) opts=(-I -B -O);;
    warnings) opts=(-I -B -W error);;
  esac
  for oracle in rational integer; do
    timeout -k 5 30 python3 "${opts[@]}" "$oracle.py" | timeout -k 5 35 cmp - expected.log
  done
  timeout -k 5 90 python3 "${opts[@]}" controls.py
  echo "PASS $mode"
done
echo "PASS R4 3/3, 166 negative controls per mode per oracle"
