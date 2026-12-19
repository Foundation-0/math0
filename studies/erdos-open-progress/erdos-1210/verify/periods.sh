#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
mkdir -p logs
for mode in isolated optimized warnings; do
  case "$mode" in
    isolated) opts=(-I -B);;
    optimized) opts=(-I -O -B);;
    warnings) opts=(-I -B -W error);;
  esac
  timeout -k 5 90 python3 "${opts[@]}" periods_a.py > logs/periods.a
  timeout -k 5 90 python3 "${opts[@]}" periods_b.py > logs/periods.b
  cmp logs/periods.a logs/periods.b
  sha256sum -c logs/periods.sha256
  echo "PASS $mode, 30030 x 16 exact entries"
done
tail -16 logs/periods.a
