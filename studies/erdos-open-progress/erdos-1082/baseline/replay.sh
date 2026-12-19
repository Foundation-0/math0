#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
for mode in isolated optimized warnings; do
    case "$mode" in
      isolated) opts=(-I -B);;
      optimized) opts=(-I -B -O);;
      warnings) opts=(-I -B -W error);;
    esac
    for item in hull/fraction_check:hull/tails hull/integer_check:hull/tails algebra/orbit_a:algebra/oracle_a algebra/orbit_b:algebra/oracle_b; do
        timeout -k 5 90 python3 "${opts[@]}" "${item%:*}.py" | cmp - "${item#*:}.log"
    done
    timeout -k 5 40 python3 "${opts[@]}" controls.py
    echo "PASS $mode"
done
timeout -k 5 960 bash pairs/replay.sh
echo "PASS R4 3/3, negative controls 96/96 per mode, both implementations"
