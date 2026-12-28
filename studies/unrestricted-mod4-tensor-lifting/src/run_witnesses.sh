#!/usr/bin/env bash
# For every (scheme, mode) cell with a feasible rank-2 subspace, rebuild the explicit witness E
# with the search tool and replay it with the independent Python checker.
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p results/witnesses
{ echo "f444: FEASIBLE mode 1 p1=16 p2=2184"; echo "c3: FEASIBLE mode 2 p1=0 p2=0"; echo "optf445: FEASIBLE mode 1 p1=0 p2=0"; grep -h FEASIBLE logs/scan_all.log logs/scan_pass2.log 2>/dev/null || true; } |
awk '!seen[$1 $4]++' | while read -r s _ _ m p1 p2; do
  s=${s%:}; p1=${p1#p1=}; p2=${p2#p2=}
  out=results/witnesses/${s}_mode${m}.txt
  if [ "$p1" = 0 ]; then
    timeout 120 ./lift "data/seeds/$s.fac" ub "$m" 2 0 1 | grep -E "E_hex|first" > "$out"
  else
    timeout 120 ./lift "data/seeds/$s.fac" wit "$m" "$p1" "$p2" > "$out"
  fi
  echo "== $s mode $m"; timeout 120 python3 -I -B src/verify_witness.py "data/seeds/$s.fac" "$out"
done
