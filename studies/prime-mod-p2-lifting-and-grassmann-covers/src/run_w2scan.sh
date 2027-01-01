#!/usr/bin/env bash
# Weight-2 p1 scan (all 120 weight-2 p1, all p2) for the open cells, two chunks of 60 p1 each.
set -euo pipefail
cd "$(dirname "$0")/.."
run() { timeout 120 ./grcover "data/seeds/$1.fac" pairscan "$2" 2 "$3" 60 110 | sed "s/^/$1 m$2: /"; }
{ run path47 2 0; run path47 2 60; run atgl 3 0; } > logs/w2scan_a.log 2>&1 &
{ run atgl 3 60; run c3 1 0; run c3 1 60; } > logs/w2scan_b.log 2>&1 &
wait
cat logs/w2scan_a.log logs/w2scan_b.log
