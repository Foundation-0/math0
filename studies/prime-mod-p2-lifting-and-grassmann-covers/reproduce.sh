#!/usr/bin/env bash
# Reproduce all results in this study from source.
set -euo pipefail
cd "$(dirname "$0")"

CPU_ONLY() { export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2 PYTHONDONTWRITEBYTECODE=1; }
CPU_ONLY

echo "== 1. Lean 4.37.1 build and axiom audit =="
cd lean
lake build --wfail
lake env lean PrimeModP2Lifting/Axioms.lean 2>&1 | grep 'depends on axioms'
cd ..

echo "== 2. Build the C++ search tool =="
g++ -O3 -std=c++20 -Wall -Wextra -Werror -o /tmp/grcover_repro src/grcover.cpp

echo "== 3. Independent witness replay (zero shared code) =="
python3 -I -B src/verify_witnesses.py

echo "== 4. Rank-1 dual spectrum probe (all seeds, all modes) =="
for s in f444 path47 atgl c3 optf444; do
  for m in 1 2 3; do
    /tmp/grcover_repro "data/seeds/$s.fac" spectrum1 "$m" | sed "s/^/$s: /"
  done
done

echo "== 5. Weight-2 p1 scan for the four resolved cells =="
for spec in "f444 3" "path47 2" "atgl 3" "c3 1"; do
  set -- $spec
  /tmp/grcover_repro "data/seeds/$1.fac" pairscan "$2" 2 0 120 110 | sed "s/^/$1 m$2: /"
done

echo "== 6. Exact round-based cover + leftover enumeration (one cell) =="
/tmp/grcover_repro data/seeds/f444.fac rcover 7 30 1 110 1

rm -f /tmp/grcover_repro
echo "== done =="
