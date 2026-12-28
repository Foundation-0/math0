#!/usr/bin/env bash
# Reproduce every computational result and the Lean replay.  Each heavy step is capped at 120 s.
set -euo pipefail
cd "$(dirname "$0")"
export OMP_NUM_THREADS=2 PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""
mkdir -p out work
CXX="${CXX:-g++}"
FLAGS="-std=c++17 -O3 -Wall -Wextra -Werror"
$CXX $FLAGS -pthread src/lift.cpp -o work/lift
$CXX $FLAGS -Wno-format-nonliteral src/verify_cert.cpp -o work/verify_cert
ln -sf work/lift lift
# 1. small exhaustive 2x2x2 checks (W tensor, Delta=2 reachable set)
timeout 120 python3 -I -B src/small_cases.py | tee out/small_cases.txt
# 2. f444 mode-1 rank-2 witness, rebuilt and replayed independently
timeout 120 ./lift data/seeds/f444.fac wit 1 16 2184 > out/f444_mode1_witness.txt
timeout 120 python3 -I -B src/verify_witness.py data/seeds/f444.fac out/f444_mode1_witness.txt | tee out/f444_mode1_witness_check.txt
# 3. f444 dual-certificate streams (3 x 65535 lambdas) and independent replay
for m in 1 2 3; do
  timeout 120 ./lift data/seeds/f444.fac "$m" "work/f444_cert_m$m.txt" 1 | tail -1
  timeout 120 ./work/verify_cert data/seeds/f444.fac "$m" "work/f444_cert_m$m.txt" | tee -a out/f444_dual_cert_replay.txt
done
# 4. structured rank-2 scans (30 s per cell) and witness replays for every feasible cell
if [ "${FULL:-0}" = 1 ]; then
  mkdir -p logs; src/run_scan.sh 30 | tee logs/scan_all.log
  src/run_witnesses.sh | tee out/witness_replays.txt
fi
# 5. Lean (Init only): build and fresh kernel replay
if [ "${SKIP_LEAN:-0}" != 1 ] && command -v lake >/dev/null 2>&1; then
  (cd lean && lake build --wfail && for f in Mod4Lifting/*.lean Mod4Lifting.lean; do mod=${f%.lean}; mod=${mod//\//.}; lake env leanchecker --fresh "$mod" </dev/null; done)
fi
echo "reproduce: done"
