#!/usr/bin/env bash
# Build the Lean development and replay the umbrella module in a fresh kernel.
# Needs Lake with the Mathlib revision pinned in lake-manifest.json
# (run `lake exe cache get` once in this directory).
set -euo pipefail
cd "$(dirname "$0")"
: > results.log
if grep -nE '\b(s''orry|admit|native_decide|axiom)\b' ./*.lean; then exit 1; fi
echo 'placeholders=0' | tee -a results.log
timeout -k 5 60 lake env lean --version | tee -a results.log
timeout -k 5 1800 lake build >build.log 2>&1
echo 'lake build RC=0' | tee -a results.log
if grep -qE 's''orryAx|warning:|error:' build.log; then exit 1; fi
if grep -E "depends on axioms" build.log | grep -vE "\[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$"; then exit 1; fi
echo 'axioms: propext, Classical.choice, Quot.sound only' | tee -a results.log
rc=0
timeout -k 5 1800 lake env leanchecker --fresh -v Final1210 >checker.log 2>&1 || rc=$?
echo "lake env leanchecker --fresh -v Final1210 RC=$rc" | tee -a results.log
exit "$rc"
