#!/usr/bin/env bash
# Build all 17 modules and replay them in the kernel from scratch.
# Uses Lean 4.33.1 and Mathlib v4.33.1 (run `lake exe cache get` first).
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
if grep -nE '\b(s''orry|admit|axiom|native_decide)\b' ./*.lean; then exit 1; fi
echo 'placeholders=0' >results.log
timeout -k 5 1800 lake build >build.log 2>&1 || { tail -50 build.log; exit 1; }
echo 'lake build RC=0' >>results.log
if grep -Eq 's''orryAx|error:' build.log; then exit 1; fi
rc=0
timeout -k 5 2700 lake env leanchecker --fresh -v Erdos1073 >checker.log 2>&1 || rc=$?
echo "lake env leanchecker --fresh -v Erdos1073 RC=$rc" >>results.log
cat results.log checker.log
exit "$rc"
