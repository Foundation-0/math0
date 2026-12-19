#!/usr/bin/env bash
# Build the Lean development and replay the three root modules with a fresh kernel.
# Needs elan; run `lake exe cache get` once to fetch the pinned Mathlib build.
set -euo pipefail
cd -- "$(dirname -- "$0")"
timeout -k 5 1800 lake build > build.log 2>&1 || { rc=$?; tail -40 build.log; exit "$rc"; }
echo 'lake build RC=0' >> build.log
: > leanchecker.log
for m in Exclusion OrbitExamples Rigid; do
  echo "\$ lake env leanchecker --fresh -v $m" >> leanchecker.log
  timeout -k 5 1800 lake env leanchecker --fresh -v "$m" >> leanchecker.log 2>&1
  echo "leanchecker --fresh $m RC=0" >> leanchecker.log
done
grep -h 'depends on axioms\|does not depend' build.log
cat leanchecker.log
