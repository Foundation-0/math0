#!/usr/bin/env bash
# exhaustive mu_i >= 2 tests for all blocked binary decompositions
set -euo pipefail
cd "$(dirname "$0")"
for s in f444 path47 optf444 atgl c3 f445 optf445; do
  for m in 1 2 3; do
    ./mu seeds/$s.fac $m - 2 | sed "s/^/$s: /"
  done
done
