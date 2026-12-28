#!/usr/bin/env bash
# Structured weight-1 x all rank-2 subspace scan for every unresolved (scheme, mode) cell.
set -euo pipefail
cd "$(dirname "$0")/.."
SECS="${1:-30}"
for s in f444 path47 optf444 atgl c3 f445 optf445; do
  for m in 1 2 3; do
    if [ "$s/$m" = "c3/2" ] || [ "$s/$m" = "optf445/1" ] || [ "$s/$m" = "f444/1" ]; then continue; fi
    timeout 120 ./lift "data/seeds/$s.fac" scan "$m" "$SECS" 1 | grep -v '^tensor' | sed "s/^/$s: /"
  done
done
