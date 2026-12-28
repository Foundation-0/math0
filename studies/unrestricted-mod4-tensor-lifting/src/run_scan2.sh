#!/usr/bin/env bash
# Second scan pass: continue the weight-1 p1 range for cells left open by the first pass.
set -euo pipefail
cd "$(dirname "$0")/.."
SECS="${1:-60}"
while read -r s m first bin; do
  timeout 120 "./$bin" "data/seeds/$s.fac" scan "$m" "$SECS" 1 "$first" | grep -v '^tensor' | sed "s/^/$s: /"
done <<'LIST'
f444 3 5 lift
path47 2 5 lift
atgl 3 6 lift
c3 1 6 lift
c3 3 6 lift
f445 1 0 lift8
LIST
