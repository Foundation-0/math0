#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p build
python3 -I -B rows.py 60 1000000000000000000000000 | split --lines=100000 --numeric-suffixes - build/row.
printf '%s\n' build/row.?? | xargs -P 3 -n 1 bash -ec 'factor < "$0" > "$0.fac"'
cat build/row.??.fac | gzip -n -1 > build/factors.gz
