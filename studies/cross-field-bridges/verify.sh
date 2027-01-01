#!/usr/bin/env bash
# Runs every probe and every independent check in three interpreter modes and
# checks that the output is identical across modes. Standard library only.
# About six minutes of processor time for the probes; the independent checks
# add their own time. Pass a folder name to replay only that folder:
#   ./verify.sh probes
#   ./verify.sh verification/checks
set -euo pipefail
root="$(cd "$(dirname "$0")" && pwd)"
if [ "$#" -gt 0 ]; then dirs=("$@"); else dirs=(probes verification/checks); fi
for d in "${dirs[@]}"; do
  cd "$root/$d"
  for f in *.py; do
    a=$(python3 -I -B "$f" | shasum -a 256 | cut -d' ' -f1)
    b=$(python3 -I -O -B "$f" | shasum -a 256 | cut -d' ' -f1)
    c=$(python3 -I -B -W error "$f" | shasum -a 256 | cut -d' ' -f1)
    if [ "$a" != "$b" ] || [ "$a" != "$c" ]; then
      echo "MISMATCH $d/$f"; exit 1
    fi
    if grep -nE '^\s*assert\b' "$f"; then
      echo "BARE ASSERT $d/$f"; exit 1
    fi
    echo "OK $d/$f $a"
  done
done
echo "ALL OK"
