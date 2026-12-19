#!/usr/bin/env bash
# Replay the finite checks for Erdős #25 in three Python modes; --lean also rebuilds the Lean file.
set -euo pipefail
cd -- "$(dirname -- "$0")"
lean=0
for arg in "$@"; do
  case "$arg" in
    --lean) lean=1 ;;
    *) echo "usage: $0 [--lean]" >&2; exit 2 ;;
  esac
done
rm -rf run
mkdir run
trap 'rm -rf run' EXIT
timeout -k 5 20 python3 -I -B cases.py >run/input.json
for mode in base optimized warnings; do
  case "$mode" in
    base) flags=(-I -B) ;;
    optimized) flags=(-I -O -B) ;;
    warnings) flags=(-I -B -W error) ;;
  esac
  {
    for side in a b; do
      timeout -k 5 30 python3 "${flags[@]}" "oracle_$side.py" --selftest
      timeout -k 5 90 python3 "${flags[@]}" "oracle_$side.py" <run/input.json >"run/$side.json"
    done
    timeout -k 5 30 python3 "${flags[@]}" audit.py
    cmp run/a.json run/b.json
    cmp results.json run/a.json
    (cd run && sha256sum input.json a.json b.json)
  } >"run/$mode.txt"
done
cmp run/base.txt run/optimized.txt
cmp run/base.txt run/warnings.txt
if find . \( -name '*.pyc' -o -name '__pycache__' \) -print -quit | grep -q .; then
  echo "cached bytecode found" >&2
  exit 1
fi
{ echo "Identical output under -I -B, -I -O -B and -I -B -W error:"; cat run/base.txt; } >logs/replay.txt
echo "R4_PARITY=3/3 PYCACHE=0" >>logs/replay.txt
cat logs/replay.txt
if [[ "$lean" == 1 ]]; then
  lean/check.sh
fi
