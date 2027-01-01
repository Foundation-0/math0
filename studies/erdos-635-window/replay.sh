#!/bin/sh
# Replays every check of this study. Usage: sh replay.sh [--fresh]
# --fresh additionally re-checks every module with `leanchecker --fresh` (several minutes).
set -eu
cd "$(dirname "$0")"

echo "== exact verifier under three interpreter modes"
python3 -I -B verify.py > /tmp/erdos635_a.txt
python3 -I -O -B verify.py > /tmp/erdos635_b.txt
python3 -I -B -W error verify.py > /tmp/erdos635_c.txt
cmp /tmp/erdos635_a.txt /tmp/erdos635_b.txt
cmp /tmp/erdos635_a.txt /tmp/erdos635_c.txt
cmp /tmp/erdos635_a.txt logs/verify.txt
if find . -name '__pycache__' -o -name '*.pyc' | grep -q .; then
  echo "bytecode cache found" >&2; exit 1
fi
echo "three runs byte-identical and equal to logs/verify.txt"

echo "== Lean build (warnings are errors)"
cd lean
lake build
if grep -rnE '\bsorry\b|\badmit\b|native_decide|^axiom |implemented_by|@\[extern' \
    Erdos635Window Erdos635Window.lean; then
  echo "forbidden token found" >&2; exit 1
fi

echo "== axiom audit"
LEAN_PATH="$PWD/.lake/build/lib/lean" lean -DwarningAsError=true CheckAxioms.lean

echo "== leanchecker"
for m in Erdos635Window.Basic Erdos635Window.Upper Erdos635Window.Lower Erdos635Window.Main; do
  lake env leanchecker -v "$m" < /dev/null
  if [ "${1:-}" = "--fresh" ]; then
    lake env leanchecker --fresh "$m" < /dev/null
    echo "leanchecker --fresh $m: ok"
  fi
done
echo "replay complete"
