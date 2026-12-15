#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PYTHONDONTWRITEBYTECODE=1
if ! flock /tmp/lean_build.lock lake build > build.log 2>&1; then
  cat build.log
  exit 1
fi
echo "lake build RC=0"
export LEAN_PATH="$PWD/.lake/build/lib/lean"
checker=${LEANCHECKER:-$(command -v leanchecker || printf '%s' "$HOME/.local/bin/leanchecker")}
if ! { for root in Bala Challenge; do flock /tmp/lean_build.lock "$checker" --fresh "$root"; printf 'leanchecker --fresh %s RC=0\n' "$root"; done > checker.log 2>&1; }; then
  cat checker.log
  exit 1
fi
cat checker.log
python3 audit.py
if ! flock /tmp/lean_build.lock lake comparator --config comparator.json > comparator.log 2>&1; then
  cat comparator.log
  exit 1
fi
cat comparator.log
