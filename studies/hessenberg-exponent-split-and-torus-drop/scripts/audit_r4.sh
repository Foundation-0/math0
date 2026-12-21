#!/usr/bin/env bash
# 3-mode R4 parity and AST audit for the independent verifier.
set -euo pipefail
cd "$(dirname "$0")"
f=verify_independent.py

python3 -I -B - "$f" <<'PY'
import ast
import sys

path = sys.argv[1]
with open(path, "r", encoding="utf-8") as fh:
    tree = ast.parse(fh.read())
floats = sum(1 for n in ast.walk(tree)
             if isinstance(n, ast.Constant) and isinstance(n.value, float))
calls = sum(1 for n in ast.walk(tree)
            if isinstance(n, ast.Call)
            and isinstance(n.func, ast.Name) and n.func.id == "float")
asserts = sum(1 for n in ast.walk(tree) if isinstance(n, ast.Assert))
print("%s: float_literals=%d float_calls=%d bare_asserts=%d"
      % (path, floats, calls, asserts))
sys.exit(1 if floats + calls + asserts else 0)
PY

h1=$(python3 -I -B "$f" | sha256sum | cut -c1-64)
h2=$(python3 -I -O -B "$f" | sha256sum | cut -c1-64)
h3=$(python3 -I -B -W error "$f" | sha256sum | cut -c1-64)
if [ "$h1" = "$h2" ] && [ "$h2" = "$h3" ]; then
  echo "R4 parity OK $h1"
else
  echo "R4 MISMATCH $h1 $h2 $h3"
  exit 1
fi
