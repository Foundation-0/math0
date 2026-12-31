#!/usr/bin/env bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2 PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
stage=$(mktemp -d "${TMPDIR:-$PWD}/grids.XXXXXXXX")
trap 'rm -rf -- "$stage"' EXIT
python3 -I -B -W error - <<'PY'
import ast
from pathlib import Path

for code in ("cells.py", "frontier.py"):
    tree = ast.parse(Path(code).read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert) or (
            isinstance(node, ast.Constant) and isinstance(node.value, (float, complex))
        ) or (isinstance(node, ast.Name) and node.id == "float"):
            raise SystemExit(f"{code} line {node.lineno} uses a forbidden expression")
print("Both source checks passed")
PY
for program in cells frontier; do
  python3 -I -B "$program.py" > "$stage/$program.normal"
  python3 -I -O -B "$program.py" > "$stage/$program.optimized"
  python3 -I -B -W error "$program.py" > "$stage/$program.warnings"
  for mode in normal optimized warnings; do
    cmp expected.txt "$stage/$program.$mode"
    printf '%s %s matches\n' "$program" "$mode"
  done
done
cat expected.txt
