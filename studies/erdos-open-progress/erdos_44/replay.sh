#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PYTHONDONTWRITEBYTECODE=1 PYCACHE=0
mkdir -p logs
run_suite() {
    for script in experiment.py oracle.py lower_check.py triples_check.py structure_check.py curve_check.py
    do
        echo "== $script =="
        python3 "$@" "$script" || return 1
    done
    python3 "$@" - <<'PY'
import ast
from pathlib import Path
files = sorted(Path(".").glob("*.py"))
for source in files:
    tree = ast.parse(source.read_bytes(), filename=str(source))
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            raise ValueError((source, node.lineno, "bare assertion"))
        if isinstance(node, ast.Constant) and type(node.value) in (float, complex):
            raise ValueError((source, node.lineno, "inexact literal"))
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in ("float", "complex"):
            raise ValueError((source, node.lineno, "inexact conversion"))
        if isinstance(node, ast.Div) and source.name != "lower_check.py":
            raise ValueError((source, "unexpected true division"))
print("SOURCE_AUDIT=PASS", len(files), "Python sources")
PY
}
run_suite -I -B > logs/base.txt
run_suite -I -O -B > logs/optimized.txt
run_suite -I -B -W error > logs/warnings.txt
cmp logs/base.txt logs/optimized.txt
cmp logs/base.txt logs/warnings.txt
cat logs/base.txt
if find . -name '*.pyc' -print -quit | grep -q .; then
    echo "bytecode cache present" >&2
    exit 1
fi
echo 'MODE_PARITY=3/3'
echo 'PYCACHE=0'
if [[ "${1:-}" == "--lean" ]]; then
    (
        cd lean
        lake build > build.log 2>&1
        lake env leanchecker --fresh --verbose Sidon44 >leanchecker.log 2>&1
        echo "leanchecker --fresh Sidon44 exit=0" >>leanchecker.log
        cat build.log leanchecker.log
    )
fi
