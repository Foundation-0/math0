#!/usr/bin/env bash
# Replay every fast checker in three interpreter modes and audit the sources.
# Usage: ./replay.sh [--lean]
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PYTHONDONTWRITEBYTECODE=1
mkdir -p logs
CHECKS="symmetry_sieve.py check_local.py check_syndromes.py check_profiles.py cyclic_restriction.py verify_stars.py verify_tops.py"
run_suite() {
    for script in $CHECKS
    do
        echo "== $script =="
        timeout -k 5 300 python3 "$@" "checks/$script" || return 1
    done
    python3 "$@" - <<'PY'
import ast
from pathlib import Path
files = sorted([*Path("checks").glob("*.py"), *Path("search").glob("*.py")])
for source in files:
    tree = ast.parse(source.read_bytes(), filename=str(source))
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            raise ValueError((str(source), node.lineno, "bare assertion"))
        if isinstance(node, ast.Constant) and type(node.value) in (float, complex):
            raise ValueError((str(source), node.lineno, "inexact literal"))
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in ("float", "complex"):
            raise ValueError((str(source), node.lineno, "inexact conversion"))
        if isinstance(node, (ast.BinOp, ast.AugAssign)) and isinstance(node.op, ast.Div):
            raise ValueError((str(source), node.lineno, "true division"))
print("SOURCE_AUDIT=PASS", len(files), "Python sources")
PY
}
run_suite -I -B > logs/base.txt
run_suite -I -O -B > logs/optimized.txt
run_suite -I -B -W error > logs/warnings.txt
cmp logs/base.txt logs/optimized.txt
cmp logs/base.txt logs/warnings.txt
cat logs/base.txt
if find . -name '*.pyc' -print -quit | grep -q . || find . -name '__pycache__' -print -quit | grep -q .; then
    echo "bytecode cache present" >&2
    exit 1
fi
echo 'MODE_PARITY=3/3'
echo 'PYCACHE=0'
if [[ "${1:-}" == "--lean" ]]; then
    lean/run.sh > lean/build.log 2>&1
    cat lean/build.log
    if grep -Eq "sorryAx|error" lean/build.log; then
        echo "Lean check failed" >&2
        exit 1
    fi
    if grep -E "depends on axioms" lean/build.log | grep -Ev "\[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]$" | grep -q .; then
        echo "unexpected axiom" >&2
        exit 1
    fi
    echo 'LEAN=PASS'
fi
