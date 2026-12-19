#!/usr/bin/env bash
# Replays every exact check in three interpreter modes and compares the outputs.
# ./replay.sh          Python checks (about two minutes per mode)
# ./replay.sh --lean   also builds lean/ and replays it with leanchecker
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PYTHONDONTWRITEBYTECODE=1
mkdir -p logs
run_suite() {
    for script in evenk_check.py height_a.py height_b.py gap_a.py gap_b.py
    do
        echo "== $script =="
        timeout -k 5 600 python3 "$@" "$script" || return 1
    done
    for script in witnesses/check_a.py witnesses/check_b.py
    do
        echo "== $script =="
        timeout -k 5 600 python3 "$@" "$script" witnesses/witnesses.json || return 1
    done
    python3 "$@" - <<'PY'
import ast
from pathlib import Path
# True division is allowed only where every operand is a Fraction.
FRACTION_DIVISION = {"gap_a.py", "gap_b.py", "evenk_check.py"}
# The witness checkers pass the literal 3.0 as a negative control that must be rejected by type.
FLOAT_CONTROL = {"witnesses/check_a.py", "witnesses/check_b.py"}
files = sorted(Path(".").rglob("*.py"))
for source in files:
    name = source.as_posix()
    tree = ast.parse(source.read_bytes(), filename=name)
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            raise ValueError((name, node.lineno, "bare assertion"))
        if isinstance(node, ast.Constant) and type(node.value) in (float, complex):
            if not (name in FLOAT_CONTROL and node.value == 3):
                raise ValueError((name, node.lineno, "inexact literal"))
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in ("float", "complex"):
            raise ValueError((name, node.lineno, "inexact conversion"))
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div) and name not in FRACTION_DIVISION:
            raise ValueError((name, node.lineno, "unexpected true division"))
print("SOURCE_AUDIT=PASS", len(files), "Python sources")
PY
}
run_suite -I -B > logs/base.txt
run_suite -I -O -B > logs/optimized.txt
run_suite -I -B -W error > logs/warnings.txt
cmp logs/base.txt logs/optimized.txt
cmp logs/base.txt logs/warnings.txt
cat logs/base.txt
if find . -name '*.pyc' -print -quit | grep -q . || find . -name __pycache__ -print -quit | grep -q .; then
    echo "bytecode cache present" >&2
    exit 1
fi
echo 'MODE_PARITY=3/3'
echo 'PYCACHE=0'
if [[ "${1:-}" == "--lean" ]]; then
    (
        cd lean
        if grep -nE '\b(sorry|admit)\b|^[[:space:]]*axiom ' Strip.lean; then
            echo "proof hole or custom axiom" >&2
            exit 1
        fi
        lake build > build.log 2>&1
        lake env leanchecker --fresh --verbose Strip > leanchecker.log 2>&1
        echo "leanchecker --fresh Strip exit=0" >> leanchecker.log
        cat build.log leanchecker.log
        if grep -o "depends on axioms: \[[^]]*\]" build.log | grep -vE "^depends on axioms: \[((propext|Classical\.choice|Quot\.sound)(, )?)*\]$"; then
            echo "unexpected axiom" >&2
            exit 1
        fi
    )
    echo 'LEAN=PASS'
fi
