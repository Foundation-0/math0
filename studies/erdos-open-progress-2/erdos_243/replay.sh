#!/usr/bin/env bash
# Replay every fast Python check in three interpreter modes, compare the outputs
# byte for byte, audit the Python sources, and optionally run the C/GMP orbit
# checker (--c) and the Lean files (--lean). Logs go to logs/.
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PYTHONDONTWRITEBYTECODE=1
mkdir -p logs
run_suite() {
    echo "== orbits/make_data.py (regenerates orbits/data.txt) =="
    python3 "$@" orbits/make_data.py 2>&1 >"$work/data.txt"
    cmp "$work/data.txt" orbits/data.txt
    echo "data.txt identical"
    echo "== orbits/orbit_reduced.py orbits/data.txt =="
    python3 "$@" orbits/orbit_reduced.py orbits/data.txt 2>&1
    echo "== local/enumerate.py =="
    python3 "$@" local/enumerate.py 2>&1
    echo "== local/characters.py =="
    python3 "$@" local/characters.py 2>&1
    echo "== local/graph.py =="
    python3 "$@" local/graph.py 2>&1
    echo "== survey/orbit_survey.py 300 60 =="
    python3 "$@" survey/orbit_survey.py 300 60 >"$work/survey.txt" 2>"$work/survey.err"
    cat "$work/survey.err"
    cmp "$work/survey.txt" survey/survey_py_300.txt
    cat "$work/survey.txt"
    python3 "$@" - 2>&1 <<'PY'
import ast
from pathlib import Path
# True division is allowed only where every operand is a fractions.Fraction.
DIVISION_OK = {"local/enumerate.py"}
files = sorted(str(p) for p in Path(".").rglob("*.py"))
for name in files:
    tree = ast.parse(Path(name).read_bytes(), filename=name)
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            raise ValueError((name, node.lineno, "bare assertion"))
        if isinstance(node, ast.Constant) and type(node.value) in (float, complex):
            raise ValueError((name, node.lineno, "inexact literal"))
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in ("float", "complex"):
            raise ValueError((name, node.lineno, "inexact conversion"))
        if isinstance(node, ast.Div) and name not in DIVISION_OK:
            raise ValueError((name, "unexpected true division"))
print("SOURCE_AUDIT=PASS", len(files), "Python sources")
PY
}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
run_suite -I -B > logs/base.txt
run_suite -I -O -B > logs/optimized.txt
run_suite -I -B -W error > logs/warnings.txt
cmp logs/base.txt logs/optimized.txt
cmp logs/base.txt logs/warnings.txt
cat logs/base.txt
if find . \( -name '*.pyc' -o -name __pycache__ \) -print -quit | grep -q .; then
    echo "bytecode cache present" >&2
    exit 1
fi
echo 'MODE_PARITY=3/3'
echo 'PYCACHE=0'
for arg in "$@"; do
    case "$arg" in
        --c) orbits/run_c.sh ;;
        --lean) lean/run.sh > lean/build.log 2>&1; cat lean/build.log ;;
        *) echo "unknown option $arg" >&2; exit 2 ;;
    esac
done
