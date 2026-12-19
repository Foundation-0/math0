#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PYTHONDONTWRITEBYTECODE=1
mkdir -p logs
run_suite() {
    for script in exact_check.py oracle_direct.py oracle_crt.py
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
        if isinstance(node, ast.Name) and node.id in ("float", "complex"):
            raise ValueError((source, node.lineno, "inexact conversion"))
        if isinstance(node, ast.Div):
            raise ValueError((source, "true division"))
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
        lake build > build.txt 2>&1
        lake env leanchecker --fresh Sieve461 > leanchecker.txt 2>&1
        echo "leanchecker --fresh Sieve461 exit=0" >> leanchecker.txt
        cat build.txt leanchecker.txt
    )
    (
        cd lean-mathlib
        : "${MATHLIB_LEAN_PATH:?set MATHLIB_LEAN_PATH to the LEAN_PATH of a Mathlib v4.36.0 build}"
        LEAN_PATH="$MATHLIB_LEAN_PATH" lean -DwarningAsError=true Erdos461Lemmas.lean > build.txt 2>&1
        echo "lean -DwarningAsError=true Erdos461Lemmas.lean exit=0" >> build.txt
        cat build.txt
    )
    if grep -n -E '\b(sorry|admit|native_decide)\b|^axiom ' lean/Sieve461.lean lean-mathlib/Erdos461Lemmas.lean; then
        echo "proof hole or custom axiom" >&2
        exit 1
    fi
    if grep -h 'depends on axioms' lean/build.txt lean-mathlib/build.txt | grep -v -E "axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]"; then
        echo "nonstandard axiom" >&2
        exit 1
    fi
    echo 'LEAN=PASS'
fi
