#!/usr/bin/env bash
# Reproduce the exact-integer verification and the Lean kernel checks.
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PYTHONDONTWRITEBYTECODE=1

echo "== Python source audit =="
python3 - <<'PY'
import ast
from pathlib import Path

for path in sorted(Path(".").glob("*.py")):
    tree = ast.parse(path.read_bytes(), filename=str(path))
    issues = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            issues.append((node.lineno, "AST assert"))
        elif isinstance(node, ast.Constant) and type(node.value) is float:
            issues.append((node.lineno, "float literal"))
        elif isinstance(node, ast.Name) and node.id == "float":
            issues.append((node.lineno, "float name"))
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            issues.append((node.lineno, "float call"))
    if issues:
        raise ValueError((str(path), issues))
    print("SOURCE_AUDIT=PASS", path)
PY

echo "== Exact verifier: three interpreter modes =="
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
python3 -I -B verify.py > "$work/base.txt"
python3 -I -O -B verify.py > "$work/optimized.txt"
python3 -I -B -W error verify.py > "$work/warnings.txt"
cmp "$work/base.txt" "$work/optimized.txt"
cmp "$work/base.txt" "$work/warnings.txt"
mkdir -p logs
cp "$work/base.txt" logs/verify.txt
sha256sum logs/verify.txt
echo "MODE_PARITY=3/3"

echo "== Lean build =="
lake build
for m in DavenportSupport4And3DBox Box3DDavenportSpectrum Box3DSupport5Collapse \
         Box3DSecondOrderGap Box3DSupport5GapClosure Box3DCubeLaw; do
    source="$m.lean"
    if [ ! -f "$source" ]; then source="../davenport-support4-and-3d-box-spectrum/$m.lean"; fi
    lake env lean -DwarningAsError=true "$source"
    echo "WARNING_FREE=$m"
done

echo "== Lean axiom audit =="
lake env lean CheckAxioms.lean

echo "== leanchecker -v and --fresh =="
leanchecker="${LEANCHECKER:-}"
if [ -z "$leanchecker" ]; then
    if command -v leanchecker >/dev/null 2>&1; then
        leanchecker="$(command -v leanchecker)"
    else
        leanchecker="$HOME/.local/bin/leanchecker"
    fi
fi
modules=(DavenportSupport4And3DBox Box3DDavenportSpectrum Box3DSupport5Collapse \
         Box3DSecondOrderGap Box3DSupport5GapClosure Box3DCubeLaw CheckAxioms)
: > logs/leanchecker.txt
for mode in -v --fresh; do
    for m in "${modules[@]}"; do
        start=$(date +%s)
        lake env "$leanchecker" "$mode" "$m" < /dev/null
        rc=$?
        line="leanchecker $mode $m exit=$rc $(( $(date +%s) - start ))s"
        echo "$line" | tee -a logs/leanchecker.txt
        if [ "$rc" -ne 0 ]; then
            exit "$rc"
        fi
    done
done
echo DONE | tee -a logs/leanchecker.txt
