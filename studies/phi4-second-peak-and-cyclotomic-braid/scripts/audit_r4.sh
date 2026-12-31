#!/bin/sh
# R4 audit for scripts/verify_phi4_braid.py:
#   - AST hygiene: zero floating literals, zero math imports, zero bare asserts
#   - three isolated interpreter modes with byte-identical stdout and empty stderr
set -eu

ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
PY="$ROOT/scripts/verify_phi4_braid.py"
TMP=$(mktemp -d "${TMPDIR:-/tmp}/phi4_r4.XXXXXX")
trap 'rm -rf "$TMP"' EXIT HUP INT TERM

echo "=== AST hygiene ==="
python3 -I -B - "$PY" <<'PY'
import ast
import sys

path = sys.argv[1]
with open(path, "r", encoding="utf-8") as handle:
    source = handle.read()
tree = ast.parse(source)

float_literals = 0
bare_asserts = 0
math_imports = 0
float_calls = 0
for node in ast.walk(tree):
    if isinstance(node, ast.Constant) and isinstance(node.value, float):
        float_literals += 1
    if isinstance(node, ast.Assert):
        bare_asserts += 1
    if isinstance(node, ast.Import):
        for alias in node.names:
            if alias.name == "math" or alias.name.startswith("math."):
                math_imports += 1
    if isinstance(node, ast.ImportFrom):
        module = node.module or ""
        if module == "math" or module.startswith("math."):
            math_imports += 1
    if isinstance(node, ast.Call):
        func = node.func
        if isinstance(func, ast.Name) and func.id == "float":
            float_calls += 1
        if isinstance(func, ast.Attribute) and func.attr == "float":
            float_calls += 1

if float_literals or bare_asserts or math_imports or float_calls:
    print("AST_HYGIENE FAIL floats=%d math_imports=%d bare_asserts=%d float_calls=%d" %
          (float_literals, math_imports, bare_asserts, float_calls))
    raise SystemExit(1)
print("AST_HYGIENE PASS floats=0 math_imports=0 bare_asserts=0 float_calls=0")
PY

echo "=== R4 3-mode parity ==="
run_mode() {
    index="$1"
    label="$2"
    shift 2
    out="$TMP/out_$index"
    err="$TMP/err_$index"
    if "$@" >"$out" 2>"$err"; then
        rc=0
    else
        rc=$?
    fi
    err_bytes=$(wc -c < "$err" | tr -d ' ')
    out_bytes=$(wc -c < "$out" | tr -d ' ')
    echo "MODE_$index $label RC=$rc stderr_bytes=$err_bytes stdout_bytes=$out_bytes"
    if [ "$rc" -ne 0 ] || [ "$err_bytes" -ne 0 ]; then
        echo "MODE_$index FAILURE"
        if [ -s "$err" ]; then
            cat "$err"
        fi
        exit 1
    fi
}

run_mode 1 "-I -B" python3 -I -B "$PY"
run_mode 2 "-I -O -B" python3 -I -O -B "$PY"
run_mode 3 "-I -B -W error" python3 -I -B -W error "$PY"

if ! cmp -s "$TMP/out_1" "$TMP/out_2"; then
    echo "BYTE_IDENTICAL FAIL mode1_vs_mode2"
    exit 1
fi
if ! cmp -s "$TMP/out_1" "$TMP/out_3"; then
    echo "BYTE_IDENTICAL FAIL mode1_vs_mode3"
    exit 1
fi
hash=$(sha256sum "$TMP/out_1" | cut -d' ' -f1)
echo "BYTE_IDENTICAL PASS"
echo "STDOUT_SHA256=$hash"
echo "CHECKS_LINE=$(grep '^ALL PASS checks=' "$TMP/out_1")"
echo "=== verifier stdout ==="
cat "$TMP/out_1"
