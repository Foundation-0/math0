#!/usr/bin/env bash
# Run every exact checker in three interpreter modes, compare the outputs
# byte for byte, compare the independent implementations pairwise, audit the
# Python sources and, with --lean, compile the Lean files.
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PYTHONDONTWRITEBYTECODE=1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

run_suite() {
    local out=$1
    shift
    mkdir -p "$out"
    (
        cd checks
        python3 "$@" resultant_sylvester.py >"../$out/resultant_sylvester.txt"
        python3 "$@" resultant_norm.py >"../$out/resultant_norm.txt"
        python3 "$@" central_binomial.py >"../$out/central_binomial.txt"
        python3 "$@" central_field.py >"../$out/central_field.txt"
        python3 "$@" fibre_scan.py >"../$out/fibre_scan.txt"
        python3 "$@" corollary_f.py 1500 3 >"../$out/corollary_f_L3.txt"
        python3 "$@" corollary_f.py 700 5 >"../$out/corollary_f_L5.txt"
        python3 "$@" tetrad_instances.py >"../$out/tetrad_instances.txt"
        python3 "$@" records_check.py records.txt >"../$out/records_check.txt"
    )
    python3 "$@" - >"$out/source_audit.txt" <<'PY'
import ast
from pathlib import Path
# corollary_f.py divides Fractions in an exact determinant; nothing else may use "/".
DIVISION_ALLOWED = {"corollary_f.py"}
files = sorted(Path("checks").glob("*.py"))
for source in files:
    tree = ast.parse(source.read_bytes(), filename=str(source))
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            raise ValueError((source.name, node.lineno, "bare assertion"))
        if isinstance(node, ast.Constant) and type(node.value) in (float, complex):
            raise ValueError((source.name, node.lineno, "inexact literal"))
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) \
                and node.func.id in ("float", "complex"):
            raise ValueError((source.name, node.lineno, "inexact conversion"))
        if isinstance(node, ast.Div) and source.name not in DIVISION_ALLOWED:
            raise ValueError((source.name, "unexpected true division"))
print("SOURCE_AUDIT=PASS", len(files), "Python sources")
PY
}

rm -rf logs/base logs/optimized logs/warnings
run_suite logs/base -I -B
run_suite logs/optimized -I -O -B
run_suite logs/warnings -I -B -W error
diff -r logs/base logs/optimized
diff -r logs/base logs/warnings

# Independent implementations must agree.
cmp logs/base/resultant_sylvester.txt logs/base/resultant_norm.txt
cmp logs/base/central_binomial.txt logs/base/central_field.txt
grep '^F ' checks/records.txt | cut -d' ' -f1-3 | cmp - logs/base/tetrad_instances.txt
cc -O2 -std=gnu11 -o "$work/records_check" checks/records_check.c
"$work/records_check" checks/records.txt >"$work/records_c.txt"
cmp logs/base/records_check.txt "$work/records_c.txt"
grep -qx 'SUMMARY expected_matches=68/68 negative_controls=35/35' logs/base/records_check.txt
grep -qx 'negative_controls=32/32' logs/base/resultant_sylvester.txt
grep -qx 'negative_controls=32/32' logs/base/central_binomial.txt
grep -qx 'COROLLARY_F_PATTERNS_OK=27/27' logs/base/corollary_f_L3.txt
grep -qx 'COROLLARY_F_PATTERNS_OK=125/125' logs/base/corollary_f_L5.txt

if find . \( -name '*.pyc' -o -name __pycache__ \) -print -quit | grep -q .; then
    echo "bytecode cache present" >&2
    exit 1
fi
for f in logs/base/*.txt; do
    echo "== ${f#logs/base/}"
    grep -E 'max_fibre|SUMMARY|negative_controls|PATTERNS_OK|common_gcd|^pairs|^central|^triples|SOURCE_AUDIT' "$f" || wc -l <"$f"
done
echo 'PAIRS=4/4 (resultants, central family, record checkers, tetrad list)'
echo 'MODE_PARITY=3/3'
echo 'PYCACHE=0'
if [[ "${1:-}" == "--lean" ]]; then
    bash lean/run.sh | tee "$work/lean.txt"
    cmp lean/build.txt "$work/lean.txt"
    echo 'LEAN=PASS'
fi
