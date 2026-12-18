#!/usr/bin/env bash
# Fast replay: every Python checker in three interpreter modes, byte-for-byte
# comparison with the saved tables, a source audit and a bytecode check.
# With --lean, also builds and freshly rechecks lean/Erdos151.lean.
# The C++ searches and the two omitted certificate streams are handled by
# regenerate.sh (see README.md); they are not part of this script.
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PYTHONDONTWRITEBYTECODE=1
mkdir -p logs

# script                      saved output it must reproduce
checks=(
    "witness41/tight_oracle.py  witness41/tight-41.json"
    "witness41/plant.py         witness41/plant-results.json"
    "witness41/equality.py      witness41/equality.tsv"
    "seeds/check_slack.py       seeds/slack-summary.json"
    "seeds/profiles.py          seeds/profile-results.json"
    "seeds/check_profiles.py    seeds/checked-profiles.json"
    "cayley/check_binary.py     cayley/checked-binary.txt"
    "folkman/quotient.py        -"
    "folkman/walkcheck.py       -"
    "folkman/controls.py        -"
)

run_suite() {
    local tmp
    tmp="$(mktemp)"
    for row in "${checks[@]}"; do
        read -r script saved <<<"$row"
        echo "== $script =="
        python3 "$@" "$script" >"$tmp" || { rm -f -- "$tmp"; return 1; }
        if [[ "$saved" != - ]]; then
            if cmp -s "$tmp" "$saved"; then
                echo "matches $saved ($(wc -c <"$saved") bytes)"
            else
                echo "MISMATCH against $saved"; rm -f -- "$tmp"; return 1
            fi
        else
            cat "$tmp"
        fi
    done
    rm -f -- "$tmp"
    python3 "$@" - <<'PY'
import ast
from pathlib import Path
# Exact cores: no assertions (stripped by -O), no floating or complex values.
# Allowed: the "/" operator only as a pathlib join on the variables named
# below, and math.comb (exact integer binomial).
PATH_VARS = {"root", "base"}
MATH_OK = {"comb"}
files = sorted(Path(".").rglob("*.py"))
for source in files:
    tree = ast.parse(source.read_bytes(), filename=str(source))
    for node in ast.walk(tree):
        where = (str(source), getattr(node, "lineno", 0))
        if isinstance(node, ast.Assert):
            raise ValueError(where + ("bare assertion",))
        if isinstance(node, ast.Constant) and type(node.value) in (float, complex):
            raise ValueError(where + ("inexact literal",))
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) \
                and node.func.id in ("float", "complex"):
            raise ValueError(where + ("inexact conversion",))
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div) and not (
                isinstance(node.left, ast.Name) and node.left.id in PATH_VARS):
            raise ValueError(where + ("true division",))
        if isinstance(node, ast.ImportFrom) and node.module == "math" \
                and not {a.name for a in node.names} <= MATH_OK:
            raise ValueError(where + ("math import",))
        if isinstance(node, ast.Import) and any(a.name in ("math", "cmath", "numpy", "random")
                                                for a in node.names):
            raise ValueError(where + ("module import",))
print("SOURCE_AUDIT=PASS", len(files), "Python sources")
PY
}

run_suite -I -B >logs/base.txt
run_suite -I -O -B >logs/optimized.txt
run_suite -I -B -W error >logs/warnings.txt
cmp logs/base.txt logs/optimized.txt
cmp logs/base.txt logs/warnings.txt
cat logs/base.txt
if find . \( -name '*.pyc' -o -name __pycache__ \) -print -quit | grep -q .; then
    echo "bytecode cache present" >&2
    exit 1
fi
echo 'MODE_PARITY=3/3'
echo 'PYCACHE=0'

if [[ "${1:-}" == "--lean" ]]; then
    (
        cd lean
        lake build -R >build.log 2>&1
        lean -DwarningAsError=true Erdos151.lean >>build.log 2>&1
        echo "lean -DwarningAsError=true Erdos151.lean exit=0" >>build.log
        lake env leanchecker --fresh Erdos151 >leanchecker.log 2>&1
        echo "leanchecker --fresh Erdos151 exit=0" >>leanchecker.log
        if grep -nE '\b(sorry|admit)\b|^axiom' Erdos151.lean; then
            echo "proof hole or custom axiom" >&2; exit 1
        fi
        cat build.log leanchecker.log
        rm -rf .lake
    )
fi
