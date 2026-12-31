#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
programs=(catalytic_ring.py williams_blocks.py catalytic_sqrt_space.py catalytic_graph_inference.py audit_catalytic.py independent_replay.py implicit_endpoints.py packed_budget.py)
python3 -I -B -W error - "${programs[@]}" <<'PY'
import ast
import pathlib
import sys
for name in sys.argv[1:]:
    code = pathlib.Path(name).read_text()
    for n in ast.walk(ast.parse(code)):
        if (isinstance(n, ast.Assert) or isinstance(n, ast.Constant) and
                type(n.value) in (float, complex) or isinstance(n, ast.BinOp)
                and isinstance(n.op, ast.Div)):
            raise SystemExit(f"Review exact arithmetic in {name} line {n.lineno}")
PY
for program in "${programs[@]}"; do
    for run in normal optimized warnings; do
        case $run in
            normal) args=(-I -B) ;;
            optimized) args=(-I -O -B) ;;
            warnings) args=(-I -B -W error) ;;
        esac
        if ! python3 "${args[@]}" "$program" >"$work/$run" 2>"$work/err" || test -s "$work/err"; then
            cat "$work/err" >&2
            tail -15 "$work/$run" >&2
            echo "Failed $program $run" >&2
            exit 1
        fi
        cmp "$work/normal" "$work/$run"
    done
    printf '%s  modes=3 stderr=0 stdout_sha256=%s\n' "$program" "$(sha256sum "$work/normal" | cut -d' ' -f1)"
    cat "$work/normal"
done
test -z "$(find . -name __pycache__ -o -name '*.pyc')"
printf 'All three modes matched byte for byte. No bytecode caches.\n'
