#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
mkdir -p logs
for checker in a b; do
    for mode in normal optimized strict; do
        case "$mode" in
            normal) flags=(-I -B);;
            optimized) flags=(-I -O -B);;
            strict) flags=(-I -B -W error);;
        esac
        timeout -k 5 60 python3 "${flags[@]}" "oracle_${checker}.py" > "logs/$checker.$mode"
        cmp "logs/$checker.normal" "logs/$checker.$mode"
        echo "$checker $mode OK"
    done
    tail -1 "logs/$checker.normal"
done
timeout -k 5 20 python3 -I -B -W error - <<'PY'
import ast
from pathlib import Path
here = Path('..')
sources = sorted(list(Path().glob('*.py'))+list((here/'explore').glob('*.py')))
for src in sources:
    tree = ast.parse(src.read_text())
    for n in ast.walk(tree):
        if (isinstance(n,(ast.Assert,ast.Div)) or
                (isinstance(n,ast.Constant) and isinstance(n.value,(float,complex)))):
            raise SystemExit('Unexpected syntax in '+str(src)+' '+ast.dump(n))
if list(here.rglob('__pycache__')) or list(here.rglob('*.pyc')):
    raise SystemExit('Found Python cache')
print('exact syntax, no asserts, no cache', len(sources), 'files')
PY
sha256sum oracle_*.py certificate.json logs/* 
