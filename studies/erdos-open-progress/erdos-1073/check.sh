#!/usr/bin/env bash
# Fast offline replay (under a minute): hashes, the three Python modes on the
# saved certificates, negative controls, boundary cutoffs, the source scan and
# the Lean source scan. The full searches are in compute/run.sh and compute/parity.sh.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
box="$(mktemp -d)"
trap 'rm -rf -- "$box"' EXIT
sha256sum --check --quiet SHA256SUMS
cmp compute/pairs_1e12.txt compute/reflected_1e12.txt
g++ -std=c++20 -O2 -fopenmp -Wall -Wextra -Werror compute/direct.cpp -o "$box/d"
g++ -std=c++20 -O2 -fopenmp -Wall -Wextra -Werror compute/prime.cpp -o "$box/p"
gcc -std=c17 -O2 -fopenmp -Wall -Wextra -Werror compute/reflected.c -o "$box/w"
for mode in "-I -B" "-I -O -B" "-I -B -W error"; do
    # shellcheck disable=SC2086
    (
        cd compute
        timeout -k 5 300 python3 $mode audit.py pairs_1e12.txt reflected_1e12.txt prime_1e12.hits "$box/d" | cmp - audit.log
        timeout -k 5 300 python3 $mode combine.py 1000000000000 prime_1e12.hits | cmp - pairs_1e12.txt
        OMP_NUM_THREADS=1 timeout -k 5 300 python3 $mode boundaries.py "$box/p" "$box/w" | cmp - boundaries.log
    )
    timeout -k 5 300 python3 $mode data/structure.py | cmp - data/structure.log
    echo "mode ($mode): audit, combine, boundaries and structure match"
done
timeout -k 5 60 python3 -I -B - <<'PY'
import ast, re
from pathlib import Path
def check(cond, msg):
    if not cond:
        raise ValueError(msg)
scripts = sorted(Path('compute').glob('*.py')) + sorted(Path('data').glob('*.py'))
for f in scripts:
    for node in ast.walk(ast.parse(f.read_text())):
        check(not isinstance(node, ast.Assert), (f, node))
        if isinstance(node, ast.Constant):
            check(not isinstance(node.value, (float, complex)), (f, node))
        if isinstance(node, ast.Name):
            check(node.id not in {'float', 'complex', 'eval', 'exec'}, (f, node))
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            check(any(isinstance(v, ast.Constant) and isinstance(v.value, str)
                      for v in ast.walk(node.right)), (f, ast.unparse(node)))
cc = sorted(Path('compute').glob('*.c')) + sorted(Path('compute').glob('*.cpp'))
for f in cc:
    s = re.sub(r'/\*.*?\*/|//[^\n]*|"(?:\\.|[^"\\])*"', '', f.read_text(), flags=re.S)
    check(not re.search(r'\b(?:assert|float|double|sqrt|pow|log)\b|(?<!\w)(?:\d+\.\d*|\.\d+|\d+[eE][+-]?\d+)', s), f)
print("C and C++ sources", len(cc), "Python sources", len(scripts))
print("CORE_FLOATS=0")
print("BARE_ASSERTS=0")
PY
if grep -nE '\b(s''orry|admit|axiom|native_decide)\b' lean/*.lean; then exit 1; fi
echo 'Lean placeholders=0'
if find . \( -name __pycache__ -o -name '*.pyc' \) -print | grep .; then exit 1; fi
echo 'PYCACHE=0'
