#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
export LEAN_PATH="$work"

if [[ $# -gt 1 || ( $# == 1 && $1 != --full ) ]]; then
    echo "usage: bash verify.sh [--full]" >&2
    exit 2
fi
lean --version | grep -F 'version 4.36.0,'
lean -DwarningAsError=true -o "$work/Mixed.olean" Mixed.lean | tee "$work/report"
python3 -I -B -W error - "$work/report" <<'PY'
import ast
from pathlib import Path
import re
import sys

for f in ("oracle.py", "flags.py"):
    for x in ast.walk(ast.parse(Path(f).read_text())):
        if (isinstance(x, ast.Assert)
                or isinstance(x, ast.Constant) and isinstance(x.value, (float, complex))
                or isinstance(x, ast.Name) and x.id == 'float'):
            raise SystemExit(f"forbidden syntax in {f} on line {x.lineno}")
s = Path("Mixed.lean").read_text()
if re.findall(r"^import\s+(.*)$", s, re.M) != ["Init"] or re.search(
        r"\b(sorry|admit|axiom|native_decide)\b", s):
    raise SystemExit("source check failed")
seen = set()
for name, axioms in re.findall(r"'Mixed\.(\w+)' depends on axioms: \[([^\]]*)\]",
                               Path(sys.argv[1]).read_text()):
    if not set(axioms.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit("unexpected dependency on " + axioms)
    seen.add(name)
if seen != {"seven", "finite", "benchmark", "margin", "obstruction"}:
    raise SystemExit("missing dependency report")
PY
leanchecker -v Mixed
leanchecker -v --fresh Mixed

three_runs() {
    python3 -I -B "$@" > "$work/normal"
    python3 -I -O -B "$@" > "$work/optimised"
    python3 -I -B -W error "$@" > "$work/strict"
    cmp "$work/normal" "$work/optimised"
    cmp "$work/normal" "$work/strict"
    cat "$work/normal"
}
if [[ -n ${REFERENCE:-} ]]; then
    three_runs oracle.py "$REFERENCE"
else
    three_runs oracle.py
fi
if [[ ${1:-} == --full ]]; then
    if [[ -z ${FACTORS:-} ]]; then
        FACTORS="$work"
        curl -fsSL --retry 3 https://raw.githubusercontent.com/lluiseriksson/ramsey-k7-flag-cascade/dc9778a20f79ed56660affa17f30a622a7f49683/certificates/cert_F57_g1.json -o "$FACTORS/pairs.json"
        curl -fsSL --retry 3 https://raw.githubusercontent.com/rpinho/math-certificates/603b40c6fee0f0c8a5b6cfa2b07f6f96545fb857/c89c/round3/certificates/c6_ordered_type8.cert.xz -o "$FACTORS/sextic.xz"
    fi
    three_runs flags.py "$FACTORS"
fi
