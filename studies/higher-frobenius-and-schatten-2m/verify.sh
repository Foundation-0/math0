#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
build=$(mktemp -d "$PWD/.replay.XXXXXXXX")
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build"
checker=${LEAN_CHECKER:-"$HOME/.local/bin/leanchecker"}
modules=(IntegerPolynomials Frobenius Density TowerClasses TreeLaw Lifting Trace DyadicCycles MomentBounds Equality CheckAxioms)
lean --version | grep -F 'version 4.36.0,'
for m in "${modules[@]}"; do
  lean -DwarningAsError=true -o "$build/$m.olean" "$m.lean" | tee "$build/$m.out"
done
python3 -I -B - "$build/CheckAxioms.out" <<'PY'
import re
import sys
from pathlib import Path
expected = set()
for module in Path('.').glob('*.lean'):
    namespace = ''
    for line in module.read_text().splitlines():
        if line.startswith('namespace '):
            namespace = line.split()[1] + '.'
        if line.startswith('theorem '):
            expected.add(namespace + line.split()[1])
seen = set()
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for line in Path(sys.argv[1]).read_text().splitlines():
    m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^]]+)\]|does not depend on any axioms)", line)
    if not m or m[1] in seen or (m[2] and not set(m[2].split(', ')) <= allowed):
        raise SystemExit(line)
    seen.add(m[1])
if not seen or seen != expected:
    raise SystemExit(sorted(seen ^ expected))
print('Audited', len(seen), 'public theorems')
PY
for m in "${modules[@]}"; do
  "$checker" -v "$m"
done
for m in "${modules[@]}"; do
  printf '%s\n' "$m"
done | xargs -P "${REPLAY_JOBS:-2}" -n 1 "$checker" --fresh
python3 -I -B verify.py > "$build/base"
python3 -I -O -B verify.py > "$build/opt"
python3 -I -B -W error verify.py > "$build/warn"
cmp "$build/base" "$build/opt"
cmp "$build/base" "$build/warn"
cat "$build/base"
