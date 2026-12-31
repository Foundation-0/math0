#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
build=$(mktemp -d "$PWD/.replay.XXXXXXXX")
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build"
checker=${LEAN_CHECKER:-leanchecker}
modules=(Algebra DyadicRigidity KrylovHankel Witnesses CheckAxioms)
lean --version | grep -F 'version 4.36.0,'
if grep -nE '\bsorry\b|native_decide|\bpartial\b|^axiom ' ./*.lean; then
  exit 1
fi
for m in "${modules[@]}"; do
  lean -DwarningAsError=true -o "$build/$m.olean" "$m.lean" | tee "$build/$m.out"
done
python3 -I -B - "$build/CheckAxioms.out" <<'PY'
import re
import sys
from pathlib import Path
expected = set()
for module in Path('.').glob('*.lean'):
    for line in module.read_text().splitlines():
        if line.startswith('theorem '):
            expected.add('SchattenHankel.' + line.split()[1])
seen = set()
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for line in Path(sys.argv[1]).read_text().splitlines():
    m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^]]+)\]|does not depend on any axioms)", line)
    if not m or m[1] in seen or (m[2] and not set(m[2].split(', ')) <= allowed):
        raise SystemExit(line)
    seen.add(m[1])
if not seen or seen != expected:
    raise SystemExit(sorted(seen ^ expected))
print('Audited', len(seen), 'theorems')
PY
for m in "${modules[@]}"; do
  "$checker" -v "$m" < /dev/null
done
for m in "${modules[@]}"; do
  "$checker" --fresh "$m" < /dev/null
done
python3 -I -B verify.py > "$build/base"
python3 -I -O -B verify.py > "$build/opt"
python3 -I -B -W error verify.py > "$build/warn"
cmp "$build/base" "$build/opt"
cmp "$build/base" "$build/warn"
cat "$build/base"
