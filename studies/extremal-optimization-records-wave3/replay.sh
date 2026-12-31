#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
work=$(mktemp -d "$PWD/.replay.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT

python3 -I -B verify.py > "$work/plain"
python3 -I -O -B verify.py > "$work/optimized"
python3 -I -B -W error verify.py > "$work/strict"
cmp "$work/plain" "$work/optimized"
cmp "$work/plain" "$work/strict"
cat "$work/plain"
(
  cd "$work"
  sha256sum plain
)

export LEAN_PATH="$work"
lean --version | grep -F 'version 4.36.0,'
lean -DwarningAsError=true -o "$work/SignedWindow.olean" SignedWindow.lean | tee "$work/audit"
python3 -I -B - "$work/audit" <<'PY'
import ast
from pathlib import Path
import re
import sys

for node in ast.walk(ast.parse(Path('verify.py').read_text())):
    if isinstance(node, ast.Assert) or (isinstance(node, ast.Constant)
                                      and isinstance(node.value, (float, complex))):
        raise SystemExit("inexact literal or assertion")
source = Path("SignedWindow.lean").read_text()
expected = re.findall(r"^theorem (\w+)", source, flags=re.M)
allowed = {"propext", "Classical.choice", "Quot.sound"}
seen = []
for line in Path(sys.argv[1]).read_text().splitlines():
    m = re.fullmatch(r"'SignedWindow\.(\w+)' (?:does not depend on any axioms|depends on axioms: \[(.+)\])", line)
    if not m or (m[2] and not set(m[2].split(", ")) <= allowed):
        raise SystemExit("unexpected output "+line)
    seen.append(m[1])
if not seen or seen != expected:
    raise SystemExit("incomplete theorem audit")
print(len(seen), "theorems checked")
PY
cd "$work"
"$HOME/.local/bin/leanchecker" -v SignedWindow
"$HOME/.local/bin/leanchecker" --fresh SignedWindow
