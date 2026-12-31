#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
build="$(mktemp -d "$PWD/.verify.XXXXXXXX")"
trap 'rm -rf -- "$build"' EXIT
export TMPDIR="$build"
export LEAN_PATH="$build"
lean --version
(cd lean && lean -DwarningAsError=true -o "$build/Rigidity.olean" Rigidity.lean)
(
  cd "$build"
  "$HOME/.local/bin/leanchecker" -v Rigidity
  echo 'verbose replay passed'
  "$HOME/.local/bin/leanchecker" --fresh Rigidity
  echo 'fresh replay passed'
)
python3 -I -B - "$build" <<'PY'
import ast
import json
from pathlib import Path
import re
import subprocess
import sys

build = Path(sys.argv[1])
text = Path('lean/Rigidity.lean').read_text()
if re.findall(r'^import (.*)$', text, re.M) != ['Init']:
    raise ValueError('unexpected imports')
if re.search(r'\b(?:axiom|admit|sorry|partial|native_decide|unsafe)\b', text):
    raise ValueError('unexpected declaration or tactic')
names = re.findall(r'^(?:@\[[^]]+\] )?theorem (\S+)', text, re.M)
meta = json.loads(Path('manifest.json').read_text())
if len(names) != meta['lean_theorems'] or len(set(names)) != len(names):
    raise ValueError('theorem count mismatch')
commands = 'import Rigidity\n' + ''.join('#print axioms Rigidity.' + n + '\n' for n in names)
reply = subprocess.run(['lean', '-DwarningAsError=true', '--stdin'], cwd=build,
                       input=commands, text=True, capture_output=True, check=True)
for name, line in zip(names, reply.stdout.splitlines(), strict=True):
    key = "'Rigidity." + name + "' "
    if line == key + 'does not depend on any axioms':
        continue
    match = re.fullmatch(re.escape(key) + r'depends on axioms: \[([^]]+)\]', line)
    if not match or set(match[1].split(', ')) - {'propext', 'Classical.choice', 'Quot.sound'}:
        raise ValueError(line)
print('axiom audit passed', len(names))
tree = ast.parse(Path('scripts/check.py').read_text())
for node in ast.walk(tree):
    if isinstance(node, (ast.Assert, ast.Div)) or (
        isinstance(node, ast.Constant) and isinstance(node.value, (float, complex))
    ):
        raise ValueError(ast.dump(node))
PY
python3 -I -B scripts/check.py > "$build/normal"
python3 -I -O -B scripts/check.py > "$build/optimised"
python3 -I -B -W error scripts/check.py > "$build/strict"
cmp "$build/normal" "$build/optimised"
cmp "$build/normal" "$build/strict"
cat "$build/normal"
python3 -I -B - "$build/normal" <<'PY'
from hashlib import sha256
import json
from pathlib import Path
import sys

data = Path(sys.argv[1]).read_bytes()
meta = json.loads(Path('manifest.json').read_text())
digest = sha256(data).hexdigest()
if digest != meta['python_stdout_sha256'] or int(data.split()[-1]) != meta['python_checks']:
    raise ValueError('companion output mismatch')
print('sha256', digest)
PY
