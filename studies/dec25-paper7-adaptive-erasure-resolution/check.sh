#!/usr/bin/env bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
if test "$#" -gt 0; then export PAPER_SOURCE="$(realpath "$1")"; else unset PAPER_SOURCE; fi
cd "$(dirname "$0")"
python3 -I -B - <<'PY'
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import ast
import json
import os
import subprocess
import sys


def confirm(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def run(args):
    return subprocess.run([sys.executable, *args], check=True, capture_output=True).stdout


for path in sorted(Path('.').glob('*.py')):
    tree = ast.parse(path.read_text(encoding='utf8'))
    for node in ast.walk(tree):
        confirm(not isinstance(node, ast.Assert), f'{path} contains an assertion')
        if isinstance(node, ast.Constant):
            confirm(not isinstance(node.value, float), f'{path} contains a float')
        if isinstance(node, ast.ImportFrom):
            confirm(not node.level and node.module in sys.stdlib_module_names, 'nonstandard import')
        if isinstance(node, ast.Import):
            confirm(all(m.name in sys.stdlib_module_names for m in node.names), 'nonstandard import')
print('PASS Python source checks, no assertions, no float literals, standard library only')
reference = Path('receipt.json').read_bytes()
for flags in ('-I -B', '-I -O -B', '-I -B -W error'):
    observed = run([*flags.split(), 'verify_paper7_seam.py'])
    confirm(observed == reference, 'mismatch for '+flags)
    result = run([*flags.split(), 'independent_check.py']).decode().strip()
    print('python3', flags, sha256(observed).hexdigest(), result)
with TemporaryDirectory() as tmp:
    fake = json.loads(reference)
    fake['scaling'][0]['cases'][0]['lost'] = '0'
    changed = Path(tmp)/'altered.json'
    changed.write_text(json.dumps(fake, sort_keys=True, indent=2)+'\n', encoding='ascii')
    test = subprocess.run([sys.executable, '-I', '-B', 'independent_check.py', str(changed)],
                          capture_output=True)
    confirm(test.returncode != 0 and b'certificate differs' in test.stderr, 'negative control')
    print('PASS independent checker rejects altered external receipt')
    if 'PAPER_SOURCE' in os.environ:
        source = Path(os.environ['PAPER_SOURCE'])
        run(['-I','-B','extract_source.py',str(source),tmp])
        for filename in ('source_lines.txt', 'references.tsv'):
            confirm((Path(tmp)/filename).read_bytes() == Path(filename).read_bytes(), filename)
        raw = source.read_bytes().splitlines(keepends=True)
        for entry in Path('source_lines.txt').read_bytes().splitlines(keepends=True):
            number, text = entry.split(b'\t',1)
            confirm(text == raw[int(number)-1], 'source line '+number.decode())
        print('PASS exact numbered lines and reference table reproduced from TeX')
PY
