"""Run isolated positive and negative replays. Neither oracle imports this file."""
import ast
import json
import os
from pathlib import Path
from subprocess import run
import sys
from tempfile import TemporaryDirectory

if os.environ.get('CUDA_VISIBLE_DEVICES') != '' or os.environ.get('OMP_NUM_THREADS') != '2':
    raise SystemExit('set the CPU environment first')
files = ['register.py', 'dual.py']
for file in files + ['replay.py']:
    tree = ast.parse(Path(file).read_text())
    for item in ast.walk(tree):
        if isinstance(item, ast.Assert) or (isinstance(item, ast.Constant)
                                           and isinstance(item.value, (float, complex))):
            raise SystemExit('nonintegral literal or disabled check in '+file)
reference = Path('data/facts.json')
for name in files:
    previous = None
    for flags in [['-I', '-B'], ['-I', '-O', '-B'], ['-I', '-B', '-W', 'error']]:
        proc = run([sys.executable, *flags, name], capture_output=True, check=True)
        if proc.stderr or not proc.stdout or previous not in (None, proc.stdout):
            raise SystemExit('mode mismatch in '+name)
        previous = proc.stdout
    print(name, 'three matching runs', flush=True)
with TemporaryDirectory(dir='.') as directory:
    damaged = Path(directory)/'mutant.json'
    for key in ('histories', 'layers', 'order', 'polynomials', 'profile', 'signals', 'examples'):
        content = json.loads(reference.read_bytes())
        if key == 'order':
            content[key][0:2] = content[key][1::-1]
        elif key == 'polynomials':
            content[key]['2'][1] += 1
        elif key == 'examples':
            content[key][1][2][-1] -= 5
        elif key == 'profile':
            content[key][0][1][3] = 0
        elif key == 'signals':
            content[key][1][2][1] += 1
        elif key == 'layers':
            content[key][-1] -= 1
        else:
            content[key][14][10] += 1
        damaged.write_text(json.dumps(content, indent=2, sort_keys=True)+'\n')
        for name in files:
            result = run([sys.executable, '-I', '-O', '-B', name, str(damaged)],
                         capture_output=True)
            expected = b'certificate mismatch' if name == files[0] else b'inconsistent witness'
            if result.returncode != 1 or not result.stderr.rstrip().endswith(expected):
                raise SystemExit('mutation check failed for '+name+' '+key)
        print('both rejected changed', key, flush=True)
