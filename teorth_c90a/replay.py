"""Run both proofs and the adversarial cases with identical isolated outputs."""
from hashlib import sha256
from pathlib import Path
import ast
import os
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
PINS = {
    'tree.dat': '0a686c25853330b9bacc8ccb9aab80fbe935a3055cc49d8dcfeb51c3fcb9e258',
    'orders.txt': '386229d2c330eae2377ec5401f370b97797e0ca368ec65f68bfd36792bd36041',
    'core.lrat.gz': '322de84dafd6962e5af9b3f4f096ed68e11de98078d129b5b3510fe4070d13c3',
    'full.cnf.gz': 'eeac06e8b781d4ed92844a445e5e6b300e58f1b23b761b2d7c48d6637e497941',
}


def validate():
    for path in ROOT.rglob('*.py'):
        for node in ast.walk(ast.parse(path.read_bytes())):
            if isinstance(node, ast.Assert):
                raise ValueError(f'assert statement in {path.name}')
            if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
                raise ValueError(f'inexact literal in {path.name}')
            if isinstance(node, ast.Call) and getattr(node.func, 'id', '') == 'float':
                raise ValueError(f'float call in {path.name}')
    if any(ROOT.rglob('*.pyc')) or any(ROOT.rglob('__pycache__')):
        raise ValueError('unexpected bytecode')


def main(data):
    validate()
    for filename, digest in PINS.items():
        if sha256((data / filename).read_bytes()).hexdigest() != digest:
            raise ValueError(f'wrong {filename}')
    jobs = [['check.py'], ['oracle.py'], ['controls.py']]
    jobs.extend([[f'lower/{name}.py', data] for name in
                 ('audit48', 'controls48', 'obstruction48', 'quotient48', 'fibre')])
    first = None
    for mode in (['-I', '-B'], ['-I', '-O', '-B'], ['-I', '-B', '-W', 'error']):
        output = b''
        for job in jobs:
            result = subprocess.check_output([sys.executable, *mode, *job], cwd=ROOT,
                                             env=dict(os.environ, PYCACHE='0'))
            if first is None:
                print(result.decode(), end='', flush=True)
            output += result
        if first is None:
            first = output
        if first != output:
            raise ValueError("different output in " + str(mode))
        print(*mode, sha256(output).hexdigest(), flush=True)
    validate()


if __name__ == '__main__':
    main(Path(sys.argv[1]).resolve())
