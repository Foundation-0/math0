"""Run the finite checks and insist on deliberate rejection of each invalid input."""
import ast
import copy
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
BASE = HERE / 'certificate.json'
MODES = (('-I', '-B'), ('-I', '-O', '-B'), ('-I', '-B', '-W', 'error'))


def mutations():
    truth = json.loads(BASE.read_bytes())
    edits = [
        ('zero excluded', ('gaps',0), [0,1]),
        ('negated extremum', ('gaps',4,0), -1),
        ('nonreduced gap', ('gaps',3), [2,24]),
        ('smaller lattice point', ('gaps',4), [1,60]),
        ('larger attainable error', ('gaps',6), [1,30]),
        ('false record on plateau', ('gaps',5), [1,60]),
        ('wrong late denominator', ('gaps',31,1), 125215201),
        ('false last plateau', ('gaps',31), [1,12209400]),
        ('truncated gap list', ('gaps',), truth['gaps'][:-1]),
        ('empty prime list', ('lifts',0,1), []),
        ('duplicate prime', ('lifts',1,1,0), 47),
        ('composite', ('lifts',2,1,0), 189),
        ('prime in core', ('lifts',0,1,0), 3),
        ('cutoff too small', ('lifts',2,0), 7),
        ('zero numerator', ('lifts',0,2), 0),
        ('perturbed CRT target', ('lifts',3,2), 7),
        ('oversized numerator', ('lifts',1,2), 10**40),
        ('repeated denominator', ('lifts',0,3,1), 2),
        ('illegal denominator zero', ('lifts',1,3,0), 0),
        ('missing dyadic term', ('lifts',3,3), truth['lifts'][3][3][1:]),
        ('missing prime term', ('lifts',2,3), truth['lifts'][2][3][:-1]),
        ('oversize core', ('lifts',0,3,-1), 2**16),
        ('foreign prime', ('lifts',1,3,-1), 401),
        ('weight sign', ('rows',4,1), -2),
        ('degree', ('rows',0,0), 5),
        ('out of range support', ('rows',14), [1,1,1,0,0,0]),
        ('preserve degree wrong profile', ('rows',0), [3,5,2,2,0,2]),
        ('preserve degree wrong form', ('rows',12), [7,6,3,1,1,3]),
        ('truncated rows', ('rows',), truth['rows'][:14]),
        ('lost step', ('steps',), truth['steps'][1:]),
        ('move transition', ('steps',10,0), 1),
        ('premature wildcard', ('steps',15,1), 3),
        ('false cost too low', ('steps',9,2), 196),
        ('false cost too high', ('steps',21,2), 297),
        ('stale final value', ('steps',44,2), 375),
        ('crossed events', ('steps',), truth['steps'][:10]+truth['steps'][10:12][::-1]+truth['steps'][12:]),
        ('rate digit', ('rate',0), 2031810),
        ('zero divisor', ('rate',1), 0),
        ('boolean disguised as one', ('gaps',0,1), True),
        ('string weight', ('rows',6,1), '10'),
        ('null value', ('steps',4,1), None)
    ]
    for label, address, replacement in edits:
        bad = copy.deepcopy(truth)
        obj = bad
        for key in address[:-1]:
            obj = obj[key]
        obj[address[-1]] = replacement
        if bad == truth and label != 'boolean disguised as one':
            raise RuntimeError('ineffective control '+label)
        yield label, json.dumps(bad)
    raw = BASE.read_text()
    yield 'ambiguous duplicate key', '{"rate": [3, 4],'+raw[1:]
    yield 'unexpected result flag', '{"pass": true,'+raw[1:]
    yield 'noninteger JSON syntax', raw.replace('[1, 1]', '[1.0, 1]', 1)
    yield 'nonfinite token', raw.replace('[1, 1]', '[NaN, 1]', 1)
    yield 'trailing data', raw+'[]'


def run(tool, args, path, invalid):
    cmd = ['timeout', '-k', '5', '45', sys.executable, *args, str(HERE/tool), str(path)]
    attempt = subprocess.run(cmd, capture_output=True, text=True, check=False)
    if invalid:
        good = attempt.returncode == 1 and attempt.stderr.startswith('REJECT ') and not attempt.stdout
    else:
        good = attempt.returncode == 0 and attempt.stdout == 'PASS\n' and not attempt.stderr
    if not good:
        raise RuntimeError((cmd, attempt.returncode, attempt.stdout, attempt.stderr))
    return attempt.returncode, attempt.stdout, attempt.stderr


def main():
    for source in HERE.rglob('*.py'):
        tree = ast.parse(source.read_text())
        for node in ast.walk(tree):
            if isinstance(node, ast.Assert) or (isinstance(node, ast.Constant)
                                                and type(node.value) in (float, complex)):
                raise ValueError((source, node.lineno))
    controls = list(mutations())
    print('SHA256', hashlib.sha256(BASE.read_bytes()).hexdigest())
    print('Python', sys.version.split()[0], 'Controls', len(controls))
    with TemporaryDirectory(dir=HERE) as tmp:
        bad = Path(tmp) / 'bad.json'
        for oracle in ('oracle_a.py','oracle_b.py'):
            baseline = None
            for mode in MODES:
                log = [run(oracle, mode, BASE, False)]
                for label, text in controls:
                    bad.write_text(text)
                    try:
                        log.append(run(oracle, mode, bad, True))
                    except RuntimeError as exc:
                        raise RuntimeError(label) from exc
                if baseline is not None and log != baseline:
                    raise RuntimeError('output differs by interpreter mode')
                baseline = log
                print(oracle, *mode, 'PASS', len(controls), 'rejected')
    expected = (HERE / 'lattice.log').read_bytes()
    for args in MODES:
        cmd = ['timeout', '-k', '5', '60', sys.executable, *args, str(HERE/'lattice.py')]
        experiment = subprocess.run(cmd, capture_output=True, check=True)
        if experiment.stdout != expected or experiment.stderr:
            raise RuntimeError('lattice trace changed')
    print('Exact lattice experiment matches in all three modes')
    if any(HERE.rglob('__pycache__')) or any(HERE.rglob('*.pyc')):
        raise RuntimeError('bytecode present')
    print('R4_PARITY=3/3 CORE_FLOATS=0 BARE_ASSERTS=0 PYCACHE=0')
    print('Controls checked by both oracles in each mode')
    for i, (label, _) in enumerate(controls, 1):
        print(i, label)


if __name__ == '__main__':
    main()
