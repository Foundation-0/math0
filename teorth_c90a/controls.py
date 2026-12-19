"""Reject altered inputs and broken steps. Run lower/controls48.py separately."""
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path
from tempfile import TemporaryDirectory
import json

root = Path(__file__).resolve().parent
check = run_path(str(root / 'check.py'))
oracle = run_path(str(root / 'oracle.py'))
smooth = run_path(str(root / 'smooth.py'))
perturb = run_path(str(root / 'perturb.py'))
tilt = run_path(str(root / 'tilt.py'))
source = check['PARENT']
rejected = []


def reject(label, f, *args):
    try:
        f(*args)
    except ValueError:
        rejected.append(label)
    else:
        raise RuntimeError('accepted ' + label)


def run():
    c = json.loads(source.read_bytes())
    with TemporaryDirectory() as directory:
        bad = Path(directory) / 'bad'
        for label, old, new in [('distortion', b'420361', b'420362'),
                                ('cutoff', b'13100', b'13099'),
                                ('smooth range', b'10000000000', b'10000000001')]:
            data = source.read_bytes()
            if old not in data:
                raise RuntimeError('missing mutation')
            bad.write_bytes(data.replace(old, new, 1))
            reject(label, smooth['parameters'], bad, 13100)
            reject(label+' oracle', run_path(str(root/'perturb_oracle.py'))['evaluate'], bad)
        for name, reader in [('arb', oracle['endpoint']), ('mpfr', check['parent'])]:
            payload = (root / (name + '.txt')).read_bytes()
            bad.write_bytes(payload.replace(b'20114925882213', b'20114925882212', 1))
            reject(name+' dyadic', reader, bad)
    for key, n in [('delta_tail_num', 0), ('delta_tail_num', 990), ('pi_P1', 664578)]:
        reject(key+str(n), check['tail'], {**c, key: n})
    reject('zero first delta', smooth['tables'], {**c, 'deltas_num': [0]}, 13100)
    reject('above fibre cap', smooth['tables'], {**c, 'deltas_num': [990000]}, 13100)
    reject('missing primes', smooth['tables'], {**c, 'deltas_num': [65000]}, 13100)
    reject('negative tilted mass', tilt['factor'], {1009: (1008, 1009)})
    rows = perturb['schedule'](c)
    reject('tilt block size', tilt['factor'], {p: v for p, v in rows.items() if p != 1009})
    reject('unconditioned factor', perturb['savings'], {53: (1, 10)}, 53, 59, F(1, 10), [2, 3])
    u, t = check['parent'](root / 'mpfr.txt')
    law = smooth['prices'](13100, c['P0'])[2]
    check['tail_credit'](c, rows, law, t)
    reject('lowered printed majorant', check['tail_credit'], c, rows, law, t*(1-F(1, 10**9)))
    reject('raised first distortion', check['tail_credit'], c, rows | {37: (rows[37][0]+1, rows[37][1])}, law, t)
    good = [u, t, F('0.218636'), F('0.000088465441'), F('0.000335173961')]
    check['finish'](*good)
    for index, value in enumerate([F(1), F(0), F(1), F(0), F(1, 1000)]):
        changed = good.copy()
        changed[index] = value
        reject('final term '+str(index), check['finish'], *changed)
    print('rejected', len(rejected), 'upper controls')


if __name__ == '__main__':
    run()
