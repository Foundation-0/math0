"""Mask verifier. Input is one file plus its entry in sources.json."""
from pathlib import Path
import hashlib
import json
import math
import sys


def masks(n, r):
    # Next higher integer with the same number of set bits.
    x = (1 << r) - 1
    while x < (1 << n):
        yield x
        lo = x & -x
        y = x + lo
        x = y | (((x ^ y) >> 2) // lo)


def check(path, rec):
    v, k, t, b = (rec[key] for key in ('v', 'k', 't', 'b'))
    raw = path.read_bytes()
    lines = raw.splitlines()
    if len(lines) != b or not raw.endswith(b'\n'):
        raise ValueError('block count or ending')
    blocks = set()
    union = set()
    positions = list(masks(k, t))
    for row in lines:
        bits = []
        word = 0
        for token in row.split(b' '):
            p = int(token)
            if p < 0 or p >= v or str(p).encode() != token or 1 << p <= word:
                raise ValueError('point or order')
            word |= 1 << p
            bits.append(1 << p)
        if len(bits) != k or word.bit_count() != k or word in blocks:
            raise ValueError('block shape or repetition')
        blocks.add(word)
        for pattern in positions:
            sub = 0
            while pattern:
                low = pattern & -pattern
                sub |= bits[low.bit_length() - 1]
                pattern ^= low
            union.add(sub)
    tested = 0
    for target in masks(v, t):
        if target not in union:
            raise ValueError(f'uncovered mask {target}')
        tested += 1
    if tested != len(union) or tested != math.comb(v, t) or tested != rec['subsets']:
        raise ValueError('subset count')
    if hashlib.sha256(raw).hexdigest() != rec['sha256']:
        raise ValueError('witness differs')
    print(f'{v} {k} {t} {b} {tested} OK')


if __name__ == '__main__':
    base = Path(__file__).resolve().parent
    registry = json.loads((base / 'sources.json').read_bytes())['designs']
    files = {x['file']: x for x in registry}
    if not registry or len(files) != len(registry):
        sys.exit('invalid manifest')
    if len(sys.argv) == 1:
        folder = base / 'blocks'
        if set(p.name for p in folder.iterdir()) != set(files):
            sys.exit('unexpected file inventory')
        for name in sorted(files):
            check(folder / name, files[name])
    else:
        for arg in sys.argv[1:]:
            data = Path(arg)
            check(data, files[data.name])
