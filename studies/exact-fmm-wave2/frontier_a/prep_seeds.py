#!/usr/bin/env python3
"""Optional re-extraction of the search's packed trace factors from pinned sources."""
import argparse
import gzip
from hashlib import sha256
import json
from pathlib import Path
from struct import unpack
import subprocess
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent
BASE = ('https://raw.githubusercontent.com/dronperminov/FastMatrixMultiplication/'
        '28f5876c6f31eef50c03b5f72991104df2bd1dbb/schemes/results/addition_reduced_ZT/')
KM = ('https://raw.githubusercontent.com/jakobmoosbauer/flips/'
      'e31a0a0f0d2577cee5da047ca7dcae0c61992e40/solutions/445-60-mod2.exp')
ALPHA = ('https://raw.githubusercontent.com/google-deepmind/alphatensor/'
         '1949163da3bef7e3eb268a3ac015fd1c2dbfc767/algorithms/factorizations_f2.npz')


def expand(obj):
    """Decode an addition program to row major edges (nm,mp,pn)."""
    n, m, p = obj['n']
    r = obj['m']

    def edge(key, size):
        pool = [[int(i == j) for i in range(size)] for j in range(size)]

        def form(expr):
            out = [0] * size
            for term in expr:
                for i, x in enumerate(pool[term['index']]):
                    out[i] += term['value'] * x
            return out

        for expr in obj[key + '_fresh']:
            pool.append(form(expr))
        return [form(expr) for expr in obj[key]]

    return list(zip(edge('u', n*m), edge('v', m*p), zip(*edge('w', r)), strict=True))


def pack(v):
    if not set(v) <= {-1, 0, 1} or not any(v) or len(v) > 64:
        raise ValueError('expected a nonempty ternary factor')
    return [sum(1 << i for i, x in enumerate(v) if x == s) for s in (1, -1)]


def generate(where):
    pins = json.loads((ROOT / 'sources.json').read_text())
    where.mkdir(parents=True, exist_ok=True)
    packed = {}
    for name, digest in sorted(pins.items()):
        path = where / name
        if not path.exists():
            url = {'.npz':ALPHA, '.exp':KM}.get(path.suffix, BASE + name)
            subprocess.run(['curl', '-fsSL', '--retry', '3', '-o', str(path), url], check=True)
        if sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError('source checksum failed for ' + name)
        if name.endswith('.exp'):
            rows = []
            for line in path.read_text().splitlines():
                row = []
                for group,h,w in zip(line.split('*'), (4,4,5), (4,5,4), strict=True):
                    v = [0]*(h*w)
                    for tok in group.strip('()').split('+'):
                        v[(int(tok[1])-1)*w+int(tok[2])-1] = 1
                    row.append(v)
                rows.append(row)
            label = '4x4x5_F2'
        elif name.endswith('.npz'):
            with ZipFile(path) as archive:
                raw = archive.read('4,4,4.npy')
            if b"'<i8'" not in raw[:128] or b"(3, 16, 47)" not in raw[:128]:
                raise ValueError('unexpected AlphaTensor shape')
            v = unpack('<2256q', raw[128:])
            rows = [[v[j*752+i:(j+1)*752:47] for j in range(3)] for i in range(47)]
            label = '4x4x4_F2'
        else:
            rows = expand(json.loads(path.read_bytes()))
            label = name.split('_')[0] + '_T'
        packed[label] = [[x for vec in row for x in pack(vec)] for row in rows]
    return (json.dumps(packed, sort_keys=True, separators=(',', ':')) + '\n').encode()


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cache', type=Path)
    args = parser.parse_args()
    expected = gzip.decompress((ROOT / 'seeds.json.gz').read_bytes())
    if generate(args.cache) != expected:
        raise ValueError('seed pack mismatch')
    print('All input checksums and packed coefficients match.')
