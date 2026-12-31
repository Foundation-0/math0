"""Rebuild records and witness JSON from public certificates and four-circulant designs."""
import csv
import hashlib
import json
from itertools import combinations_with_replacement
from pathlib import Path
import re
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent
OUT = HERE.parent / 'results' / 'maxdet'
BASE = 'https://raw.githubusercontent.com/daniel-munro/leaps-in-bounds/main/certificates/hadamard-maxdet/'


def goethals_seidel(m):
    # Find four sequences with joint periodic autocorrelation zero away from zero.
    patterns = {}
    for mask in range(1 << (m-1)):
        x = [1-2*((mask >> j) & 1) for j in range(m)]
        paf = tuple(sum(x[i]*x[(i+k)%m] for i in range(m)) for k in range(1, m//2+1))
        patterns.setdefault(paf, x)
    pairs = {}
    for a, b in combinations_with_replacement(patterns, 2):
        s = tuple(r+t for r, t in zip(a, b))
        opposite = tuple(-j for j in s)
        pairs[s] = (a, b)
        if opposite in pairs:
            data = [patterns[t] for t in (a, b, *pairs[opposite])]
            break
    else:
        raise ValueError("no Goethals-Seidel array")
    # For each signed entry u, use block |u| with the indicated sign.
    signs = [[1, 2, 3, 4], [-2, 1, -4, 3], [-3, 4, 1, -2], [-4, -3, 2, 1]]
    def entry(i, j):
        r, c = i//m, j//m
        u = signs[r][c]
        t = j-i if r == c else (-j-i if not r or not c else j+i)
        return data[abs(u)-1][t % m] * (1 if u > 0 else -1)
    return [''.join('+' if entry(i, j) == 1 else '-' for j in range(4*m)) for i in range(4*m)]


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    with (HERE/'sources.csv').open() as f:
        sources = {int(x['n']): x for x in csv.DictReader(f)}
    with (HERE/'records.csv').open('w', newline='') as f:
        writer = csv.writer(f, lineterminator='\n')
        writer.writerow(['n', 'best', 'source'])
        for n in range(1, 46):
            if n % 4:
                rec = sources[n]
                url = BASE + rec['file']
                cached = HERE/'tmp'/rec['file']
                if cached.exists():
                    data = cached.read_bytes()
                else:
                    with urlopen(url, timeout=20) as response:
                        data = response.read()
                if hashlib.sha256(data).hexdigest() != rec['sha256']:
                    raise ValueError(f"certificate {n} differs from fetched source")
                src = data.decode()
                mat = re.findall('^    ([+-]+)$', src, re.M)
                det = int(re.search('^value: ([0-9]+)$', src, re.M)[1])
            else:
                mat = goethals_seidel(n//4)
                det = n**(n//2)
                url = 'https://arxiv.org/abs/2104.06756'
            if len(mat) != n or any(len(row) != n for row in mat):
                raise ValueError(f"bad matrix order {n}")
            writer.writerow([n, det, url])
            doc = dict(kind='maxdet', n=n, matrix=mat, det=det, best=det, source=url, verdict='N0')
            (OUT/f'{n}.json').write_text(json.dumps(doc, indent=2)+'\n')


if __name__ == '__main__':
    main()
