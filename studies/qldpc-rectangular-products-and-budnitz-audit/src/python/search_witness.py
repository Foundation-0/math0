"""Rebuild the chosen order-13 orbit construction and verify its certificates."""
import argparse
import json
from fractions import Fraction
from pathlib import Path
import subprocess
from collections import Counter
from functools import cache
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from replay import ROOT, bitword, code, compare_file, echelon, orthogonal, rem, require
from search_audit import template


def selected():
    rows = [json.loads(line) for line in (ROOT/'results/search.jsonl').read_text().splitlines()]
    picked = [row for row in rows if row['p'] == 403 and row.get('planted_ratio') == 4]
    require(len(picked) == 1, 'missing or duplicate candidate')
    return picked[0]


def witness():
    row = selected()
    p, shifts = row['p'], row['shifts']
    A, pi = template(8, 0, shifts)
    A = [{j: s % p for j, s in r.items()} for r in A]
    D = [p*pi[j]+(-i) % p for j in range(16) for i in range(p)]

    def dual(w):
        return sorted(D[i] for i in w)

    X = [sorted(p*j + (r+s) % p for j, s in a.items()) for a in A for r in range(p)]
    Z = [dual(x) for x in X]
    # Two full orbits of <31>. The differences between columns are all 4 mod 31.
    z = [j*p + i for j, t in [(0, 0), (6, 4)] for i in range(t, p, p//13)]
    x = dual(z)

    # A 6x7 cofactor of X gives the opposite cycle after applying D.
    @cache
    def minor(J):
        if not J:
            return 1
        v = 0
        r = A[len(J)-1]
        for i, j in enumerate(J):
            if j in r:
                h = minor(J[:i]+J[i+1:])
                s = r[j]
                v ^= ((h >> s) | (h << (p-s))) & ((1 << p)-1)
        return v

    J = (0, 1, 3, 5, 8, 10, 12)
    dx = [p*j+r for i, j in enumerate(J) for r in range(p)
          if minor(J[:i]+J[i+1:]) >> r & 1]
    dz = dual(dx)
    c = dict(spec=[8, p, *shifts], X=x, Z=z, dualX=dx, dualZ=dz,
             pi=pi, rows=[sorted(a.items()) for a in A])
    return c, X, Z


def validate(c, X, Z):
    p = c['spec'][1]
    n = 16*p
    ranks = []
    bx, bz = [list(map(bitword, matrix)) for matrix in (X, Z)]
    require(all(orthogonal(x, bz) for x in bx), 'commutation')
    for side, m, a, b in [('X', X, bx, bz), ('Z', Z, bz, bx)]:
        require(len(m) == 6*p and all(len(set(r)) == len(r) == 8 for r in m), 'row degree')
        require(Counter(q for row in m for q in row) == Counter({q: 3 for q in range(n)}),
                'column degree')
        basis = echelon(a)
        ranks.append(len(basis))
        u, v = c[side], c['dual'+side]
        require(all(t and sorted(set(t)) == t and 0 <= t[0] <= t[-1] < n for t in (u, v)),
                'support')
        require(len(u) == 26 and orthogonal(bitword(u), b) and rem(bitword(u), basis),
                'logical')
        require(orthogonal(bitword(v), a) and len(set(u).intersection(v)) % 2, 'pairing')
    require(ranks == [2416, 2416] and n-sum(ranks) == 1616, 'rank')
    return n, n-sum(ranks)


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--write', action='store_true')
    ap.add_argument('--exact', type=Path)
    opts = ap.parse_args()
    c, X, Z = witness()
    n, k = validate(c, X, Z)
    cof = json.loads((ROOT/'results/search_cofactor_403.json').read_text())
    require(cof['X'] == c['dualZ'] and cof['Z'] == c['dualX'] and
            cof['min_logical_cofactor_weight'] == len(c['dualX']), 'cofactor pairing')
    path = ROOT/'data/search_witness.json'
    text = json.dumps(c, indent=1)+'\n'
    if opts.write:
        path.write_text(text)
    require(path.read_text() == text, 'certificate mismatch')
    p = c['spec'][1]
    record = json.loads((ROOT/'results/search_distance.json').read_text())
    require(record['n'] == n and record['k'] == k and record['twist'] == 0 and
            [record['w'], record['p'], *record['shifts']] == c['spec'], 'distance inputs')
    # Every column has odd degree, so no odd-weight cycle can occur.
    require(record['found'] is False and record['limit'] == 24 and record['leaves'] == 0
            and record['nodes'] > 0, 'incomplete distance search')
    if opts.exact:
        run = subprocess.run([str(opts.exact.resolve()), '24', '8', str(p), '0',
                              *map(str, record['shifts'])], text=True, check=True,
                             capture_output=True)
        require(json.loads(run.stdout) == record, 'exhaustion mismatch')
    result = code(n, k, 8, X, Z, c,
                  'Pair-partition lift with six rows, sixteen columns, period 403 and signed shifts. '
                  'Two length-13 orbits give a weight-26 logical.',
                  'pair-partition-cpm', 'https://qecchallenge.com/codes/912-234-22.json')
    compare_file(result, opts.write)
    print(json.dumps(dict(n=n, k=k, w=8, dX=26, dZ=26, ranks=[2416, 2416],
                          dual_weight=len(c['dualX']), score=str(Fraction(k*26*26, n)),
                          reran_distance=bool(opts.exact))))
