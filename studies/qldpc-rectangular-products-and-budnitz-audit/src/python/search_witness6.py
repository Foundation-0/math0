"""Verify weight-six logicals with the parity of five whole column blocks."""

from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path
import argparse
import json
import subprocess
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))

from replay import ROOT, bitword, code, compare_file, echelon, orthogonal, rem, require
from search_audit import template


def build(second=False):
    p = 185
    if second:
        args = [78, 170, 98, 72, 126, 107]
        b, c, d, e, u, v = args
        require((b+3*d+e) % 37 == (c+u) % 37 == 0, 'orbit equations')
        residues = [0, -d, u-v, u+d+e-v, e]
        orbits = [(j, z % 37) for j, z in zip([2, 9, 10, 27, 28], residues)]
        blocks = [0, 7, 12, 28, 31]
    else:
        args = [86, 164, 135, 75, 180, 3]
        b, c, d, e, u, v = args
        require((b+d+e) % 37 == (c-2*d+u) % 37 == 0, 'orbit equations')
        residues = [0, u, u-d-v, u+d+e-v, e]
        orbits = [(j, z % 37) for j, z in zip([2, 4, 19, 27, 28], residues)]
        blocks = [1, 6, 13, 29, 30]
    A, pi = template(6, 1, args)
    rows = [sorted((j, s % p) for j,s in row.items()) for row in A]
    D = [p*pi[j] + (-r) % p for j in range(36) for r in range(p)]
    def dual(word):
        return sorted(D[q] for q in word)
    X = [sorted(j*p+(r+s) % p for j,s in row) for row in rows for r in range(p)]
    Z = [dual(x) for x in X]
    z = [j*p+r for j,s in orbits for r in range(s, p, 37)]
    cert = dict(spec=[6,p,*args], pi=pi, rows=rows, X=dual(z), Z=z,
                blocksX=blocks, blocksZ=sorted(pi[j] for j in blocks))
    return cert, X, Z


# Trace of the fifth power of H_X H_X^T - 6I over the integers.
# Translation lets one start at residue zero in each check block.
def moments(A, p, power=5):
    by_col = defaultdict(list)
    for i, row in enumerate(A):
        for j, s in row:
            by_col[j].append((i, s))
    adj = [[(l, (s-t) % p) for j, s in row for l, t in by_col[j] if l != i]
           for i, row in enumerate(A)]
    sums = [0]*power
    for root in range(len(adj)):
        frontier = {(root, 0): 1}
        for r in range(power):
            new = defaultdict(int)
            for (u, d), val in frontier.items():
                for v, e in adj[u]:
                    new[v, (d+e) % p] += val
            frontier = new
            sums[r] += p*frontier[root, 0]
    return sums


def validate(cert, X, Z):
    p = cert['spec'][1]
    n = p*36
    ranks = []
    bx, bz = [list(map(bitword, matrix)) for matrix in (X, Z)]
    require(all(orthogonal(x, bz) for x in bx), 'commutation')
    for side, m, a, b in [('X', X, bx, bz), ('Z', Z, bz, bx)]:
        require(len(m) == 16*p and all(len(set(r)) == len(r) == 6 for r in m), 'row degree')
        cols = Counter(q for row in m for q in row)
        require(set(cols) == set(range(n)) and set(cols.values()) == {2,3}, 'column degree')
        basis = echelon(a)
        ranks.append(len(basis))
        u = cert[side]
        require(u and sorted(set(u)) == u and 0 <= u[0] <= u[-1] < n, 'support')
        require(len(u) == 25 and orthogonal(bitword(u), b) and rem(bitword(u), basis),
                'logical')
        v = [p*j+r for j in cert['blocks'+side] for r in range(p)]
        require(orthogonal(bitword(v), a) and len(set(u).intersection(v)) % 2, 'projection')
    require(ranks == [2960, 2960] and n-sum(ranks) == 740, 'rank')
    return n, n-sum(ranks)


def check(opts, second):
    suffix = "-b" if second else ""
    c, X, Z = build(second)
    batches = (ROOT/'results/orbits.txt').read_text().splitlines()
    t = 2+int(second)
    case, kept, _, _, *picked = map(int, batches[t].split())
    require(t == case and 0 < kept <= 10000 and picked == c['spec'][2:], 'screen mismatch')
    n, k = validate(c, X, Z)
    trace = moments(c['rows'], 185)[-1]
    require(trace == (2749100 if second else 2765750), 'check walk count')
    path = ROOT/f'data/search_witness6{suffix}.json'
    text = json.dumps(c, indent=1)+'\n'
    if opts.write:
        path.write_text(text)
    require(path.read_text() == text, 'certificate mismatch')
    record = json.loads((ROOT/f'results/search_distance6{suffix}.json').read_text())
    require(record['n'] == n and record['k'] == k and record['twist'] == 1 and
            [record['w'], record['p'], *record['shifts']] == c['spec'], 'distance inputs')
    require(record['found'] is False and record['limit'] == 24 and record['leaves'] == 0
            and record['nodes'] > 0, 'incomplete distance search')
    if opts.exact:
        run = subprocess.run([str(opts.exact.resolve()), '24', '6', '185', '1',
                              *map(str, record['shifts'])], text=True, check=True,
                             capture_output=True)
        require(json.loads(run.stdout) == record, 'exhaustion mismatch')
    result = code(n, k, 6, X, Z, c,
                  'Pair-partition lift with sixteen rows, thirty-six columns, period 185 and '
                  'signed shifts. Five orbits of length five give a weight-25 logical.',
                  'pair-partition-cpm', 'https://qecchallenge.com/codes/972-108-23.json')
    compare_file(result, opts.write, f'6660-740-25{suffix}.json')
    print(json.dumps(dict(shifts=c['spec'][2:], trace5=trace, n=n, k=k, w=6, dX=25, dZ=25, ranks=[2960, 2960],
                          score=str(Fraction(k*25*25, n)), reran_distance=bool(opts.exact))))


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--write', action='store_true')
    parser.add_argument('--exact', type=Path)
    opts = parser.parse_args()
    check(opts, False)
    check(opts, True)
