"""Recompute the overlap audit from two pinned checkouts and a portal.cpp executable."""
import csv
import gzip
import hashlib
import json
import math
import subprocess
import sys
from fractions import Fraction
from functools import cache
from pathlib import Path

@cache
def q(value):
    return Fraction(value)

def require(ok):
    if not ok:
        raise ValueError('inconsistent scheme or catalogue data')

def read(path):
    if path.suffix == '.gz':
        with gzip.open(path) as f:
            s = json.load(f)
        shape, rank = s['format'], s['rank']
        require(shape == s['n'] and rank == s['m'])
        mats = [s[x + '_sparse'] for x in 'uvw']
    else:
        s = json.loads(path.read_text())
        shape, rank = s['n'], s['m']
        require(not s['z2'])
        a, b, c = shape
        mats = []
        for x, width in zip('uvw', [a*b, b*c, a*c]):
            rows = []
            for row in s[x]:
                require(len(row) == width)
                rows.append([((i%a)*c+i//a if x == 'w' else i, t)
                             for i, t in enumerate(row) if t])
            mats.append(rows)
    for z in mats:
        require(len(z) == rank)
    return shape, rank, mats

def verify(exe, path):
    shape, rank, mats = read(path)
    den = [math.lcm(*(q(v).denominator for row in z for i, v in row)) for z in mats]
    lines = [' '.join(map(str, [*shape, rank, math.prod(den)]))]
    for term in zip(*mats):
        for row, d in zip(term, den):
            row_int = [f'{i} {q(v).numerator * (d // q(v).denominator)}' for i, v in row]
            lines.append(' '.join([str(len(row)), *row_int]))
    result = subprocess.run([exe], input='\n'.join(lines)+'\n', text=True, stdout=subprocess.PIPE,
                            check=True)
    return [rank, *den, math.prod(shape)**2, int(result.stdout), hashlib.sha256(path.read_bytes()).hexdigest()]

def main():
    he, perminov, exe = sys.argv[1:]
    header = ['file','rank','dU','dV','dW','equations','absolute_bound','sha256']
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(header)
    for root, pat in [(he,'schemes_classic_le16/*.json.gz'),
                      (he,'schemes_large/*.json.gz'),
                      (perminov,'schemes/known/avivorly/9x11x15_m948_Q.json'),
                      (perminov,'schemes/known/avivorly/12x13x13_m1265_Q.json')]:
        files = sorted(Path(root).glob(pat))
        require(len(files) == (48 if 'large' in pat else 10 if '*' in pat else 1))
        for path in files:
            writer.writerow([path.relative_to(root), *verify(exe,path)])
            sys.stdout.flush()

if __name__ == '__main__':
    main()
