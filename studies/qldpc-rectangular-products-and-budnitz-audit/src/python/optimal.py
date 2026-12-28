"""A sharp score for the four-parameter family, using its rank defect."""
import json
import sys
from pathlib import Path
from fractions import Fraction
from functools import cache
from itertools import combinations
sys.path.insert(0, str(Path(__file__).resolve().parent))
from replay import ROOT, require, six, matrices, echelon, cap, bitword, orthogonal, rem, code, compare_file


def make():
    p, a = 155, [25,147,1,80]
    X,Z,D = matrices(6,p,*a)
    bx,bz = [list(map(bitword,M)) for M in (X,Z)]
    B,C = echelon(bx),echelon(bz)
    require(len(B)==len(C)==1235 and all(orthogonal(u,bz) for u in bx), 'rank or CSS')
    z = sorted(j*p+r%p for j,r in cap(*a))
    x = sorted(D[q] for q in z)
    require(len(set(z))==23 and rem(bitword(z),C) and rem(bitword(x),B), 'logical')
    require(orthogonal(bitword(z),bx) and orthogonal(bitword(x),bz), 'kernel')
    A = [dict(row) for row in six(*a)[0]]

    @cache
    def minor(J):
        if not J:
            return 1
        v = 0
        row = A[len(J)-1]
        for i,j in enumerate(J):
            if j in row:
                r = minor(J[:i]+J[i+1:])
                s = row[j]%p
                v ^= ((r >> s) | (r << (p-s))) & ((1<<p)-1)
        return v

    for J in combinations(range(18),9):
        pieces = [minor(J[:i]+J[i+1:]) for i in range(9)]
        if not 0 < sum(v.bit_count() for v in pieces) <= 32:
            continue
        for t in range(p):
            dx = sorted(j*p+(r+t)%p for j,v in zip(J,pieces) for r in range(p) if v>>r & 1)
            if len(set(x)&set(dx))%2:
                dz = sorted(D[q] for q in dx)
                require(orthogonal(bitword(dx),bx) and orthogonal(bitword(dz),bz), 'duals')
                return dict(spec=[6,p,*a], X=x,Z=z,dualX=dx,dualZ=dz), X, Z
    raise ValueError('no short dual')


if __name__=='__main__':
    cert,X,Z = make()
    f = ROOT/'data/optimal.json'
    write = sys.argv[1:]==['--write']
    if write:
        f.write_text(json.dumps(cert,indent=1)+'\n')
    require(json.loads(f.read_text())==cert,'optimal certificate')
    record = code(2790,320,6,X,Z,cert,'Rank defect five per sector. Period 155 and shifts [25,147,1,80].',
                  'pair-partition-cpm','https://qecchallenge.com/codes/972-108-23.json')
    compare_file(record,write)
    result = list(map(int,(ROOT/'results/defect155.txt').read_text().splitlines()[-1].split()))
    require(result[1:5]==cert['spec'][2:] and result[-1]==-1, 'distance exclusion inputs')
    print('2790 320 23 1235 1235', Fraction(320*529,2790), result[-2])
