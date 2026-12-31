"""Rebuild the two sums, the projected tensor and all determinant coefficients."""
from fractions import Fraction
from pathlib import Path
from itertools import product
from collections import defaultdict
import json
import sys

data = Path(__file__).resolve().parents[1] / 'data'


def core():
    raw = json.loads((data / 'q444.json').read_text())
    sums = [defaultdict(Fraction), defaultdict(Fraction)]
    for term in zip(raw['U'], raw['V'], raw['W']):
        a,b,c = [[Fraction(v) for v in row] for row in term]
        out = sums[int(any(v.denominator>1 for v in a+b+c))]
        for i,j,k in product(range(16),repeat=3):
            if a[i] and b[j] and c[k]:
                out[i,j,k] += a[i]*b[j]*c[k]
    a,b = sums
    for i,j,k in product(range(16),repeat=3):
        correct = int(i%4==j//4 and j%4==k//4 and k%4==i//4)
        if correct-a[i,j,k]!=b[i,j,k] or b[i,j,k].denominator!=1:
            raise ArithmeticError('scheme mismatch')
    # Select independent rows by exact elimination in original order.
    pivots = []
    for mode in range(3):
        basis = {}
        keep = []
        for i in range(16):
            v = [b[key] for key in product(range(16),repeat=3) if key[mode]==i]
            for j,u in basis.items():
                if v[j]:
                    v = [x-v[j]*y for x,y in zip(v,u)]
            if any(v):
                j = next(h for h,x in enumerate(v) if x)
                basis[j] = [x/v[j] for x in v]
                keep.append(i)
        pivots.append(keep)
    return [[[int(b[i,j,k]) for k in pivots[2]] for j in pivots[1]] for i in pivots[0]]


def polynomial(t,mode):
    def entry(i,j,k):
        indices = [j,k]
        indices.insert(mode,i)
        a,b,c = indices
        return t[a][b][c]
    # Each exponent occupies four bits. Expand minors by their final row.
    minors = {0:{0:1}}
    for j in range(8):
        new = defaultdict(lambda:defaultdict(int))
        for mask,poly in minors.items():
            for k in range(8):
                if mask >> k & 1:
                    continue
                dest = new[mask | (1 << k)]
                sign = (-1)**((mask >> k).bit_count())
                for i in range(8):
                    value = sign*entry(i,j,k)
                    if value:
                        for e,x in poly.items():
                            dest[e+(1 << (4*i))] += x*value
        minors = new
    return {format(e,'08x')[::-1]:v for e,v in minors[255].items() if v}


if __name__ == '__main__':
    dest = Path(sys.argv[1])
    dest.mkdir(exist_ok=True)
    tensor = core()
    (dest/'core.json').write_text(json.dumps(tensor)+'\n')
    for m in range(3):
        coeff = polynomial(tensor,m)
        print(m, len(coeff))
        (dest/f'det{m}.json').write_text(json.dumps(coeff,sort_keys=True)+'\n')
