"""Lift a binary witness through 4 and 8 using linear corrections and unit scalings."""
import json
from itertools import product
from pathlib import Path
import sys

target = json.loads((Path(__file__).resolve().parents[1]/'data'/'core.json').read_text())
coords = list(product(range(8),repeat=3))
goal = [target[i][j][k] for i,j,k in coords]


def vectors(row):
    return row[:8],row[8:16],row[16:]


def contract(rows):
    factors = list(map(vectors,rows))
    return [sum(x[i]*y[j]*z[k] for x,y,z in factors) for i,j,k in coords]


def normalise(rows,mod):
    result = []
    for a,b,c in map(vectors,rows):
        u,v = [next(x for x in row if x%2) for row in (a,b)]
        result.append([(x*s)%mod for row,s in ((a,pow(u,-1,mod)),(b,pow(v,-1,mod)),(c,u*v))
                       for x in row])
    return result


def linear_solver(seed):
    # In each term fix the first odd entry of the first two factors.
    # Gaussian elimination stores a representation of each pivot column.
    pivots, kernel = {},[]
    for r,(a,b,c) in enumerate(map(vectors,seed)):
        fixed = [a.index(1),8+b.index(1)]
        for j in range(24):
            if j in fixed:
                continue
            mode,index = divmod(j,8)
            d = [a,b,c]
            d[mode] = [int(i==index) for i in range(8)]
            x,y,z = d
            col = sum((x[h]*y[i]*z[k])<<l for l,(h,i,k) in enumerate(coords))
            coeff = 1<<(24*r+j)
            while col and col.bit_length() in pivots:
                u,v = pivots[col.bit_length()]
                col ^= u
                coeff ^= v
            if col:
                pivots[col.bit_length()] = col,coeff
            else:
                kernel.append(coeff)
    shifts = [0]
    for v in kernel:
        shifts += [x^v for x in shifts]

    def children(rows,mod):
        rhs = 0
        for i,(x,y) in enumerate(zip(goal,contract(rows))):
            if (x-y)%mod:
                raise ValueError('input mismatch')
            rhs |= (((x-y)//mod)&1)<<i
        corr = 0
        while rhs:
            if rhs.bit_length() not in pivots:
                return
            u,v = pivots[rhs.bit_length()]
            rhs ^= u
            corr ^= v
        for shift in shifts:
            mask = shift^corr
            yield [[x+mod*((mask>>(24*r+j))&1) for j,x in enumerate(row)]
                   for r,row in enumerate(rows)]
    return children


def small(row,mod):
    def units():
        for u,v in product(range(1,mod,2),repeat=2):
            w = pow(u*v,-1,mod)
            yield [(s*x+mod//2)%mod-mod//2
                   for vec,s in zip(vectors(row),(u,v,w)) for x in vec]
    return min(units(),key=lambda a:sum(x*x for x in a))


def recover(seed):
    children = linear_solver(seed)
    candidates = []
    for first in children(normalise(seed,2),2):
        for second in children(first,4):
            z = [small(row,8) for row in second]
            if contract(z)==goal:
                candidates.append(z)
    return min(candidates,key=lambda z:sum(x*x for row in z for x in row))


if __name__ == '__main__':
    lines = Path(sys.argv[1]).read_text().splitlines()
    binary = [list(map(int,line.split())) for line in lines]
    for row in recover(binary):
        print(*row)
