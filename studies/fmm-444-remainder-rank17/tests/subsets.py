"""Exhaust subsets of the nonintegral outer products in each input."""
from fractions import Fraction
from itertools import product
from math import lcm
from pathlib import Path
import json


def require(ok):
    if not ok:
        raise ArithmeticError('subset certificate')


def selections(rows):
    # All entries are scaled by 8. Add the terms first visible at each
    # successive bit. Solve the affine system by row operations on masks.
    group = {1:[],2:[],4:[]}
    for i,row in enumerate(rows):
        v = next(d for d in (1,2,4) if any(x&d for x in row))
        group[v].append(i)
    states = [((),[0]*len(rows[0]))]
    for d,idx in group.items():
        n = len(idx)
        masks = [sum(((rows[i][j]//d)&1)<<h for h,i in enumerate(idx))
                 for j in range(len(rows[0]))]
        new = []
        for ids,partial in states:
            pivots = {}
            for a,y in zip(masks,partial):
                z = a | (((y//d)&1)<<n)
                while z:
                    bit = z & -z
                    if bit not in pivots:
                        pivots[bit] = z
                        break
                    z ^= pivots[bit]
            if 1<<n in pivots:
                continue
            solutions = [1<<n]
            for h in reversed(range(n)):
                bit = 1<<h
                if bit in pivots:
                    solutions = [v | (((v&pivots[bit]).bit_count()%2)<<h) for v in solutions]
                else:
                    solutions += [v | bit for v in solutions]
            for v in solutions:
                extra = tuple(i for h,i in enumerate(idx) if v>>h&1)
                total = partial
                for i in extra:
                    total = [a+b for a,b in zip(total,rows[i])]
                new.append((ids+extra,total))
        states = new
    for ids,total in states:
        require(all(x%8==0 for x in total))
        if ids:
            yield len(ids),[x//8 for x in total]


def rank(rows,p=0):
    m = [[v%p if p else Fraction(v) for v in a] for a in rows]
    k = 0
    for j in range(len(m[0])):
        h = next((r for r in range(k,len(m)) if m[r][j]),None)
        if h is None:
            continue
        m[k],m[h] = m[h],m[k]
        for i in range(k+1,len(m)):
            if not m[i][j]:
                continue
            if p:
                q = m[i][j]*pow(m[k][j],-1,p)%p
                m[i] = [(x-q*y)%p for x,y in zip(m[i],m[k])]
            else:
                q = m[i][j]/m[k][j]
                m[i] = [x-q*y for x,y in zip(m[i],m[k])]
        k += 1
        if k==len(m):
            break
    return k


def verify(name,count,expected):
    d = json.loads((Path(__file__).resolve().parents[1]/'data'/(name+'.json')).read_text())
    a,b,c = d['shape']
    dims = a*b,b*c,a*c
    full = [0]*(a*b*c)**2
    frac = []
    for terms in zip(d['U'],d['V'],d['W'],strict=True):
        vs = [[Fraction(x) for x in v] for v in terms]
        row = [8*x*y*z for x,y,z in product(*vs)]
        require(all(x.denominator==1 for x in row))
        row = list(map(int,row))
        full = [x+y for x,y in zip(full,row)]
        if any(x%8 for x in row):
            frac.append(row)
    target = [0]*len(full)
    for i,j,k in product(range(a),range(b),range(c)):
        target[((i*b+j)*dims[1]+j*c+k)*dims[2]+k*a+i] = 8
    require(full==target)
    require(len(frac)==expected[0])
    def matrix(values,h):
        stride = (dims[1]*dims[2],dims[2],1)[h]
        rows = [[] for _ in range(dims[h])]
        for i,v in enumerate(values):
            rows[(i//stride)%dims[h]].append(v)
        return rows
    hits = 0
    for hits,(n,values) in enumerate(selections(frac),1):
        if n==len(frac):
            require(tuple(rank(matrix(values,h)) for h in range(3))==expected[1])
        if name=='q444' or n%2 or n>2*min(dims):
            continue
        # A single oversized modular minor suffices to exclude equality.
        if any(2*rank(matrix(values,h),1009)>n for h in (1,2,0)):
            continue
        require(any(2*rank(matrix(values,h))!=n for h in range(3)))
    require(hits==count)
    print(name,hits,'nonempty integral subsets of fractional terms')


if __name__=='__main__':
    verify('q444',1,(16,(8,8,8)))
    verify('q245',1,(28,(8,18,10)))
    verify('q347',1023,(54,(12,27,21)))
