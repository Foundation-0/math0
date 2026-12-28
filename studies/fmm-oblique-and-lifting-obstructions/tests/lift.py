"""Rebuild the matrix as Python integers and check sign lifts by full expansion."""
from pathlib import Path
import csv
import itertools
import sys

def require(test):
    if not test:
        raise ValueError("inconsistent lift certificate")

def elimination(equations):
    pivots = {}
    for row in equations:
        while row:
            n = row.bit_length()
            if n not in pivots:
                pivots[n] = row
                break
            row ^= pivots[n]
    return len(pivots)

def outer(terms, sizes):
    a, b, c = sizes
    tensor = [0]*(a*b*c)
    for term in terms:
        def nz(block):
            return [(j, x) for j, x in enumerate(block) if x]
        for (i,x), (j,y), (k,z) in itertools.product(
                nz(term[:a]), nz(term[a:a+b]), nz(term[a+b:])):
            tensor[(i*b+j)*c+k] += x*y*z
    return tensor

def matrix(terms, sizes, target):
    a, b, c = sizes
    stride = a+b+c
    equations = [0]*(a*b*c)
    residual = target.copy()
    for t,row in enumerate(terms):
        block = t*stride
        def mask(start, sz):
            return [i for i in range(sz) if row[i+start]]
        u, v, w = mask(0,a), mask(a,b), mask(a+b,c)
        for i,j,k in itertools.product(u, v, w):
            residual[(i*b+j)*c+k] -= 1
        for i,j,k in itertools.product(range(a), v, w):
            equations[(i*b+j)*c+k] |= 1 << (block+i)
        for i,j,k in itertools.product(u, range(b), w):
            equations[(i*b+j)*c+k] |= 1 << (block+a+j)
        for i,j,k in itertools.product(u, v, range(c)):
            equations[(i*b+j)*c+k] |= 1 << (block+a+b+k)
    require(not any(x%2 for x in residual))
    return [(e<<1) | ((r//2)%2) for e,r in zip(equations,residual)]

def dual(eq, selected):
    require(selected == sorted(set(selected)))
    check = 0
    for r in selected:
        require(0 <= r < len(eq))
        check ^= eq[r]
    require(check == 1)

def tamper(verify,*args):
    try:
        verify(*args)
    except ValueError:
        return 1
    raise ValueError('undetected mutation')

def exact(terms, sizes, target):
    require(outer(terms,sizes) == target)

def audit(tab, folder):
    seed = tab['seed']
    data = Path('seeds', seed+'.fac').read_text().splitlines()
    m,k,n,sym,kind,rank,den = map(int, data[0].split())
    require(kind in (0,2) and den == 1 and len(data) == rank+1)
    terms = [[int(i)%2 for i in line.split()] for line in data[1:]]
    def slots(h,w):
        keys = list(itertools.product(range(h),range(w)))
        if sym:
            keys = [z for z in keys if z[0]<=z[1]]
        return {(i,j):keys.index((j,i) if sym and j<i else (i,j))
                for i,j in itertools.product(range(h),range(w))}
    left, right = slots(m,k), slots(k,n)
    a,b,c = max(left.values())+1, max(right.values())+1, m*n
    stride = a+b+c
    require(all(len(t)==stride for t in terms))
    require(int(tab['equations']) == a*b*c and int(tab['variables']) == rank*stride)
    target = [0]*(a*b*c)
    for i,j,l in itertools.product(range(m),range(k),range(n)):
        target[(left[i,j]*b+right[j,l])*c+i*n+l] += 1
    eq = matrix(terms,(a,b,c),target)
    require(elimination(r >> 1 for r in eq) == int(tab['rank']))
    require(elimination(eq) == int(tab['augmented']))
    if tab['result']=='blocked':
        ids = list(map(int,(folder/f'lift_{seed}.rows').read_text().split()))
        require(len(ids) == int(tab['dual_weight']))
        dual(eq,ids)
        require(sum(target[i] for i in ids) % 4 == 0)
        return tamper(dual,eq,ids[1:])
    if tab['result']=='unresolved':
        require(tab['rank'] == tab['augmented'])
        return 0
    raw = list(map(int,(folder/f'lift_{seed}.coeff').read_text().split()))
    require(len(raw)==rank*stride)
    lifted = [raw[i:i+stride] for i in range(0,len(raw),stride)]
    require([[x%2 for x in t] for t in lifted]==terms)
    require(int(tab['crt_product']) > k+rank*max(map(abs,raw))**3)
    if tab['result']=='support':
        require([[int(x!=0) for x in t] for t in lifted]==terms)
    exact(lifted,(a,b,c),target)
    rejected = 0
    for lo,hi in ((0,a),(a,a+b),(a+b,stride)):
        pos = next(i for i in range(lo,hi) if lifted[0][i])
        lifted[0][pos] *= -1
        rejected += tamper(exact,lifted,(a,b,c),target)
        lifted[0][pos] *= -1
    return rejected

folder = Path(sys.argv[1])
with (folder/'lift.tsv').open() as f:
    rows = list(csv.DictReader(f,delimiter='\t'))
n = sum(audit(row,folder) for row in rows)
print(f'{len(rows)} independent Jacobian checks, {n} mutations rejected')
