"""Order-5 monomial symmetry at BH(17,12)."""
from collections import defaultdict
from itertools import product
from functools import lru_cache

X=128
z=[1,X,X**2,X**3,X**2-1,X**3-X]
z+=[-v for v in z]
R=X**4
MOD=R**5-1

def reduced(e):
    # F9 represented as a+b*i, i^2=-1, zeta maps to -i.
    return [(1,0),(0,2),(2,0),(0,1)][e%4]

def valid(t,s):
    return all(sum(reduced(j)[k] for j in [0,6+t,6-s,6+t-s])%3==0 for k in range(2))


def add(*a):
    return tuple(map(sum,zip(*a)))


def mul(a,b):
    return tuple(sum(x*y*roots[i+j][k] for i,x in enumerate(a) for j,y in enumerate(b)) for k in range(4))


def norm(a):
    return tuple(sum(x*y*roots[i-j][k] for i,x in enumerate(a) for j,y in enumerate(a)) for k in range(4))


def div3(a):
    return None if any(x%3 for x in a) else tuple(x//3 for x in a)


def shift(w,h):
    return w[h:]+w[:h]


@lru_cache(None)
def cross(a,b):
    return sum(sum(z[x-y] for x,y in zip(a,shift(b,h)))*R**h for h in range(5))%MOD


@lru_cache(None)
def key(w):
    return tuple(sum(z[x-y] for x,y in zip(w,shift(w,h))) for h in [1,2])


def totals(i):
    U=add(roots[6],roots[(9+4*i)%12])
    V=add(roots[9],roots[(6+4*i)%12])
    for a in words:
        W=add(a,a,a,tuple(-u-v for u,v in zip(U,V)))
        if norm(W)!=(17,0,0,0):
            continue
        b=div3(add(U,mul(roots[4],V),mul(roots[8],W)))
        c=div3(add(U,mul(roots[8],V),mul(roots[4],W)))
        if b in words and c in words:
            yield a,b,c


def triples(i):
    for a,b,c in totals(i):
        table=defaultdict(list)
        for w in words[c]:
            table[key(w)].append(w)
        for u in words[a]:
            x,y=key(u)
            for v in words[b]:
                h,k=key(v)
                for w in table.get((-2-x-h,-2-y-k),[]):
                    yield u,v,w


roots=[(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1),(-1,0,1,0),(0,-1,0,1)]
roots.extend(tuple(-x for x in v) for v in roots.copy())
if {(t,s) for t,s in product(range(4),repeat=2) if valid(t,s)}!={(1,1),(3,3)}:
    raise ValueError('residue cases')
words=defaultdict(list)
for w in product(range(12),repeat=5):
    if all(w<=shift(w,h) for h in range(1,5)):
        words[add(*(roots[e] for e in w))].append(w)
lists=[list(triples(i)) for i in range(3)]
if [len(t) for t in lists]!=[2712,2208,2208]:
    raise ValueError('order 17 triple count')
for i,j in [(0,1)]:
    def signature(row):
        return tuple(v for w in row for v in key(w))
    other={signature(r) for r in lists[2]}
    by_sig=defaultdict(list)
    for row in lists[j]:
        by_sig[signature(row)].append(row)

    tests=0
    good=0
    fixed=(1+z[(4*(i-j))%12])*sum(R**k for k in range(5))
    for a,b,c in lists[i]:
        t=signature((a,b,c))
        for r in by_sig:
            if tuple(-2-x-y for x,y in zip(t,r)) not in other:
                continue
            for d,e,f in by_sig[r]:
                tests+=1
                s=fixed+cross(a,d)
                u,v=cross(b,e),cross(c,f)
                if any((s+u*R**h+v*R**k)%MOD==0 for h,k in product(range(5),repeat=2)):
                    good+=1
    if (tests,good)!=(4224,0):
        raise ValueError((tests,good))
    print('Order 5 excluded at size 17 after 4224 pairs and all relative alignments')
