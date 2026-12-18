"""Expand all assigned sets and check every incident pair by 15-star."""
from itertools import combinations
from collections import Counter
from pathlib import Path

DATA = Path(__file__).resolve().parent.parent.joinpath("data", "partial")

def read(name):
    with open(DATA.joinpath(name),encoding='ascii') as source:
        return [list(map(int,line.split())) for line in source]
seed=read('seed.txt')
triples=read('triples.txt')
full=(1<<32)-1
F=full-((1<<17)-1)
if len(seed)!=16 or len(triples)<1 or triples[0][3:]!=seed[15]:
    raise ValueError('bad seed')
def build():
    yield F, (0,), 0
    for i,row in enumerate(seed[:15],17):
        if len(row)!=8:
            raise ValueError('bad pair length')
        for d,col in enumerate(row,1):
            yield F^(1<<i), (0,d), col
    for row in triples:
        if len(row)!=108 or sorted(set(row[:3]))!=row[:3] or not 0<=row[0]<row[2]<17:
            raise ValueError('bad triple line')
        for (i,j),col in zip(combinations(range(17,32),2),row[3:],strict=True):
            yield F^(1<<i)^(1<<j),tuple(row[:3]),col

def insert(D,B,c):
    if not (0<=c<17 and 0<=B<=full and B.bit_count()==16 and B not in D):
        raise ValueError('bad or duplicate assignment')
    D[B]=c
def scan(D):
    stars={}
    for B,c in D.items():
        left=B
        while left:
            x=left&-left
            left^=x
            T=B^x
            used=stars.get(T,0)
            if used&(1<<c):
                raise ValueError('monochromatic adjacency')
            stars[T]=used|(1<<c)
    return Counter(mask.bit_count() for mask in stars.values())

D={}
for fix,moving,col in build():
    if not 0<=col<17:
        raise ValueError('out of range')
    for t in range(17):
        B=fix+sum(1<<((x+t)%17) for x in moving)
        insert(D,B,(col+t)%17)
        insert(D,B^full,(col+t)%17)
counts=scan(D)
print('orbits',len(triples),'sets',len(D),'stars',sum(counts.values()),'full',counts[17])
print('star histogram',sorted(counts.items()))
tested=0
for i in range(15):
    for z in (0,1):
        # Force a clash with a one-moving block.
        B=(F^(1<<(17+i)))|3
        old=D[B]
        D[B]=z
        try:
            scan(D)
        except ValueError as exc:
            if str(exc)!='monochromatic adjacency':
                raise
            tested+=1
        else:
            raise ValueError('missed mutation')
        finally:
            D[B]=old
print('negative controls',tested,'of',30)
