"""Generate multiplication-free schedules for all 81 fixed XOR4 weights.
References ±(1..4) are signed input wires, followed by gates. 0 is free.
Every emitted circuit is checked in the free integer module of rank four.
"""
from itertools import product
from collections import Counter
from pathlib import Path
import json

def normal(v):
    s=next((x for x in v if x),1)
    return tuple(s*x for x in v)

def compile_weight(w):
    gates=[]
    wires=[(0,)*4]+[tuple(int(i==j) for i in range(4)) for j in range(4)]
    def get(i):
        return tuple((-1 if i<0 else 1)*x for x in wires[abs(i)])
    def plus(i,j):
        v=tuple(a+b for a,b in zip(get(i),get(j)))
        for k in range(len(wires)):
            if get(k)==v: return k
            if get(-k)==v: return -k
        gates.append([i,j])
        wires.append(v)
        return len(wires)-1
    def reduce(terms):
        if not terms: return 0
        if len(terms)==1: return terms[0]
        k=len(terms)//2
        return plus(reduce(terms[:k]),reduce(terms[k:]))
    targets=[tuple(w[k^i] for i in range(4)) for k in range(4)]
    canonical={normal(row) for row in targets}
    out=[]
    for row in targets:
        # First combine both halves separately. A dense character can
        # be built once and broadcast with signed references.
        left=reduce([row[j]*(j+1) for j in (0,1) if row[j]])
        right=reduce([row[j]*(j+1) for j in (2,3) if row[j]])
        out.append(plus(left,right))
    assert [get(i) for i in out]==targets
    k=sum(map(abs,w))
    minimum=[0,0,2,6,3 if len(canonical)==1 else 8][k]
    assert len(gates)==minimum
    return dict(weight=w,add=gates,out=out)

def hadamard(n):
    mat=[[(-1)**((i&j).bit_count()) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(n):
            assert sum(a*b for a,b in zip(mat[i],mat[j]))==n*(i==j)

schedules=[compile_weight(w) for w in product((-1,0,1),repeat=4)]
print("fixed ternary XOR4",len(schedules),"schedules",sorted(Counter(len(s["add"]) for s in schedules).items()))
Path("certificates/ternary.json").write_text(json.dumps(schedules, separators=(',',':'))+'\n')
for d in (16,64):
    hadamard(d)
    print("Sylvester H",d,"orthogonality entries",d*d,"staged adds with trit LUTs",d*(d.bit_length()-1)+36*(d//4))
