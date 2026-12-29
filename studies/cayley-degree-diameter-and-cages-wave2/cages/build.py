"""Materialize the W(19) excision from four final lines of the search log."""
from pathlib import Path
import json
import math
import sys

q=19
k=q+1
n=q-1
classes=[1,3,5,7]
g=2
log={pow(g,i,q):i for i in range(n)}
def ints(data):
    return list(map(int,data.split()))
info,a,b,h=map(ints,sys.stdin.read().splitlines()[-4:])
if any(len(arr)!=16 or len(set(arr))!=16 for arr in (a,b)) or len(h)!=256:
    raise ValueError('bad dimensions')
rows=sorted(set(range(k))-set(a))
cols=sorted(set(range(k))-set(b))
def sign(z,d):
    return (-1)**((z%n)//math.gcd(d,n))
def det(a,b):
    if max(a,b)<q:
        return (b-a)%q
    return 1 if b==q else q-1
def partner(u,v,x):
    if u in rows:
        j=rows.index(u)
        d=classes[j]
        shift=log[det(v,cols[j])] if v!=cols[j] else 0
        return (x+d*sign(x+shift,d))%n
    if v in cols:
        j=cols.index(v)
        d=classes[j]
        return (x+d*sign(log[det(u,rows[j])]-x,d))%n
    J=h[a.index(u)*len(b)+b.index(v)]
    if J<0:
        return None
    y=(10*J-x)%n
    return (x+9)%n if y==x else y
G=[[] for _ in range(k*k*n)]
def add(x,y):
    G[x].append(y)
    G[y].append(x)
def node(u,v,x):
    return (u*k+v)*n+x
for A in range(q):
    for B in range(q):
        for C in range(q):
            for D in range(q):
                if (A*D-B*C)%q!=q-1:
                    continue
                L=len(G)
                G.append([])
                for u in range(k):
                    Y=(A+B*u)%q if u!=q else B
                    Z=(C+D*u)%q if u!=q else D
                    v=Z*pow(Y,-1,q)%q if Y else q
                    x=log[Y or Z]
                    add(L,node(u,v,x))
for u in range(k):
    cycle=[]
    for v in range(k):
        if partner(u,v,0) is None:
            L=len(G)
            G.append([])
            cycle.append(L)
            for x in range(n):
                add(L,node(u,v,x))
        else:
            for x in range(n):
                y=partner(u,v,x)
                if y==x or x!=partner(u,v,y):
                    raise ValueError('invalid matching')
                if x<y:
                    add(node(u,v,x),node(u,v,y))
    if cycle and len(cycle)<7:
        raise ValueError('short cycle')
    for i,x in enumerate(cycle):
        add(cycle[i-1],x)
for row in G:
    row.sort()
root=Path(sys.argv[1])
obj=dict(degree=k,girth=7,order=len(G),baseline=14232,rows=a,cols=b,colors=h,search=info,adjacency=G)
(root/'regular_20_7.json').write_text(json.dumps(obj,separators=(',',':'))+'\n')
print(len(G))
for row in G:
    print(*row)
