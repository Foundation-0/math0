"""Reproduce the auxiliary counts in the construction notes."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path

def matrix(name):
    return Path(name+'.txt').read_text().splitlines()

def cliques(graph, pool, left):
    if left == 0:
        yield frozenset()
        return
    for i in pool:
        for other in cliques(graph,{j for j in pool & graph[i] if j>i},left-1):
            yield other | {i}

def check(test):
    if not test:
        raise ValueError('structural check failed')

V=set(range(64))
a=matrix('k8')
red=[{j for j in V if row[j]=='0'} for row in a]
blue=[V-{i}-red[i] for i in range(64)]
sixes=list(cliques(blue,V,6))
check(len(sixes)==2304)
for i,d in enumerate((4,16,20)):
    S,T=red[64+2*i:66+2*i]
    check(S==red[0]-red[d]-{d} and T==red[d]-red[0]-{0})
    check(len(S)==len(T)==16 and not S&T)
    for side in (S,T):
        check(sum(s.isdisjoint(side) for s in sixes)==512)
        check(not any(cliques(red,side,3)))
    meets=[s & (S|T) for s in sixes]
    check(all(meets) and all(meets.count({x})==16 for x in S|T))
    print('direction',d,'sizes',len(S),len(T),'private hits per vertex',16)
b=matrix('j67')
for row in b[64:]:
    N={i for i in V if row[i]=='1'}
    check(len(N)==20 and max(len(X&N) for X in sixes)==4)
    check(not any(cliques(blue,N,5)))
c=matrix('k9')
N=set(range(64,75))
g=[{j for j in N if row[j]=='1'} for row in c]
tri=list(cliques(g,N,3))
check(len(tri)==6 and all({64,65}<=x or {66,67}<=x for x in tri))
check(not any(cliques(g,N,4)))
print('blue six-cliques',len(sixes),'blue triangles among eleven extras',len(tri))

P=set(range(17))
res={i*i%17 for i in P-{0}}
d=matrix('square')
edges={e for e in combinations(P,2) if (e[1]-e[0])%17 in res}
hit={(i,j) for i,j in combinations(P,2) if d[3*i+1][3*j+1]=='2'}
check(hit<=edges and len(hit)==30)
covered=Counter()
for q in combinations(P,3):
    triangle=set(combinations(q,2))
    if triangle<=edges:
        covered[len(triangle & hit)]+=1
check(covered=={1:48,2:18,3:2})
print('triangle counts by number of hits',sorted(covered.items()))

def largest(g,pool):
    available=set(pool)
    best=0
    while len(available)>best:
        v=available.pop()
        best=max(best,1+largest(g,available&g[v]))
    return best

U=set(product(range(3),repeat=3))
for colour in range(3):
    nbr={p:{q for q in U-{p} if (p[0]*q[0]+p[1]*q[1]-p[2]-q[2])%3==colour} for p in U}
    compatible={p:{q for q in U-{p} if len(nbr[p]&nbr[q])<3} for p in U}
    check(max(len(nbr[p]&nbr[q]) for p,q in combinations(U,2))==3)
    check(largest(compatible,U)==3)
    print('affine colour',colour,'maximum compatible set',3)
