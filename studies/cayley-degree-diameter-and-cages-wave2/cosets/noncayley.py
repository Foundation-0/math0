"""Certificate for the automorphism bound and the two order-23 generators."""
from collections import Counter
from pathlib import Path
import json

def refine(adj,roots):
    colors=[0]*len(adj)
    for i,z in enumerate(roots,1):
        colors[z]=i
    while True:
        ids={}
        fresh=[ids.setdefault((colors[i],tuple(sorted(colors[j] for j in row))),len(ids))
               for i,row in enumerate(adj)]
        if colors==fresh:
            return colors
        colors=fresh

def certify(g):
    adj=g['adj']
    n=len(adj)
    if n!=1518 or not all(len(row)==len(set(row))==6 and all(i in adj[j] for j in row)
                         for i,row in enumerate(adj)):
        raise ValueError('wrong graph')
    c=refine(adj,[0])
    y=adj[0][0]
    if c.count(c[y])!=4 or len(set(refine(adj,[0,y])))!=n:
        raise ValueError('stabilizer bound')
    u,r=g['aut']
    v=[r[u[r[x]]] for x in range(n)]
    identity=list(range(n))
    for p in (u,v):
        if sorted(p)!=identity or p==identity:
            raise ValueError('invalid permutation')
        q=identity
        for _ in range(23):
            q=[p[x] for x in q]
        if q!=identity:
            raise ValueError('order')
        for i,row in enumerate(adj):
            if sorted(adj[p[i]])!=sorted(p[j] for j in row):
                raise ValueError('not an automorphism')
    orbit=[(0,y)]
    seen=set(orbit)
    for a,b in orbit:
        for p in (u,v):
            z=(p[a],p[b])
            if z not in seen:
                seen.add(z)
                orbit.append(z)
    if len(orbit)!=4*n:
        raise ValueError('orbit')
    return sorted(Counter(Counter(c).values()).items()),len(orbit)

if __name__=='__main__':
    g=json.loads(Path(__file__).with_name('und1518.json').read_text())
    print(certify(g))
