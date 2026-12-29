"""Rebuild the two published line digraph records from their base graphs."""
from itertools import combinations, permutations
from pathlib import Path
import json

def petersen():
    pairs = list(combinations(range(5),2))
    a = [[j for j,y in enumerate(pairs) if set(x).isdisjoint(y)] for x in pairs]
    gens = [[pairs.index(tuple(sorted(p[i] for i in x))) for x in pairs]
            for p in ((1,0,2,3,4), (1,2,3,4,0))]
    return a,gens

def switch(a):
    # With the root fixed, permute the first sphere and one fiber
    # of the second sphere. Every other fiber map is then forced.
    ring = a[0]
    fibers = [sorted(set(a[i])-{0}) for i in ring]
    maps = {}
    for i, f in enumerate(fibers):
        for j, h in enumerate(fibers):
            if i != j:
                maps[i,j] = [h.index(next(iter(set(a[x]) & set(h)))) for x in f]
    for perm in permutations(range(1,7)):
        sigma = tuple([2] + [i if i != 2 else 0 for i in perm])
        for tau in permutations(range(6)):
            tables = [tau]
            for j in range(1,7):
                q = [0]*6
                for k,x in enumerate(maps[0,j]):
                    q[x] = maps[sigma[0],sigma[j]][tau[k]]
                if any(q[x] != maps[sigma[i],sigma[j]][tables[i][k]]
                       for i in range(1,j) for k,x in enumerate(maps[i,j])):
                    break
                tables.append(q)
            else:
                p = [0]*50
                for i, j in enumerate(sigma):
                    p[ring[i]] = ring[j]
                    for k, l in enumerate(tables[i]):
                        p[fibers[i][k]] = fibers[j][l]
                return p
    raise ValueError('missing automorphism')

def hoffman_singleton():
    coords = [(t,i,j) for t in range(2) for i in range(5) for j in range(5)]
    def ix(t,i,j):
        return 25*t+5*(i%5)+j%5
    a = [[] for _ in coords]
    for x,(t,i,j) in enumerate(coords):
        a[x] = [ix(t,i,j+b*(1+t)) for b in (1,-1)]
        for k in range(5):
            a[x].append(ix(1-t,k,j+(1-2*t)*i*k))
    gens = [[ix(t,i,j+1) for t,i,j in coords],
            [ix(t,i+1-t,j+t*i) for t,i,j in coords],
            [ix(t,i+t,j-(1-t)*i) for t,i,j in coords],
            [ix(1-t,i*(1-3*t),2*j) for t,i,j in coords],
            [ix(t,i*(1-2*t),-j) for t,i,j in coords],
            switch(a)]
    return a, gens

def line(a,gens,name):
    arcs = [(x,y) for x in range(len(a)) for y in a[x]]
    ids = {e:i for i,e in enumerate(arcs)}
    adj = [[ids[y,z] for z in a[y]] for x,y in arcs]
    aut = [[ids[p[x],p[y]] for x,y in arcs] for p in gens]
    orbit = [0]
    for x in orbit:
        for p in aut:
            if set(adj[p[x]]) != {p[y] for y in adj[x]}:
                raise ValueError('not an automorphism')
            if p[x] not in orbit:
                orbit.append(p[x])
    if len(orbit) != len(arcs):
        raise ValueError('not transitive')
    return dict(adj=adj,aut=aut,construction='Line digraph of the symmetric orientation of the '+name+' graph (published by Quantavane).')

if __name__ == '__main__':
    for f,title in ((petersen,'Petersen'),(hoffman_singleton,'Hoffman-Singleton')):
        g = line(*f(),title)
        out = Path(__file__).with_name('line'+str(len(g['adj']))+'.json')
        out.write_text(json.dumps(g,separators=(',',':'))+'\n')
