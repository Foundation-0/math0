"""Replay AlphaEvolve source graph counts and deterministic derived comparators.

Source graph data: Google DeepMind, Apache-2.0 notebook (pin in sources.json).
Deletion and extension are heuristic lower-bound constructions, not optimization.
"""
import json
import random
from pathlib import Path

def validate(adj):
    for u, nbrs in enumerate(adj):
        seen=set()
        for v in nbrs:
            if v==u or u not in adj[v] or nbrs & adj[v]:
                raise ValueError('invalid edge or triangle')
            second=adj[v]-{u}
            if seen & second:
                raise ValueError('four-cycle')
            seen.update(second)

def rows():
    root=Path(__file__).resolve().parent
    src=json.loads((root/'ae_edges.json').read_text())
    best={}
    def record(n,count,source,op,steps):
        if n not in best or count>best[n]['edges']:
            best[n]={'edges':count,'source':source,'operation':op,'steps':steps[:]}
    for key, edges in src.items():
        n=int(key); adj=[set() for _ in range(n)]
        for u,v in edges:
            if not (0<=u<v<n) or v in adj[u]:
                raise ValueError('bad source edge')
            adj[u].add(v);adj[v].add(u)
        validate(adj)
        if len(edges)!={197:1195,203:1257}[n]:
            raise ValueError('source count')
        record(n,len(edges),n,'direct',[])
        for seed in range(100):
            rng=random.Random(seed)
            g=[a.copy() for a in adj]; live=set(range(n)); count=len(edges); deleted=[]
            while len(live)>186:
                md=min(len(g[u]) for u in live)
                u=rng.choice(sorted(v for v in live if len(g[v])==md))
                live.remove(u);deleted.append(u);count-=len(g[u])
                for v in g[u]:g[v].remove(u)
                g[u].clear()
                record(len(live),count,n,'delete',deleted)
        # Extension: add a vertex adjacent to a maximal set separated by distance >=3.
        for seed in range(100):
            rng=random.Random(seed);g=[a.copy() for a in adj]; count=len(edges); appended=[]
            while len(g)<220:
                order=list(range(len(g)));rng.shuffle(order);blocked=set();nbrs=[]
                for u in order:
                    if u not in blocked:
                        nbrs.append(u);blocked.add(u);blocked.update(g[u])
                        for v in g[u]:blocked.update(g[v])
                new=len(g);g.append(set(nbrs))
                for u in nbrs:g[u].add(new)
                count+=len(nbrs);appended.append(sorted(nbrs))
                record(len(g),count,n,'extend',appended)
    # Verify the winning construction rather than treating a heuristic score as evidence.
    for n,row in best.items():
        source=row['source']; g=[set() for _ in range(source)]
        for u,v in src[str(source)]:g[u].add(v);g[v].add(u)
        deleted=set()
        if row['operation']=='delete':
            deleted=set(row['steps'])
            for u in deleted:
                for v in g[u]:g[v].discard(u)
                g[u].clear()
        elif row['operation']=='extend':
            for nbrs in row['steps']:
                new=len(g);g.append(set(nbrs))
                for u in nbrs:g[u].add(new)
        validate(g)
        if len(g)-len(deleted)!=n or sum(map(len,g))//2!=row['edges']:
            raise ValueError('derived witness mismatch')
    return {str(k):best[k] for k in sorted(best)}

if __name__=='__main__':
    print(json.dumps(rows(),indent=2))
