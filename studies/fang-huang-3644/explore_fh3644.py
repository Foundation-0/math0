"""Reproducible exact small-host search. Standard library, no solver dependencies."""
from itertools import combinations, permutations, product
from collections import defaultdict, Counter
from functools import lru_cache
import json

def relabel(edges, perm):
    return tuple(sorted(tuple(sorted((perm[x],perm[y]))) for x,y in edges))

def canonical(edges):
    # refine the degree partition, then minimize over its remaining permutations
    V = sorted(set(x for xy in edges for x in xy))
    nb = {x:set() for x in V}
    for x,y in edges:
        nb[x].add(y)
        nb[y].add(x)
    col = {x:len(nb[x]) for x in V}
    while True:
        sig = {x:(col[x],tuple(sorted(col[y] for y in nb[x]))) for x in V}
        types = sorted(set(sig.values()))
        prev = len(set(col.values()))
        col = {x:types.index(sig[x]) for x in V}
        if prev==len(types):break
    groups = [[x for x in V if col[x]==i] for i in range(len(types))]
    # if a cell consists of twins, its whole symmetric group fixes the graph
    def order(g):
        if all(nb[u]-{v}==nb[v]-{u} for u,v in combinations(g,2)):return [g]
        return permutations(g)
    return min(relabel(edges,{x:i for i,x in enumerate(sum(map(tuple,g),()))})
               for g in product(*(order(c) for c in groups)))

def order_of(g):
    return 1+max((y for x,y in g),default=-1)

def hosts():
    level = [()]
    for e in range(1,11):
        new=set()
        for g in level:
            n=order_of(g)
            for edge in combinations(range(min(n+2,8)),2):
                if edge in g or edge[0]<n and edge[1]>n:continue
                new.add(canonical(g+(edge,)))
        level=sorted(new)
        yield from level

def codes(G):
    return ''.join(str(x)+str(y) for x,y in G)

def submasks(x):
    y=x
    while y:
        yield y
        y=(y-1)&x
    yield 0

def decision(blocks,weights,goal):
    # block = all indices contained in one legal deletion mask
    adj=[0]*len(weights)
    for b in blocks:
        word=sum(1<<i for i in b)
        for i in b:adj[i]|=word
    for i in range(len(adj)):adj[i]&=~(1<<i)
    def visit(pool,need):
        if need<=0:return []
        left=pool
        ranked=[]
        cap=0
        while left:
            available=left
            high=0
            while available:
                bit=available&-available
                i=bit.bit_length()-1
                left^=bit
                available&=~(adj[i]|bit)
                high=max(high,weights[i])
                ranked.append((i,cap+high))
            cap+=high
        for i,ub in reversed(ranked):
            if ub<need:break
            sub=visit(pool&adj[i],need-weights[i])
            if sub is not None:return [i]+sub
            pool^=1<<i
        return None
    return visit((1<<len(adj))-1,goal)

def seek(masks,d,involution=None):
    # any d-edge omission pins the whole family to its subcube
    items=sorted({s for x in masks for s in submasks(x) if s!=x},key=lambda a:(-a.bit_count(),a))
    if len(items)<=1<<d:return None
    if len({s for s in items if s.bit_count()==1})<=d:return None
    groups=[]
    for x in items:
        if involution:
            y=sum(involution[i] for i in range(len(involution)) if x>>i&1)
            if y<x or not any((x|y)&~m==0 for m in masks):continue
            groups.append(sorted({x,y}))
        else:groups.append([x])
    ids={x:i for i,g in enumerate(groups) for x in g}
    blocks=[[ids[x] for x in submasks(m) if x in ids] for m in masks]
    if involution:
        # adjacency of two orbits requires every cross pair, not just one
        allowed=set(items)|set(masks)
        blocks=[[i] for i in range(len(groups))]
        for i,j in combinations(range(len(groups)),2):
            if all(a|b in allowed for a in groups[i] for b in groups[j]):blocks.append([i,j])
    sol=decision(blocks,list(map(len,groups)),(1<<d)+1)
    if sol:return sorted(x for i in sol for x in groups[i])

def symmetry(g):
    n=order_of(g)
    for a,b in combinations(range(n),2):
        p=list(range(n))
        p[a],p[b]=b,a
        if relabel(g,p)==g:
            idx=[1<<g.index(tuple(sorted((p[x],p[y])))) for x,y in g]
            if idx!=[1<<i for i in range(len(g))]:return idx
    return None

@lru_cache(None)
def classify(E):
    return canonical(E)

def run():
    seen=Counter()
    catalogue=[]
    totals=Counter()
    hits={}
    bytarget=defaultdict(Counter)
    for g in hosts():
        catalogue.append(codes(g))
        v=order_of(g)
        e=len(g)
        seen[v,e]+=1
        perm=symmetry(g)
        for d in range(max(2,e-6),min(e,5)):
            copies=defaultdict(list)
            for drop in combinations(range(e),d):
                key=classify(tuple(x for i,x in enumerate(g) if i not in drop))
                copies[key].append(sum(1<<i for i in drop))
            for h,masks in copies.items():
                key=codes(h)
                totals[v,'tested']+=1
                bytarget[key][d]+=1
                if perm and len(masks)>1:
                    totals[v,'orbits']+=1
                    if seek(masks,d,perm):totals[v,'orbitHits']+=1
                a=seek(masks,d)
                if a:
                    totals[v,'hits']+=1
                    if key not in hits:hits[key]=[codes(g),a]
    return dict(catalogue=catalogue,hosts={str(v):[seen[v,e] for e in range(1,11)] for v in range(2,9)},
                searches={str(v):dict((k,totals[v,k]) for k in ('tested','hits','orbits','orbitHits')) for v in range(3,9)},
                targets={k:[c[2],c[3],c[4]] for k,c in sorted(bytarget.items())},hits=hits)

if __name__=='__main__':
    print(json.dumps(run(),sort_keys=True,indent=2))
