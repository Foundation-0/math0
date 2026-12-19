import json, sys, time
N=int(sys.argv[1]); J=N//2
R=json.load(open(f'ranks_{N}.json'))
P=sorted(((int(p),(z if z%2 else z//2)) for p,z in R.items()), key=lambda t:t[1])
cov=[0]*J
best=[None]
sys.setrecursionlimit(10000)
nodes=[0]; t0=time.time()
def dfs(used, assign):
    nodes[0]+=1
    if nodes[0]%200000==0: print('nodes',nodes[0],time.time()-t0,flush=True)
    try: x=cov.index(0)
    except ValueError:
        best[0]=dict(assign); return True
    # prune: remaining capacity
    rem=sum(J//w for p,w in P if p not in used)
    if rem < cov.count(0): return False
    for p,w in P:
        if p in used: continue
        c=x%w
        hits=[y for y in range(c,J,w)]
        for y in hits: cov[y]+=1
        used.add(p); assign[p]=c
        if dfs(used,assign): return True
        used.discard(p); del assign[p]
        for y in hits: cov[y]-=1
    return False
ok=dfs(set(),{})
print('found',ok,nodes[0])
if ok:
    json.dump({str(p):[c,w] for (p,w) in P for c in [best[0].get(p)] if c is not None},open(f'cover_{N}.json','w'))
    print(best[0])
