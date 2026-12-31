"""Synthesize signed addition chains with fanout and exact rational edge weights."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from random import Random
from functools import lru_cache

def transpose(rows):
    return list(map(list,zip(*rows)))

def transpose_stage(s,n):
    # Reverse linear circuit and accumulate the adjoints at each old input.
    m=len(s['o'])
    pending=[[] for _ in range(n+len(s['g']))]
    for i,(c,x) in enumerate(s['o']):
        if c:pending[x].append((c,i))
    g=[]
    outputs=[None]*n
    for i in range(len(pending)-1,-1,-1):
        v=pending[i]
        if not v:
            if i<n:outputs[i]=[0,0]
            continue
        c,x=v[0]
        for b,y in v[1:]:
            g.append([c,x,b,y])
            c,x=1,m+len(g)-1
        if i<n:outputs[i]=[c,x]
        else:
            a,j,b,k=s['g'][i-n]
            pending[j].append((a*c,x))
            pending[k].append((b*c,x))
    return dict(g=g,o=outputs)

def parselive(src):
    """Expand fresh variables with their signed references intact."""
    a,b,c=src['n']
    out=[]
    for m,n in zip('uvw',(a*b,b*c,src['m'])):
        g=[]
        ref=[(1,k) for k in range(n)]
        def evaluate(row):
            v=[]
            for ent in row:
                coef,node=ref[ent['index']]
                v.append([coef*ent['value'],node])
            u=v[0]
            for w in v[1:]:
                g.append([*u,*w])
                u=[1,n+len(g)-1]
            return u
        for row in src[m+'_fresh']:ref.append(evaluate(row))
        o=list(map(evaluate,src[m]))
        if m=='w':o=[o[j*a+i] for i in range(a) for j in range(c)]
        out.append(dict(g=g,o=o))
    return out

def schedule(mat,trial=0,exact=False):
    rng=Random(trial)
    inputs=len(mat[0])
    initial=[{k:c for k,c in enumerate(v) if c} for v in mat]
    def choices(rows):
        loc=defaultdict(list)
        for r,row in enumerate(rows):
            for i,j in combinations(sorted(row),2):
                if row[i]==row[j]:loc[i,j,1].append(r)
                elif row[i]==-row[j]:loc[i,j,-1].append(r)
        return [(p,v) for p,v in loc.items() if len(v)>1]
    def substitute(rows,op,affected,wire):
        i,j,s=op
        for r in affected:
            rows[r][wire]=rows[r].pop(i)
            del rows[r][j]
    def freeze(rows):return tuple(tuple(sorted(row.items())) for row in rows)
    @lru_cache(maxsize=10000)
    def optimum(key,wire):
        # Exhaust every repeated equal-magnitude pair, using all its occurrences.
        rows=list(map(dict,key))
        best=(sum(max(0,len(row)-1) for row in rows),())
        for op,indices in choices(rows):
            temp=[r.copy() for r in rows]
            substitute(temp,op,indices,wire)
            count,tail=optimum(freeze(temp),wire+1)
            if count+1<best[0]:best=(count+1,((op,indices),)+tail)
        return best
    g=[]
    def add(op,affected):
        i,j,s=op
        substitute(initial,op,affected,inputs+len(g))
        g.append([1,i,s,j])
    while True:
        cand=choices(initial)
        if not cand:break
        if exact and len(cand)<=7:
            for op,indices in optimum(freeze(initial),inputs+len(g))[1]:add(op,indices)
            break
        if trial:rng.shuffle(cand)
        cand.sort(key=lambda pair:-len(pair[1]))
        if len(cand)<120:
            add(*cand[0])
        else:
            for op,affected in cand:
                i,j,s=op
                use=[r for r in affected if i in initial[r] and j in initial[r]]
                if len(use)>1:add(op,use)
    o=[]
    for v in initial:
        if not v:o.append([0,0]);continue
        (x,a),*rest=v.items()
        for y,b in rest:
            g.append([a,x,b,y])
            x,a=inputs+len(g)-1,1
        o.append([a,x])
    optimum.cache_clear()
    return dict(g=g,o=o)

def synth(t):
    out=[]
    u,v,w=zip(*t)
    for mat in [u,v,transpose(w)]:
        count=sum(bool(x) for y in mat for x in y)
        trials=1 if count>1200 else 3
        options=[]
        for k in range(trials):
            options.append(schedule(mat,k,k==0 and count<300))
            trans=transpose(mat)
            options.append(transpose_stage(schedule(trans,k,k==0 and count<300),len(mat)))
        out.append(min(options,key=lambda s:len(s['g'])))
    return out
