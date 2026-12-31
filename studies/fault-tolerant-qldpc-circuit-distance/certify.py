"""Build per-tick detector summaries by backward transfer and solve both sectors.
Compile search.cpp to work/search first. Optional arguments are tuples to rerun.
"""
from pathlib import Path
from collections import Counter
from hashlib import sha256
from itertools import product
import sys,json
from distance import bits,run,read,sector
from lift import options,lift
def save(folder,slug,obj):
    path=Path('results')/folder/(slug+'.json')
    path.parent.mkdir(exist_ok=True)
    path.write_text(json.dumps(obj,indent=2)+'\n')

def dem(c,ticks):
    n=c['n'];mx=len(c['hx']);mz=len(c['hz'])
    a=n+mx;N=a+mz;d=len(ticks)+1
    # Each wire carries a pair of future detector and data effects.
    X=[0]*N;Z=[0]*N
    for q in range(n):
        for v,h in ((X,c['hz']),(Z,c['hx'])):
            v[q]=(1<<q)|(sum(1<<i for i,r in enumerate(h) if q in r)<<(2*n))
    for i in range(n,a):Z[i]=((1<<(i-n))<<n)*(1+(1<<n))
    for i in range(a,N):X[i]=((1<<(i-a))<<n)*(1+(1<<n))
    sites=[0,0,0];word=[set(),set()];proj=[set(),set()]
    chunks=[];m=(1<<n)-1
    for t in range(d,-1,-1):
        gates=ticks[t-1] if 0<t<d else []
        events=[([j],['Z' if j<a else 'X']) for j in range(n,N)] if t in (0,d) else []
        sites[0]+=len(events);sites[2]+=len(gates)
        events.extend((g,[''.join(p) for p in product('IXYZ',repeat=2) if p!=('I','I')]) for g in gates)
        idle=sorted(set(range(N))-{q for qs,_ in events for q in qs})
        sites[1]+=len(idle)
        events.extend(([q],'XYZ') for q in idle)
        digest=sha256();count=0
        for qs,paulis in events:
            for p in paulis:
                x=z=0
                for q,u in zip(qs,p):
                    if u in 'XY':x^=X[q]
                    if u in 'ZY':z^=Z[q]
                item=[t,qs,p,x&m,z&m]
                for j,v in enumerate((x,z)):
                    b=v>>n
                    item.extend([b&m,b>>n])
                    if b:word[j].add(b)
                    r=(b&m)^(b>>n)
                    if r:proj[j].add(r)
                digest.update((json.dumps(item,separators=(',',':'))+'\n').encode())
                count+=1
        chunks.append(dict(tick=t,events=count,sha256=digest.hexdigest()))
        for i,j in gates:
            X[i]^=X[j]
            Z[j]^=Z[i]
    return dict(sites=sites,columns=list(map(len,word)),projected=list(map(len,proj)),ticks=chunks[::-1])

def distance(slug,side,cap):
    c,t,p=read(slug)
    static,_,_=sector(c,t,p,side,True)
    if run(static,c['d']-1)[0]:raise ValueError('code distance')
    u=c.get('l'+side.lower())
    if u is None:u=sorted(run(static,c['d'])[0][0])
    cols,pair,T=sector(c,t,p,side)
    opts,zero=options(c,t,side,cols,pair,T)
    F,stat=run(cols,cap,0)
    best=None
    for path in F:
        left=(len(best)-1 if best else cap)-len(path)
        if left>=0:
            w=lift(path,opts,zero,left)
            if w:best=w
    if best is None:raise ValueError((slug,side,'raise cap',cap))
    # Any shorter realization consists of an elementary projected logical
    # plus at most one readout-only fault, provided the gap is <= 2.
    r=min(map(len,F))
    ub=len(best);lb=min(ub,r+2)
    best.sort()
    if len({(t,tuple(q)) for t,q,_ in best})!=ub:raise ValueError('collision')
    print(slug,side,stat,r,lb,ub,flush=True)
    return dict(logical=u,projected_min=r,interval=[lb,ub],faults=best,
                search=dict(cap=cap,nodes=int(stat.split()[1]),hits_by_weight=dict(sorted(Counter(map(len,F)).items()))))

if __name__=='__main__':
    caps={63:5,78:8,79:5,90:9,113:7,118:8,120:11,122:8,128:6,132:12,136:8,140:7,144:8,150:9,160:8}
    for slug in sys.argv[1:] or sorted(f.stem for f in Path('results/schedules').glob('*.json')):
        c,t,p=read(slug)
        save('dem',slug,dem(c,t))
        cap=10 if slug=='144-12-12' else caps[c['n']]
        save('distances',slug,{s:distance(slug,s,cap) for s in 'XZ'})
