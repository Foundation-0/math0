"""Search a lifted or expanded edge coloring with paired comparison constraints."""
from collections import defaultdict
from itertools import combinations
import json,sys,random
from pathlib import Path
from pysat.solvers import Solver
lifts={78:13,90:15,120:20,132:22,128:16,140:10,144:8,150:15,160:16}
def search(slug,extra,count,limit=200000,full=False,seed=71,labels=None,solver='cadical195',formula=False):
    c=json.load(open('results/codes/'+slug+'.json'))
    n=c['n']
    X,Z=c['hx'],c['hz']
    h=X+Z
    m=len(X)
    p=1 if full else lifts.get(n,1)
    D=max(max(map(len,h)),max(sum(q in r for r in h) for q in range(n)))+extra
    def rep(i,q):
        if labels is not None:
            return labels[i,q]
        s=i%p
        if n==160 and p>1:
            return (i//p,q//p*p+2*((q//2-s//2)%8)+((q^s)&1))
        return (i//p,q//p*p+(q-s)%p)
    variables={}
    def var(k):
        return variables.setdefault(k,len(variables)+1)
    e={(i,q):[var((rep(i,q),t)) for t in range(D)] for i,r in enumerate(h) for q in r}
    clauses=set()
    def add(*cl):
        clauses.add(tuple(cl))
    def all_diff(groups):
        for group in groups:
            for col in zip(*group):
                for a,b in combinations(sorted(col),2):
                    add(-a,-b)
                if len(group)==D:
                    add(*sorted(col))
    rows=[[e[i,q] for q in r] for i,r in enumerate(h)]
    cols=[[e[i,q] for i,r in enumerate(h) if q in r] for q in range(n)]
    for g in e.values():
        add(*g)
        for a,b in combinations(g,2):
            add(-a,-b)
    all_diff(rows)
    all_diff(cols)
    for i,r in enumerate(X):
        for j,z in enumerate(Z,m):
            ov=sorted(set(r)&set(z))
            if not ov:continue
            if len(ov)!=2:raise ValueError('expected paired overlap')
            b=var(('orientation',tuple(sorted((rep(i,q),rep(j,q)) for q in ov))))
            for q in ov:
                for t,u in enumerate(e[i,q]):
                    v=e[j,q]
                    add(-u,-b,*v[t+1:])
                    add(-u,b,*v[:t])
                for t,u in enumerate(e[j,q]):
                    v=e[i,q]
                    add(-u,b,*v[t+1:])
                    add(-u,-b,*v[:t])
    print(slug,D,p,len(variables),len(clauses),flush=True)
    rng=random.Random(seed)
    cnf=sorted(clauses)
    rng.shuffle(cnf)
    if formula:
        yield cnf
        return
    with Solver(solver,bootstrap_with=cnf) as s:
        for idx in range(count):
            if limit is None:
                sol=s.solve()
            else:
                s.conf_budget(limit)
                sol=s.solve_limited()
            if not sol:
                print(slug,idx,sol,s.accum_stats() if solver != 'kissat404' else {},flush=True)
                break
            model=set(s.get_model())
            ticks=[[] for _ in range(D)]
            active=[]
            for (i,q),v in e.items():
                t=next(t for t,u in enumerate(v) if u in model)
                ticks[t].append([n+i,q] if i<m else [q,n+i])
                active.append(-v[t])
            result=dict(ticks=list(map(sorted,ticks)),lift=p)
            yield result
            if idx+1==count:
                return
            s.add_clause(sorted(set(active)))
            if idx%4==0:
                s.set_phases([a if rng.randrange(2) else -a for a in range(1,len(variables)+1)])
if __name__=='__main__':
    arg,extra,count=sys.argv[1:4]
    for f in sorted(Path('results/codes').glob(arg+'*.json')):
        if f.stem=='144-12-12':continue
        for idx,r in enumerate(search(f.stem,int(extra),int(count),full='full' in sys.argv)):
            Path(f'work/{f.stem}.{extra}.{idx}').write_text(json.dumps(r,separators=(',',':'))+'\n')
            if idx==0:print(f.stem,'sat',flush=True)
