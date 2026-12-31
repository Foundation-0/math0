"""Exact search for holonomy depth gaps.  A base protograph is a tuple of qubit types; a type is
(xs, zs): tuples of X-check / Z-check indices (with repeats = parallel edges)."""
import itertools, sys, collections
from pysat.solvers import Cadical153
def edges(base):
    E=[]
    for q,(xs,zs) in enumerate(base):
        for x in xs: E.append(('X',x,q))
        for z in zs: E.append(('Z',z,q))
    return E
def paths(E):
    P=collections.defaultdict(list)
    for i,(k,x,q) in enumerate(E):
        if k!='X': continue
        for j,(l,z,r) in enumerate(E):
            if l=='Z' and r==q: P[x,z].append((i,j))
    return P
def solve(E,T,fibers,eqlen=None,getmodel=True):
    """fibers: list of lists of (xedge,zedge); each must contain an even number with t(x)<t(z)."""
    n=len(E); v=lambda e,t:e*T+t+1; nv=[n*T]
    s=Cadical153()
    inc=collections.defaultdict(list)
    for i,(k,c,q) in enumerate(E):
        inc[k,c].append(i); inc['Q',q].append(i)
        s.add_clause([v(i,t) for t in range(T)])
        for a in range(T):
            for b in range(a): s.add_clause([-v(i,a),-v(i,b)])
    for L in inc.values():
        for a,b in itertools.combinations(L,2):
            for t in range(T): s.add_clause([-v(a,t),-v(b,t)])
    o={}
    for F in fibers:
        for p in F:
            if p in o: continue
            nv[0]+=1; o[p]=nv[0]; i,j=p
            for a in range(T):
                for b in range(T):
                    if a!=b: s.add_clause([-v(i,a),-v(j,b), o[p] if a<b else -o[p]])
    for F in fibers:
        xs=[o[p] for p in F]
        while len(xs)>5:
            nv[0]+=1; y=nv[0]; g=xs[:4]+[y]; xs=xs[4:]+[y]
            for bits in itertools.product((0,1),repeat=len(g)):
                if sum(bits)%2: s.add_clause([-l if b else l for l,b in zip(g,bits)])
        for bits in itertools.product((0,1),repeat=len(xs)):
            if sum(bits)%2: s.add_clause([-l if b else l for l,b in zip(xs,bits)])
    r=s.solve(); m=None
    if r and getmodel:
        M=set(x for x in s.get_model() if x>0); m=[next(t for t in range(T) if v(i,t) in M) for i in range(n)]
    s.delete(); return (r,m)
def fibs(E,P,volt,op,inv):
    out=[]
    for (x,z),L in P.items():
        d=collections.defaultdict(list)
        for i,j in L: d[op(volt[i],inv(volt[j]))].append((i,j))
        out+=d.values()
    return out
def tree(E):
    seen=set(); T=set(); 
    verts={('Q',e[2]) for e in E}|{(e[0],e[1]) for e in E}
    if not E: return T,True
    seen={(E[0][0],E[0][1])}; ch=True
    while ch:
        ch=False
        for i,(k,c,q) in enumerate(E):
            a,b=(k,c),('Q',q)
            if (a in seen)!=(b in seen): seen|={a,b}; T.add(i); ch=True
    return T,seen==verts
def bases(nx,nz,D,maxE):
    """multisets of qubit types with degrees<=D, all checks used, connected; canonical under check permutations."""
    ty=[]
    for r in range(0,D+1):
        for s in range(0,D+1-r):
            if r+s<1: continue
            for xs in itertools.combinations_with_replacement(range(nx),r):
                for zs in itertools.combinations_with_replacement(range(nz),s): ty.append((xs,zs))
    ty=[t for t in ty if len(t[0])and len(t[1])]  # qubits with one kind of edge add no constraint pairs; treated separately
    perms=[(p,q) for p in itertools.permutations(range(nx)) for q in itertools.permutations(range(nz))]
    idx={t:i for i,t in enumerate(ty)}
    pm=[[idx[tuple(sorted(p[a] for a in xs)),tuple(sorted(q[a] for a in zs))] for xs,zs in ty] for p,q in perms]
    def rec(start,cur,dx,dz,e):
        if cur and all(dx) and all(dz):
            t=tuple(cur)
            if all(tuple(sorted(m[i] for i in t))>=t for m in pm): yield tuple(ty[i] for i in t)
        for i in range(start,len(ty)):
            xs,zs=ty[i]
            if e+len(xs)+len(zs)>maxE: continue
            a=list(dx);b=list(dz)
            for x in xs:a[x]+=1
            for z in zs:b[z]+=1
            if max(a)>D or max(b)>D: continue
            yield from rec(i,cur+[i],a,b,e+len(xs)+len(zs))
    yield from rec(0,[],[0]*nx,[0]*nz,0)
GR={'Z2':(range(2),lambda a,b:(a+b)%2,lambda a:a),'Z3':(range(3),lambda a,b:(a+b)%3,lambda a:-a%3),
 'Z4':(range(4),lambda a,b:(a+b)%4,lambda a:-a%4),'V4':(range(4),lambda a,b:a^b,lambda a:a)}
def run(nx,nz,T,maxE,g,limit=5,minE=0):
    els,op,inv=GR[g]; found=[]; cnt=0; basesn=0
    for B in bases(nx,nz,T,maxE):
        E=edges(B)
        if len(E)<minE: continue
        P=paths(E)
        if any(len(L)%2 for L in P.values()): continue
        if all(len(L)<4 for L in P.values()): continue
        deg=collections.Counter()
        for k,c,q in E: deg[k,c]+=1; deg['Q',q]+=1
        if max(deg.values())!=T: continue
        tr,conn=tree(E)
        if not conn: continue
        basesn+=1
        if not solve(E,T,list(P.values()),getmodel=False)[0]: continue
        free=[i for i in range(len(E)) if i not in tr]; seen=set()
        for vs in itertools.product(els,repeat=len(free)):
            volt=[0]*len(E)
            for i,a in zip(free,vs): volt[i]=a
            if len({(e,a) for e,a in zip(E,volt)})<len(E): continue
            F=fibs(E,P,volt,op,inv)
            if any(len(f)%2 for f in F): continue
            key=frozenset(frozenset(f) for f in F)
            if key in seen: continue
            seen.add(key); cnt+=1
            if not solve(E,T,F,getmodel=False)[0]:
                found.append((len(E),B,tuple(volt))); print('GAP',g,'T',T,len(E),B,volt,flush=True)
                break
        if len(found)>=limit: break
    print(f'nx={nx} nz={nz} T={T} maxE={maxE} {g}: bases={basesn} lifts={cnt} gaps={len(found)}',flush=True)
    return found
if __name__=='__main__':
    a=sys.argv; run(int(a[1]),int(a[2]),int(a[3]),int(a[4]),a[5],int(a[6]) if len(a)>6 else 5)
