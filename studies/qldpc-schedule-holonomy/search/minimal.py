"""No gap below the witness: superset of all groups.  Any lift of a base (over any group, without
parallel lifted edges) partitions the X-Z paths of each check pair into even classes in which no two
paths share an edge.  Enumerate ALL such partitions; if none gives a gap, no group does."""
import itertools,sys,collections,os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from holo import *
def alltypes(nx,nz,D):
    ty=[]
    for r in range(0,D+1):
        for s in range(0,D+1-r):
            if r+s==0: continue
            for xs in itertools.combinations_with_replacement(range(nx),r):
                for zs in itertools.combinations_with_replacement(range(nz),s): ty.append((xs,zs))
    return ty
def bases_all(nx,nz,D,maxE):
    ty=alltypes(nx,nz,D)
    def rec(start,cur,dx,dz,e):
        if cur and all(dx) and all(dz): yield tuple(cur)
        for i in range(start,len(ty)):
            xs,zs=ty[i]
            if e+len(xs)+len(zs)>maxE: continue
            a=list(dx);b=list(dz)
            for x in xs:a[x]+=1
            for z in zs:b[z]+=1
            if max(a)>D or max(b)>D: continue
            yield from rec(i,cur+[ty[i]],a,b,e+len(xs)+len(zs))
    yield from rec(0,[],[0]*nx,[0]*nz,0)
def evenparts(L):
    """partitions of L into even classes, no two members of a class sharing an edge"""
    if not L: yield []; return
    first=L[0]; rest=L[1:]
    def classes(cur,i):
        if len(cur)%2==0: yield list(cur)
        for k in range(i,len(rest)):
            if all(p[0]!=rest[k][0] and p[1]!=rest[k][1] for p in cur):
                yield from classes(cur+[rest[k]],k+1)
    for c in classes([first],0):
        r=[p for p in L if p not in c]
        for q in evenparts(r): yield [c]+q
def run(nx,nz,D,maxE,exact=True):
    nb=np_=0; gaps=[]
    for B in bases_all(nx,nz,D,maxE):
        E=edges(B); P=paths(E)
        if any(len(L)%2 for L in P.values()) or all(len(L)<4 for L in P.values()): continue
        deg=collections.Counter()
        for k,c,q in E: deg[k,c]+=1; deg['Q',q]+=1
        T=max(deg.values())
        nb+=1
        if not solve(E,T,list(P.values()),getmodel=False)[0]: continue
        for parts in itertools.product(*[list(evenparts(L)) for L in P.values()]):
            np_+=1; F=[f for p in parts for f in p]
            if not solve(E,T,F,getmodel=False)[0]:
                gaps.append((len(E),T,B)); break
    print(f'nx={nx} nz={nz} D<={D} E<={maxE}: bases with a >=4-path pair {nb}, partitions {np_}, gaps {len(gaps)}',gaps[:4],flush=True)
if __name__=='__main__': run(*map(int,sys.argv[1:]))
