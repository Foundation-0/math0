"""Find explicit stabilizer generators (GF(q) symplectic vectors (x|z)) for positive-control codes [[n,k,d]]_q."""
import random, itertools, json, sys
def symp(u,v,n,q): return (sum(u[i]*v[n+i]-u[n+i]*v[i] for i in range(n)))%q
def rank(vs,n,q):
    M=[list(v) for v in vs]; r=0
    for c in range(2*n):
        p=next((i for i in range(r,len(M)) if M[i][c]%q),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]; inv=pow(M[r][c],-1,q); M[r]=[x*inv%q for x in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]%q: f=M[i][c]; M[i]=[(x-f*y)%q for x,y in zip(M[i],M[r])]
        r+=1
    return r
def span(gens,n,q):
    out=set()
    for co in itertools.product(range(q),repeat=len(gens)):
        out.add(tuple(sum(c*g[i] for c,g in zip(co,gens))%q for i in range(2*n)))
    return out
def wt(v,n): return sum(1 for i in range(n) if v[i] or v[n+i])
def distance(gens,n,q):
    S=span(gens,n,q); best=n+1
    for v in itertools.product(range(q),repeat=2*n):
        if not any(v) or v in S and len(gens)<n: 
            if any(v) and len(gens)==n and v in S: best=min(best,wt(v,n))
            continue
        if all(symp(v,g,n,q)==0 for g in gens): best=min(best,wt(v,n))
    return best
def search(n,k,d,q,tries=20000,seed=0):
    rng=random.Random(seed)
    for t in range(tries):
        gens=[]
        while len(gens)<n-k:
            v=tuple(rng.randrange(q) for _ in range(2*n))
            if not any(v) or any(symp(v,g,n,q) for g in gens) or rank(gens+[v],n,q)<len(gens)+1: continue
            if wt(v,n)<min(d,n): continue
            gens.append(v)
        if distance(gens,n,q)>=d: return gens
    return None
if __name__=='__main__':
    n,k,d,q=map(int,sys.argv[1:5])
    g=search(n,k,d,q)
    print(json.dumps({'q':q,'n':n,'k':k,'d':d,'gens':[''.join(map(str,v)) for v in g]} if g else None))
