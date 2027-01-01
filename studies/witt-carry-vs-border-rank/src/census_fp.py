import itertools, sys
def main(n1,n2,n3,p,D):
    dims=(n1,n2,n3); N=n1*n2*n3
    def vecs(n): return [v for v in itertools.product(range(p),repeat=n) if any(v)]
    def T(u,v,w): return tuple(a*b*c for a in u for b in v for c in w)
    R={}
    for u in vecs(n1):
        for v in vecs(n2):
            for w in vecs(n3):
                t=tuple(x%p for x in T(u,v,w))
                if t not in R: R[t]=(u,v,w)
    def unit(n,i): return tuple(int(j==i) for j in range(n))
    def gens(u,v,w):
        return [T(unit(n1,i),v,w) for i in range(n1)]+[T(u,unit(n2,j),w) for j in range(n2)]+[T(u,v,unit(n3,k)) for k in range(n3)]
    def red(B,x):
        x=[a%p for a in x]
        for piv,row in B:
            if x[piv]:
                f=x[piv]; x=[(a-f*b)%p for a,b in zip(x,row)]
        return x
    def add(B,x):
        x=red(B,x)
        for i,a in enumerate(x):
            if a:
                inv=pow(a,p-2,p); B.append((i,[(b*inv)%p for b in x])); return
    keys=sorted(R); x1=tuple(x%p for x in T(unit(n1,0),unit(n2,0),unit(n3,0)))
    tot=bad=0; ex=[]
    # fix first tensor up to GL x scalar: e1e1e1 (scalars absorbed by GL)
    for rest in itertools.combinations_with_replacement(keys,D-2):
        s=list(x1)
        for r in rest: s=[a+b for a,b in zip(s,r)]
        last=tuple((-a)%p for a in s)
        if last not in R: continue
        xs=[x1,*rest,last]; tot+=1
        trip=[R[x] for x in xs]
        S=[0]*N
        for t in trip: S=[a+b for a,b in zip(S,T(*t))]
        if any(a%p for a in S): raise SystemExit("not cancelling")
        k=[(a//p)%p for a in S]
        B=[]
        for t in trip:
            for g in gens(*t): add(B,g)
        if any(red(B,k)):
            bad+=1
            if len(ex)<3: ex.append(trip)
    print((n1,n2,n3),p,D,tot,bad,ex,flush=True)
a=sys.argv; main(*map(int,a[1].split('x')),int(a[2]),int(a[3]))
