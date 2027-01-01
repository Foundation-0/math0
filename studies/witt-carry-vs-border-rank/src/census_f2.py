import itertools, sys
def setup(n1,n2,n3):
    N=n1*n2*n3
    idx=lambda i,j,k:(i*n2+j)*n3+k
    def T(u,v,w):
        m=0
        for i in range(n1):
            if u>>i&1:
                for j in range(n2):
                    if v>>j&1:
                        for k in range(n3):
                            if w>>k&1: m|=1<<idx(i,j,k)
        return m
    R={}
    for u in range(1,1<<n1):
        for v in range(1,1<<n2):
            for w in range(1,1<<n3): R[T(u,v,w)]=(u,v,w)
    tan={}
    for x,(u,v,w) in R.items():
        g=[T(1<<i,v,w) for i in range(n1)]+[T(u,1<<j,w) for j in range(n2)]+[T(u,v,1<<k) for k in range(n3)]
        tan[x]=g
    return R,tan,T
def reduce(basis,x):
    for b in basis:
        x=min(x,x^b)
    return x
def addb(basis,g):
    g=reduce(basis,g)
    if g:
        basis.append(g); basis.sort(reverse=True)
def span(gens):
    b=[]
    for g in gens: addb(b,g)
    return b
def kappa(xs):
    # e2 entrywise mod 2 for 0/1 tensors (Teichmuller = 0/1 lift)
    k=0
    for a,b in itertools.combinations(xs,2): k^=a&b
    return k
def search(n1,n2,n3,D,fix_first=True,maxex=3):
    R,tan,T=setup(n1,n2,n3); keys=sorted(R)
    x1s=[T(1,1,1)] if fix_first else keys
    tot=bad=0; exs=[]
    for x1 in x1s:
        for rest in itertools.combinations_with_replacement(keys,D-2):
            s=x1
            for r in rest: s^=r
            if s not in R: continue
            xs=[x1,*rest,s]; tot+=1
            B=span(g for x in xs for g in tan[x])
            k=kappa(xs)
            if reduce(B,k):
                bad+=1
                if len(exs)<maxex: exs.append([R[x] for x in xs])
    return tot,bad,exs
if __name__=="__main__":
    n1,n2,n3=map(int,sys.argv[1].split('x')); D=int(sys.argv[2])
    print(sys.argv[1],D,search(n1,n2,n3,D))
