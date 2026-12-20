from fractions import Fraction as F

def check(ok):
    if not ok:
        raise ValueError("bad certificate")

def canon(z):
    b={0:0}
    for x in z:
        a=x^z[0]
        if a not in b:
            k=len(b)
            b.update({v^a:y^k for v,y in b.items()})
    return tuple(b[x^z[0]] for x in z)

def rows(n,L):
    pool={(0,):1}
    for _ in range(n-1):
        d={}
        for h,m in pool.items():
            k=1<<max(h).bit_length()
            for x in range(k+(k<L)):
                d[h+(x,)]=m*(L-k if x==k else 1)
        pool=d
    while pool:
        h=next(iter(pool))
        stack=[h]
        weight=0
        while stack:
            z=stack.pop()
            if z in pool:
                weight+=pool.pop(z)
                for i in range(1,n):
                    stack.append(canon(z[:i-1]+(z[i],z[i-1])+z[i+1:]))
        yield h,weight

def vertices(n,cols=(),lo=0):
    if len(cols)==4:
        m=24
        for x in set(cols):
            m//=(1,1,2,6,24)[cols.count(x)]
        v=(0,)+tuple(sum(((x>>i)&1)<<j for j,x in enumerate(cols))
                     for i in range(n-1))
        yield v,m
    else:
        for x in range(lo,1<<(n-1)):
            yield from vertices(n,cols+(x,),x)

def dimension(s,E,n):
    r=0
    labels=list(range(n))
    for i,(a,b) in enumerate(E):
        if s>>i&1:
            u,v=labels[a],labels[b]
            if u==v: r+=1
            else: labels=[u if x==v else x for x in labels]
    return r

def count(n):
    L=1<<(n-3)
    E=[(i,j) for i in range(n) for j in range(i)]
    allmask=(1<<len(E))-1
    V=[]
    for v,m in vertices(n):
        q=s=0
        for j,(i,k) in enumerate(E):
            t=(v[i]^v[k]).bit_count()
            if t in (1,2): q|=1<<j
            if t==1: s|=1<<j
        V.append((q,s,m))
    check(sum(m for q,s,m in V)==16**(n-1))
    check(sum(w for h,w in rows(n,L))==L**(n-1))
    hist={}
    dim={}
    rank=[0,0,0]
    for h,w in rows(n,L):
        eq=sum(1<<j for j,(a,b) in enumerate(E) if h[a]==h[b])
        D={0}
        for i in range(1,n):
            for j in range(n-3):
                col=sum(1<<e for e,(a,b) in enumerate(E) if i in (a,b) and (h[a]^h[b])>>j&1)
                D.update({z^col for z in D})
        weight=w*L**(n-1)//len(D)
        for q,s,m in V:
            a=eq&s
            for c,d in ((0,allmask^q),(1,q^a)):
                if d in D:
                    if a not in dim: dim[a]=dimension(a,E,n)
                    ws=[0]*L
                    for j,(i,k) in enumerate(E):
                        if a>>j&1: ws[h[i]]+=1
                    z=sorted((x for x in ws if x),reverse=True)
                    key=(c,*z,*([0]*(3-len(z))),dim[a])
                    hist[key]=hist.get(key,0)+weight*m
                    if c and dim[a]:
                        j=max(h).bit_length()
                        rank[j]+=weight*m*dim[a]*2**(dim[a]-1)
    scale=1<<(10 if n==5 else 16)
    if n==6:
        check(rank==[scale*x for x in (2320,4515,1890)])
        check(2*rank[2]>rank[0])
    check(all(w%scale==0 for w in hist.values()))
    return {k:w//scale for k,w in hist.items()}


def phase(x,i):
    return (x%(1<<i)).bit_count()&1

def signs(f):
    for x in range(16):
        for i in range(4):
            check(f(x,i)==f(x^(1<<i),i))
            for j in range(i):
                check(f(x,i)^f(x^(1<<j),i)^f(x,j)^f(x^(1<<i),j)==1)

def balanced(M):
    for A in (M,tuple(zip(*M))):
        for row in A:
            check(sum(row)==2 and min(row)>=0)

def verify(n,H,old,prior,r,poly,g,r_tight=None,g_tight=None,bracket=None):
    k=22 if n==5 else 34
    check(0<r<=F(1,2))
    T=W=R=A=K=U=0
    z=[0]*10
    for (c,a,b,h,d),w in H.items():
        e=a+b+h
        if (a,b,h)==(2,0,0): T+=w
        W+=(w<<d)*(a*b+a*h+b*h)
        if c==0:
            p=[w]
            for _ in range(e):
                p=[y-x for x,y in zip([0]+p,p+[0])]
            for j,t in enumerate(p): z[j]+=t
            if d:
                check((a,b,h,d)==(4,0,0,1))
                R+=w
                z[4]-=w
        else:
            z[e]+=w<<d
            if d:
                if (a,b,h)==(4,0,0): A+=w
                u=w*d*2**(d-1)
                K+=u
                U+=F(u,2**(a-4))
    check(z==poly and 2*A>=R>U)
    gap=T-W-4*max(0,K-R)
    check(gap==(2040 if n==5 else 90500))
    def value(x):
        return sum(t*x**j for j,t in enumerate(z))/(1<<k)
    def derivative(x):
        return sum(j*t*x**(j-1) for j,t in enumerate(z) if j)
    check(derivative(F(0))<0<derivative(F(3,8)))
    check(value(old)==prior and value(r)+F(1,10**g)<prior)
    v_tight=None
    if r_tight is not None:
        check(0<r_tight<=F(1,2))
        v_tight=value(r_tight)
        check(v_tight+F(1,10**g_tight)<value(r))
    if bracket is not None:
        lo,hi=bracket
        check(0<lo<hi<=F(1,2))
        check(derivative(lo)<0<derivative(hi))
    return gap,value(r),v_tight

def reject(f,*args):
    try:
        f(*args)
    except ValueError:
        return
    raise RuntimeError("control accepted")

cases=[
 (5,F(3417,9883),F(1610998912284106855769456749,977085763430832241672736210944),
  F(15033,43480),[7459,-3220,5010,-770,185,0,40,0,0,0],18,
  F(157879,456634),23,(F(71423,206577),F(157879,456634))),
 (6,F(1609,5682),F(74914549705283230600451866438529054135,
  1657108492662805434606443703473304860884992),
  F(19547,69028),[801256,-175500,320700,-30420,12420,1002,2640,0,240,320],22,
  F(88766,313467),26,(F(88766,313467),F(19547,69028)))]

signs(phase)
balanced(((2,0),(0,2)))
reject(balanced,((2,2),(0,0)))
reject(balanced,((2,0),(2,0)))
check(F(2**2+0**2,2)==2)
def cycle4(M1,M2,M3,M4):
    """t(C4; M1..M4) = tr(M1 M2 M3 M4) / n^4 for n x n matrices, computed directly."""
    n=len(M1)
    def mul(A,B):
        return tuple(tuple(sum(A[i][k]*B[k][j] for k in range(n)) for j in range(n))
                     for i in range(n))
    P=mul(mul(M1,M2),mul(M3,M4))
    return F(sum(P[i][i] for i in range(n)),n**4)

M=((3,-1),(-1,3))
Mflip=((-1,3),(3,-1))
# Both matrices have unit row and column averages (rows sum to 2) but negative entries.
check(all(sum(row)==2 for A in (M,Mflip,tuple(zip(*M)),tuple(zip(*Mflip))) for row in A))
# Four copies of M: t(C4;M) = 17.  Three copies of M and one of the flipped matrix:
# t = -15, which is what non-negativity of the kernel rules out.
check(cycle4(M,M,M,M)==17)
check(cycle4(M,M,M,Mflip)==-15)
reject(balanced,M)
reject(balanced,Mflip)
reject(signs,lambda x,i:0)
reject(signs,lambda x,i:phase(x,i)^(x==0 and i==0))
for n,old,prior,r,z,g,rt,gt,br in cases:
    H=count(n)
    gap,v,vt=verify(n,H,old,prior,r,z,g,rt,gt,br)
    print("K",n,"rows",len(H),"gap",gap,"upper",v,"tight",vt)
    reject(verify,n,H,old,prior,old,z,g)
    reject(verify,n,H,old,prior,F(3,5),z,g)
    reject(verify,n,H,old,prior+F(1,10**60),r,z,g)
    reject(verify,n,H,old,prior,r,z,g-1)
    bad=H.copy()
    bad[0,4,0,0,1]-=1
    reject(verify,n,bad,old,prior,r,z,g)
    reject(verify,n,H,old,prior,r,z,g,r,gt,br)
    reject(verify,n,H,old,prior,r,z,g,rt,gt,(br[1],br[0]))
print("PASS 20 controls rejected")
