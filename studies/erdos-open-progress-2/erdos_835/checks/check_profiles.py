"""Exact checks of ANCHORS and CUBIC_ARITHMETIC. Cell indices use ABC bits."""
from itertools import permutations, combinations
from math import factorial, comb, prod
from collections import Counter

def require(ok,msg):
    if not ok:
        raise ArithmeticError(msg)

def quotient(x,y):
    a,b=divmod(x,y)
    require(b==0,(x,y))
    return a

def delta_power(m):
    terms=[]
    for a in range(4):
        for b in range(a,4):
            terms.append(((a,7-a,b,7-b),1 if a==b else -2))
    terms.extend([((0,3,5,6),4),((1,2,4,7),4)])
    d={(0,)*8:1}
    for _ in range(m):
        e=Counter()
        for v,c in d.items():
            for indices,coef in terms:
                t=list(v)
                for x in indices:
                    t[x]+=1
                e[tuple(t)]+=c*coef
        d=e
    return d

def profiles(k):
    # First fix the four AB totals. Choose counts outside C in each cell.
    for i in range(k+1):
        for j in range(i+1):
            for ell in range(k-i+1):
                for h in range(k-i+1):
                    r=k-j-ell-h
                    if 0<=r<=i:
                        yield (r,i-r,h,k-i-h,ell,k-i-ell,j,i-j)

def actions():
    for perm in permutations(range(3)):
        for mask in range(8):
            def apply(x):
                return mask ^ sum(((x>>a)&1)<<b for b,a in enumerate(perm))
            yield tuple(apply(x) for x in range(8)),perm,perm[2]==2 and mask<4

patterns=((0,0,0),(0,0,1),(0,1,0),(1,0,0),(0,1,2))
group=list(actions())

def check(k):
    p=k+1
    N=comb(2*k,k)
    D=delta_power(k//2)
    total=negative=mass=0
    for v in profiles(k):
        total+=1
        M=quotient(factorial(k)**2,prod(factorial(z) for z in v))
        mass+=M
        s=[v[j]+v[7] for j in (3,5,6)]
        g=[quotient(M*(-1)**z,comb(k,z)) for z in s]
        sym=[]
        if min(s)>0 and max(s)<k:
            sym=[(perm,fix) for action,perm,fix in group
                 if all(v[i]==v[action[i]] for i in range(8))]
        for pat in patterns:
            b=[p*int(pat[i]==pat[j])-1 for i,j in ((0,1),(0,2),(1,2))]
            t=p*p*int(pat==(0,0,0))-sum(b)-1
            n=quotient(M+sum(x*y for x,y in zip(b,g))+t*D.get(v,0),p*p)
            negative+=int(n<0)
            for z in set(v):
                quotient(z*n,k)
            if sym:
                ok=[fix for perm,fix in sym if all(pat[perm[i]]==pat[i] for i in range(3))]
                quotient(n,sum(ok))
                quotient(quotient(N,p)*n,len(ok))
    require(mass==N*N, "profile enumeration")
    if k>=14:
        require(negative==0,"negative count")
    print("k",k,"profiles",total,"negative patterns",negative,flush=True)

def planes_check():
    # One colour in S(3,4,8), the affine planes of F_2^3.
    blocks=[sum(1<<x for x in t) for t in combinations(range(8),4)
            if t[0]^t[1]^t[2]^t[3]==0]
    require(len(blocks)==14,"plane count")
    D=delta_power(2)
    for a in range(256):
        hist=Counter()
        marks=Counter()
        for b in blocks:
            for c in blocks:
                cells=[4*((a>>v)&1)+2*((b>>v)&1)+((c>>v)&1) for v in range(8)]
                profile=tuple(cells.count(i) for i in range(8))
                hist[profile]+=1
                if a.bit_count()==4:
                    for i,u in enumerate(cells):
                        marks[profile,i,u]+=1
        size=a.bit_count()
        for v,n in hist.items():
            M=quotient(factorial(size)*factorial(8-size),prod(factorial(z) for z in v))
            r=4-v[3]-v[7]
            base=M+4*quotient(M*(-1)**r,comb(4,r))
            if size==4:
                eq=4 if a in blocks else -1
                base+=eq*sum(quotient(M*(-1)**z,comb(4,z)) for z in (v[5]+v[7],v[6]+v[7]))
                base+=(12 if eq==4 else -3)*D.get(v,0)
                for i in range(8):
                    for u in range(8):
                        if (a>>i)&1==u>>2:
                            require(4*marks[v,i,u]==v[u]*n,"marked counts")
            require(base==25*n,"actual S(3,4,8) counts")
    print("S(3,4,8) observed profile counts and marks pass")
def numerator_failures(k,shift=0):
    # Count profile/colour patterns whose numerator is not divisible by p^2.
    p=k+1
    D=delta_power(k//2)
    bad=0
    for v in profiles(k):
        M=quotient(factorial(k)**2,prod(factorial(z) for z in v))
        g=[quotient(M*(-1)**z,comb(k,z)) for z in (v[3]+v[7],v[5]+v[7],v[6]+v[7])]
        for pat in patterns:
            b=[p*int(pat[i]==pat[j])-1 for i,j in ((0,1),(0,2),(1,2))]
            t=p*p*int(pat==(0,0,0))-sum(b)-1
            bad+=int((M+sum(x*y for x,y in zip(b,g))+t*(D.get(v,0)+shift))%(p*p)!=0)
    return bad

def controls():
    # The integrality test must fail when p=k+1 is composite, and when the
    # discriminant coefficient is perturbed at k=16.
    caught=0
    for k in (8,14,20,24,26):
        bad=numerator_failures(k)
        require(bad>0,("composite control passed",k))
        print("control composite k",k,"non-integral patterns",bad)
        caught+=1
    bad=numerator_failures(16,1)
    require(bad>0,"perturbed discriminant passed")
    print("control k 16 with D+1 non-integral patterns",bad)
    caught+=1
    print("controls rejected",caught,"of 6")

planes_check()
for k in (2,4,6,10,12,16,18,22,28,30):
    check(k)
controls()
