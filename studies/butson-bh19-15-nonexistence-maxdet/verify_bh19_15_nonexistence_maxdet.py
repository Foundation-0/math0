from itertools import combinations, combinations_with_replacement, product
from collections import Counter, defaultdict
from functools import cache
from math import isqrt, prod

def check(b):
    if not b:
        raise ValueError("failed certificate")

def parts(k):
    for a in combinations_with_replacement(range(1,20),k):
        if sum(a)==19:
            yield a[::-1]

four=[]
for r in parts(4):
    q=prod(9+15*x for x in r)
    d=q-sum(5*x*(q//(9+15*x)) for x in r)
    if d>=0:
        four.append((r,d))
check(four==[((16,1,1,1),107*1728),((15,2,1,1),32*1053)])
check(all(107%i for i in range(2,11)) and 1728%107 and 1053%2)
print("four",four)

def hist(n):
    return [(a,b,n-a-b) for a in range(n+1) for b in range(n-a+1)]

def norm(x,y):
    return x*x-x*y+y*y

@cache
def domain(r,C):
    D=defaultdict(list)
    for H in product(*map(hist,C)):
        U=[(a-c,b-c) for a,b,c in H]
        s,t=map(sum,zip(*U))
        if t%3==0 and 3*sum(norm(*p) for p in U)-norm(s,t)==113+15*r:
            D[tuple((3*x-s,3*y-t) for x,y in U)].append(H)
    return D

def profiles():
    S=[r for k in (1,2,3) for r in parts(k)]
    for R,C in product(S,S):
        if R<C or sum(x*x for x in R)!=sum(x*x for x in C):
            continue
        X=[domain(r,C) for r in R]
        Y=[domain(c,R) for c in C]
        for V in product(*X):
            W=list(zip(*V))
            if any(w not in d for w,d in zip(W,Y)):
                continue
            L=[d[v] for d,v in zip(X,V)]
            M=[d[w] for d,w in zip(Y,W)]
            if any(R[i]*l[0][j][k]!=C[j]*m[0][i][k]
                   for i,l in enumerate(L) for j,m in enumerate(M)
                   if len(l)==len(m)==1 for k in range(3)):
                continue
            check(R==C and len(R)==2 and L==M and all(len(l)==1 for l in L))
            (a,b),(c,d)=[l[0] for l in L]
            z=b.index(R[1])
            check(c[z]==R[0])
            yield min(tuple(tuple(h[(z+s*k)%3] for k in range(3))
                            for h in (a,d)) for s in (1,-1))

P=Counter(profiles())
check(P=={((0,5,6),(3,2,3)):2,((1,3,6),(2,2,5)):2})
print("profiles",sorted(P.items()))

def cores(h):
    n=sum(h)
    rows=[]
    for s in combinations(range(n),h[0]):
        for t in combinations(sorted(set(range(n))-set(s)),h[1]):
            rows.append(tuple(0 if i in s else 1 if i in t else 2 for i in range(n)))
    def compatible(p,q):
        return (sum(x!=y for x,y in zip(p,q))==6 and
                sum((x-y)%3 for x,y in zip(p,q))==9)
    def rec(rs,can,tied):
        for j,r in enumerate(can):
            if len(can)-j<n-len(rs):
                break
            if any(r[i]>r[i+1] for i in tied):
                continue
            if len(rs)==n-1:
                yield rs+(r,)
            else:
                yield from rec(rs+(r,),[t for t in can[j+1:] if compatible(r,t)],
                               [i for i in tied if r[i]==r[i+1]])
    yield from rec((),sorted(rows),range(n-1))

def lift(A,m):
    piv={}
    def reduce5(h):
        while h:
            p=min(h)
            x=h[p]
            if p not in piv:
                piv[p]={u:y*pow(x,-1,5)%5 for u,y in h.items()}
                return False
            for u,y in piv[p].items():
                z=(h.get(u,0)-x*y)%5
                if z:
                    h[u]=z
                else:
                    h.pop(u,None)
        return True
    for i in range(19):
        for j in range(i):
            for k in range(3):
                reduce5({19*r+t:v for r,v in ((i,1),(j,4)) if r
                         for t in range(19) if (A[i][t]-A[j][t])%3==k})
    for i in range(1,m):
        for j in range(m):
            check(reduce5({19*i+j:1}))
        if m==10:
            check(reduce5({19*i+j:1 for j in (10,11,14)}))
    return 342-len(piv)

for h,g in sorted(P):
    X,Y=list(cores(h)),list(cores(g))
    m=sum(h)
    cnt=Counter()
    for a,b in product(X,Y):
        A=[r+(0,)*len(b) for r in a]+[(0,)*m+r for r in b]
        for i,j in combinations(range(19),2):
            ds=[(x-y)%3 for x,y in zip(A[i],A[j])]
            check([ds.count(k) for k in range(3)]==
                  ([13,3,3] if (i<m)==(j<m) else [3,8,8]))
        cnt[lift(A,m)]+=1
    print("cores",m,len(X),len(Y),sorted(cnt.items()))
    check(cnt==({24:8,4:6,16:2} if m==11 else {12:4,38:1}))

for x,y in product(range(5),repeat=2):
    z=(-x-y)%5
    check(sum(i==j for i,j in combinations([0,x,y,z],2))==1+5*(x==y==0))
check(all(10+5*k!=12 for k in range(11)))

def entry(i,j):
    a,x=divmod(i,5)
    b,y=divmod(j,5)
    return (((4,2),(1,2))[a][b]*x*x+(1+a*b)*x*y+(1-a)*(1+b)*y*y)%5
H=[[entry(i,j) for j in range(10)] for i in range(10)]
def valid(H):
    return (len(H)==10 and all(len(r)==10 and all(type(x)==int and 0<=x<5 for x in r) for r in H)
            and all(sorted((x-y)%5 for x,y in zip(r,s))==[0,0,1,1,2,2,3,3,4,4]
                    for r,s in combinations(H,2)))
check(valid(H))
bad=0
for i,j,k in product(range(10),range(10),range(1,5)):
    H[i][j]=(H[i][j]+k)%5
    check(not valid(H))
    H[i][j]=(H[i][j]-k)%5
    bad+=1
print('BH(10,5)',bad,'rejected')
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def bareiss(A):
    n=len(A)
    if not all(len(r)==n and all(type(x)==int and abs(x)==1 for x in r) for r in A):
        raise ValueError("alphabet")
    B=[list(r) for r in A]
    prev=sgn=1
    for k in range(n-1):
        j=next((i for i in range(k,n) if B[i][k]),None)
        if j is None:
            return 0
        if j!=k:
            B[k],B[j]=B[j],B[k]
            sgn=-sgn
        p=B[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                B[i][j],r=divmod(B[i][j]*p-B[i][k]*B[k][j],prev)
                check(r==0)
        prev=p
    return sgn*B[-1][-1]

H=[[(-1)**((i&j).bit_count()) for j in range(64)] for i in range(64)]
for rows,mask in [
    ((28,19,20,27),0x0069006900690069),
    ((37,42,1,14),0x6090609009060906),
    ((62,19,27,54),0xa500a5005a005a00),
    ((31,0,47,48),0x9669000000006996),
    ((0,1,2,3),0x2222260222226220),
    ((48,29,0,45),0x0000a55a5aa50000),
    ((45,37,19,27),0x003c00c300c3003c)]:
    for i in rows:
        H[i]=[(-x if mask>>j&1 else x) for j,x in enumerate(H[i])]
    if rows[0] in (31,0,48,45):
        H=list(map(list,zip(*H)))
check(all(dot(x,y)==0 for x,y in combinations(H,2)))
check(abs(bareiss(H))==64**32)
H[2],H[54]=H[54],H[2]
p=[prod(col) for col in zip(*H[:3])]
N=[[x*y for x,y in zip(r,p)] for r in H]
N=[r if sum(r)>=0 else [-x for x in r] for r in N]
check(sum(map(sum,N))==464)
S={j for j in range(64) if all(r[j]==1 for r in N[:3])}
check(len(S)==16)
A=[[1]*65]+[[-1]+[-x if i>=3 and j in S else x for j,x in enumerate(r)]
             for i,r in enumerate(N)]
lo=148*16**31
check(abs(bareiss(A))==lo*2**64)
for k in range(100):
    i,j=divmod(k*41,65)
    A[i][j]*=-1
    check(abs(bareiss(A))!=lo*2**64)
    A[i][j]*=-1
print("g65 lower",lo,"100 rejected")

check(3*27-38>3*isqrt(153) and 65-42>19)
for u in range(1,13):
    b=19-max(0,(3*u+1)//2-3)
    check((65-4*u)**2>3*(3+8*b))
for u in range(5,10):
    a=17 if u==9 else 19
    check(u*((u-1)*(65-u)+(u+a)**2)<3*64*(65-u))
check(129+8*(19+9)<19**2 and 129+16*19<21**2)
check(2*57-4*8>4*19 and 4*65+12>8*16)
D=10**50
z=isqrt(14*D*D//13)
def upper(w):
    return isqrt((65*D+64*w)*(65*D-w)**64//(D**65*2**128))
U=upper(z)
check(upper(z+1)==U and lo<U<isqrt(129*16**64))
print("g65 upper",U)

W=set()
for t in product((-3,1,5),repeat=11):
    a=1-2*sum(t)
    c=(a,)+t+t[::-1]
    if abs(a)<=5 and dot(c,c)<=199:
        W.add(tuple(dot(c,(c+c)[s:]) for s in range(12)))
matches=sum((222-p[0],)+tuple(-10-x for x in p[1:]) in W for p in W)
check((len(W),matches)==(3850,0))
print("LP115",len(W),matches)
