import json
from fractions import Fraction
P=[2,5,13,17,29,41,61,181,241,281,421,541,1009,1601,2161,2521,3041,8641,20641,31249,103681,109441,141961,721561,1461601,35239681,764940961,8288823481,10783342081,571385160581761]
N=5040
DV=[d for d in range(1,N+1) if N%d==0]
def fibpair(n,m):
    if n==0: return (0,1%m)
    a,b=fibpair(n>>1,m)
    c=(a*((2*b-a)%m))%m; d=(a*a+b*b)%m
    return (d,(c+d)%m) if n&1 else (c,d)
def isprime(n):
    if n<2: return False
    for p in [2,3,5,7,11,13,17,19,23,29,31,37]:
        if n%p==0: return n==p
    d=n-1;s=0
    while d%2==0: d//=2;s+=1
    for a in [2,3,5,7,11,13,17,19,23,29,31,37]:
        x=pow(a,d,n)
        if x in(1,n-1): continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1: break
        else: return False
    return True
res={}
for p in P:
    if not (isprime(p) and (p%4==1 or p==2)): raise SystemExit(f"bad prime {p}")
    z=next(d for d in DV if fibpair(d,p)[0]==0); res[p]=z
print(res)
w=[(z if z%2 else z//2) for z in res.values()]
open('prob30.txt','w').write(f"{len(P)}\n"+' '.join(map(str,w))+"\n"+' '.join(map(str,P))+"\n")
print(sum(Fraction(1,x) for x in w))
