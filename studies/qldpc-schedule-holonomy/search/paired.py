"""Theorem C against brute force: (1) for random label schedules, paired <=> commutes on the test code over
Z_{mn}, and paired => commutes on random codes; (2) least depth of a paired schedule, by SAT."""
import random, itertools, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from holo import solve
random.seed(7)
def odd_pairs(m,n,N,a,b,xl,xr,zl,zr):
    bad=0
    for h in range(N):           # X-check 0 against Z-check h; every other pair is a translate
        c=0
        for s in range(m):
            for t in range(n):
                if (a[s]+b[t])%N==h: c+=(xl[s]<zl[t])+(xr[t]<zr[s])
        bad+=c%2
    return bad
tot=pp=0
for m,n in itertools.product(range(1,5),repeat=2):
    for i in range(3000):
        R=m+n+2; r=lambda k:[random.randrange(R) for _ in range(k)]
        xl,xr,zl,zr=r(m),r(n),r(n),r(m)
        if i%2: xl=zr=[(R//2)]*m; zl=[random.choice((0,R-1)) for _ in range(n)]; xr=[R-1-t for t in zl]
        p=all((xl[s]<zl[t])==(xr[t]<zr[s]) for s in range(m) for t in range(n))
        N=m*n; q=odd_pairs(m,n,N,list(range(m)),[m*t for t in range(n)],xl,xr,zl,zr)==0
        if p!=q: raise AssertionError('paired equivalence failed')
        tot+=1; pp+=p
        if p:
            N=random.randrange(1,30)
            if odd_pairs(m,n,N,[random.randrange(N) for _ in range(m)],[random.randrange(N) for _ in range(n)],xl,xr,zl,zr)!=0: raise AssertionError('paired schedule failed on random code')
print('test-group equivalence checked on',tot,'schedules,',pp,'of them paired')
for m,n in itertools.product(range(1,6),repeat=2):
    E=[('X',0,'L')]*m+[('X',0,'R')]*n+[('Z',0,'L')]*n+[('Z',0,'R')]*m
    F=[[(s,m+n+t),(m+t,m+2*n+s)] for s in range(m) for t in range(n)]
    D=1
    while not solve(E,D,F,getmodel=False)[0]: D+=1
    if D!=m+n+m*n%2: raise AssertionError((m,n,D))
print('least paired depth = m+n+(mn mod 2) for all m,n <= 5')
