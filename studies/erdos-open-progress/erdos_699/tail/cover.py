"""CRT cover for 7,9..119, all j, using only integer arithmetic."""
from itertools import combinations
def primes(n):
    return [p for p in range(2,n) if all(p%a for a in range(2,p))]

def cover(i0,i1,a,b):
    ps=primes(i1)
    count=0
    first=len(primes(i0))
    candidates=set()
    for L in range(29,80):
        lo=max(10**9,1<<L)
        hi=min(10**24+1,2<<L)
        D=1<<(2*a*L//b)
        for p,q in combinations(ps,2):
            P=p
            Q=q
            while P*Q<D:
                Q*=q
            while P<hi:
                while Q>q and P*(Q//q)>=D:
                    Q//=q
                if Q<hi:
                    M=P*Q
                    if M<D or D<hi:
                        raise ArithmeticError('bounds')
                    count+=1
                    y=P*pow(P,-1,Q)
                    for diff in range(1,i1):
                        z=y*diff%M
                        for sign,t in ((1,z),(-1,M-z)):
                            if t>=hi or t+i1<=lo:
                                continue
                            for r in range(max(0,-diff*sign),i1-max(0,diff*sign)):
                                if lo<=t+r<hi:
                                    candidates.add(t+r)
                P*=p
    hits=0
    for n in sorted(candidates):
        accum=1
        for t,p in enumerate(ps,1):
            x=p
            while n%x<i1:
                x*=p
            accum*=x//p
            if t<first:
                continue
            if accum**b>=n**(a*t):
                hits+=1
                if hits<6:
                    print('loose upper bound',n,t,accum)
    print(i0,i1,a,b,count,len(candidates),hits,flush=True)
    if hits:
        raise ArithmeticError("remaining rows")
for box in [(7,9,3,5),(10,24,16,25),(25,49,3,4),(50,119,87,100)]:
    cover(*box)
