"""Integer prefix weights by graph recursion on actual integers."""
from fractions import Fraction
from functools import lru_cache
from math import gcd,lcm,prod

def spectrum(n):
    join=[0]*17
    for d in range(1,17):
        for e in range(1,d):
            if gcd(n-d,n-e)>1: join[d]|=1<<(e-1)
    @lru_cache(maxsize=None)
    def solve(mask):
        if not mask: return 0
        d=mask.bit_length()
        rest=mask^(1<<(d-1))
        return max(solve(rest),unit//d+solve(rest & ~join[d]))
    strict=0
    last=0
    row=[]
    for d in range(1,17):
        primorial=prod(p for p in primes if p<=d)
        if gcd(n-d,primorial)==1: strict+=unit//d
        excess=solve((1<<d)-1)-strict
        if excess<last or (excess==sum(unit//p for p in primes if p<=d))!=(n%primorial==0):
            raise ArithmeticError(n,d)
        row.append(excess)
        last=excess
    solve.cache_clear()
    return row

unit=lcm(*range(1,17))
primes=[k for k in range(2,17) if all(k%p for p in range(2,k))]
period=prod(primes)
t=[0]*16
for r in range(period):
    R=spectrum(period+r)
    print(*R)
    for i,v in enumerate(R): t[i]+=v
for y,s in enumerate(t,1):
    print("mean",y,Fraction(s,unit*period))
