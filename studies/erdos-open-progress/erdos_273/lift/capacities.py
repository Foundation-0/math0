"""Count all primes permitting a one-step lift or at most one child."""
from math import gcd, isqrt
def prime(n):
    return n>1 and all(n%k for k in range(2,isqrt(n)+1))
for D in (60,360,420,75600,6350400,381024000,4989600):
    small=[d for d in range(1,isqrt(D)+1) if D%d==0]
    ds=set(small+[D//d for d in small])
    counts={}
    for p in range(2,len(ds)+2):
        if prime(p) and gcd(p,D)==1:
            counts[p]=sum(prime(2*p*d+1) for d in ds)
    print('D',D,'tau',len(ds),'full',sum(c>=p for p,c in counts.items()),
          'one_left',sum(c==p-1 for p,c in counts.items()))
    print('one-step eligible or one survivor',[(p,c) for p,c in counts.items() if c>=p-1])
