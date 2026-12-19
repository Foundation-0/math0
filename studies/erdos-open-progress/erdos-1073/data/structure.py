"""Disjoint classifications of the fully cross-checked X=10^12 pairs."""
from collections import Counter, defaultdict
from pathlib import Path
from math import isqrt, prod

here = Path(__file__).resolve().parent
compute = here.parent / 'compute'
X = 10**12
raw = (compute/'pairs_1e12.txt').read_bytes()
if raw != (compute/'reflected_1e12.txt').read_bytes():
    raise ValueError("different lists")
hits = defaultdict(list)
Wilson = set()
for line in (compute/'prime_1e12.hits').read_bytes().splitlines():
    n,q,e = map(int,line.split())
    hits[n].extend([q]*e)
    if n+1 == q:
        Wilson.add(q)
R = isqrt(X-1)
sieve = bytearray([1])*(R+1)
for d in range(2,isqrt(R)+1):
    if sieve[d]:
        sieve[d*d::d] = bytes(len(sieve[d*d::d]))
if Wilson != {p for p in range(2,R+1) if sieve[p]}:
    raise ValueError("Wilson hits")
print("Wilson hits",len(Wilson))
by_u = {}
for line in raw.splitlines():
    u,n = map(int,line.split())
    if u in by_u:
        raise ValueError("more than one witness, revise classification")
    t = u
    fs = []
    for q in hits[n]:
        if t%q == 0:
            t //= q
            fs.append(q)
    if len(fs)<2 or t!=1 or prod(fs)!=u:
        raise ValueError((u,n,fs))
    by_u[u] = n,fs
print("x A pair squarefreePair square triple higher q<2pPair WilsonPair pHalfPair qHalfPair otherPair p^13<x^5Pair")
for j in range(4,13):
    x=10**j
    D = [(n,fs) for u,(n,fs) in by_u.items() if u<x]
    S = [(n,*fs) for n,fs in D if len(fs)==2]
    f = Counter('Wilson' if n+1==p else 'pHalf' if 2*n+1==p else 'qHalf' if 2*n+1==q else 'other'
                for n,p,q in S)
    print(x,len(D),len(S),sum(p!=q for n,p,q in S),sum(p==q for n,p,q in S),
      sum(len(fs)==3 for n,fs in D),sum(len(fs)>3 for n,fs in D),sum(q<2*p for n,p,q in S),
      *(f[k] for k in ('Wilson','pHalf','qHalf','other')),sum(p**13<x**5 for n,p,q in S))
print("all patterns",Counter(tuple(sorted(Counter(fs).values())) for n,fs in D))
print("n+1=min factor",sum(n+1==fs[0] for n,fs in D))
print("large prime >=355000000",sum(fs[-1]>=355000000 for n,fs in D))
print("largest witness",max(D))
print("most moduli at one n",Counter(n for n,fs in D).most_common(6))
print("most prime hits at one n",max((len(set(v)),n,v) for n,v in hits.items()))
for Y in (100,1000,10000):
    P = [p for p in Wilson if 5<=p<=Y]
    E = [(p,q) for p in P for q in set(hits[p-1]) if p<q<p*p]
    print("Y total p, qualifying p, qualifying (p,q) with p<q<p^2",Y,len(P),len(set(p for p,q in E)),len(E))
for y in (10**i for i in range(2,7)):
    P = {p for p in Wilson if y//10<=p<y}
    short = [(p,q) for p in P for q in set(hits[p-1]) if p<q<2*p and p*q<X]
    print("decade end, p, Wilson pairs q<2p with pq<X, distinct p",y,len(P),len(short),len(set(p for p,q in short)))

print("x followed by B_K(x) for K=2,3,4,5,6,8,10,12,20")
for j in range(4,13):
    x = 10**j
    T = [(u,n) for u,(n,fs) in by_u.items() if u<x and len(fs)==2]
    print(x,*(sum(u<=n**k for u,n in T) for k in (2,3,4,5,6,8,10,12,20)))
print("K, B_K(X), distinct primes occurring, distinct witnesses, Wilson pairs, squares")
for k in (2,3,4,5,6,8,10,12,20):
    T = [(n,fs) for u,(n,fs) in by_u.items() if len(fs)==2 and u<=n**k]
    print(k,len(T),len({p for n,fs in T for p in fs}),len({n for n,fs in T}),
          sum(n+1==p for n,(p,q) in T),sum(p==q for n,(p,q) in T))
print("square lifts (p,n)",sorted((p,n) for n,p,q in S if p==q))
print("maximal K needed for B(X)",max((next(k for k in range(2,100) if p*q<=n**k),n,p,q)
                                        for n,p,q in S))

