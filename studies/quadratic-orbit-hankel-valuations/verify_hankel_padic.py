from itertools import combinations, permutations, product
from math import gcd, prod

def check(ok):
    if not ok:
        raise RuntimeError("prediction failed")

def minor(u, I, J):
    return sum((-1)**sum(p[i] > p[j] for i,j in pairs)
               * prod(u[i+J[k]] for i,k in zip(I,p))
               for p in permutations(range(3)))

def val(x,p):
    check(x != 0)
    n = 0
    while x % p == 0:
        x //= p
        n += 1
    return n

def dot(A,B):
    return sum(x*y for x,y in zip(A,B))

def verify(W):
    check(sum(n != dot(I,W)*a + b for I,a,b,n in data) == 0)

pairs = list(combinations(range(3),2))
W = (3,2,1)*2
data = []
total = rejected = 0
for q,v in [(4,4),(-4,12),(8,-16),(3,-6),(-9,27),(5,10),
            (7,-7),(12,24),(-30,60),(6,2),(2,-2),(5,3)]:
    u = [v]
    for _ in range(10):
        u.append(q*(u[-1]+u[-1]**2))
    d = gcd(q,v)
    if (q,v) == (6,2):
        check(val(minor(u,range(3),range(3)),2) == 19)
    for I,J in product(combinations(range(6),3), repeat=2):
        D = minor(u,I,J)
        K = q**dot(I+J,W)*v**6
        check((D+2*K) % (d*K) == 0)
        total += 1
        for p in (2,3,5,7):
            if d % (4 if p == 2 else p) == 0:
                data.append((I+J,val(q,p),6*val(v,p)+val(2,p),val(D,p)))
verify(W)
for i,s in product(range(6),(-1,1)):
    try:
        verify(W[:i]+(W[i]+s,)+W[i+1:])
    except RuntimeError:
        rejected += 1
    else:
        raise RuntimeError("mutant survived")
check((total,len(data),rejected) == (4800,4400,12))
print(total,len(data),rejected)
