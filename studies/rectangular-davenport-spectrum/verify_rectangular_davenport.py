from itertools import combinations, product
from math import gcd

def check(actual, claim):
    if claim != actual:
        raise RuntimeError((actual, claim))

cases = triples = rejected = 0
for m in range(2, 8):
    for n in range(m, 9):
        top = 4*m*n
        seen = set()
        points = product(range(-m, m+1), range(-n, n+1))
        for (x,u),(y,v),(z,w) in combinations(points, 3):
            triples += 1
            a,b,c = y*w-z*v, z*u-x*w, x*v-y*u
            if min(a,b,c) > 0 or max(a,b,c) < 0:
                length = abs(a+b+c)//gcd(a,b,c)
                if length > top-2*m:
                    seen.add(length)
        predicted = {top-i*j for i in range(1, 2*m)
                     for j in range(1, (2*m-1)//i+1)
                     if gcd(i,m) == gcd(j,n) == gcd(2*m-i,2*n-j) == 1}
        check(seen, predicted)
        check(top-2*m+1 in seen, True)
        cases += 1
        for k in range(top-2*m+1, top+1):
            try:
                check(seen, predicted ^ {k})
            except RuntimeError:
                rejected += 1
            else:
                raise RuntimeError("accepted altered spectrum")
if rejected < 10:
    raise RuntimeError("too few controls")
print(cases, triples, rejected)
