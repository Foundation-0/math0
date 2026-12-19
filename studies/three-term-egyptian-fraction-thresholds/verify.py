from fractions import Fraction as F
from math import isqrt

def triples(n, cap):
    for z in range(n + 1, cap + 1):
        lo = 1 + (n*z - 1) // (3*z - 2*n)
        for x in range(lo, n):
            den = 3*x*z - n*(x + z)
            if den > 0:
                y, r = divmod(n*x*z, den)
                if not r and x < y < z:
                    yield x, y, z

def prime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p) + 1))

def check(ok, case):
    if not ok:
        raise ValueError(case)

count = 0
for p in range(11, 501):
    if prime(p):
        for k in (1, 2):
            n = p*(k*p - 2)
            w = (n - p + 3 - k, n, n + p)
            check(sum(F(1, a) for a in w) == F(3, n), w)
            check(next(triples(n, n+p))[-1] == n+p, (p, k))
            count += 1

for p in range(5, 80):
    if prime(p):
        for t in range(2, 100):
            if (2*t) % p and (2*t-3) % p:
                check(not any(triples(p*t, p*t+p-1)), (p, t))

for p in (6, 9, 30):
    n = p*(p-2)
    check(next(triples(n, n+p-1), None) is not None, p)
print(count, "prime cases, 3 composite controls")
