from fractions import Fraction as F
from math import isqrt

def check(ok, case):
    if not ok:
        raise RuntimeError(case)

def search(p, q, cap, r=4, lo=1):
    if r == 1:
        v, rem = divmod(q, p)
        if not rem and lo <= v <= cap:
            yield (v,)
        return
    # For the next v, 1/v + (r-1)/cap <= p/q <= r/v.
    a = p*cap - (r-1)*q
    if a <= 0:
        return
    lo = max(lo, (q*cap+a-1)//a)
    for v in range(lo, min(cap, r*q//p)+1):
        for tail in search(p*v-q, q*v, cap, r-1, v):
            yield (v,) + tail

def value(xs):
    return sum(F(1, x) for x in xs)

for t in range(26):
    a = 5*t+4
    n0 = a*(3*a-1)
    m0 = 3*a*(4*t+3)
    for d in range(1, 5):
        n, m = d*n0, d*m0
        sol = (m-d*(4*t+3), m, m, m)
        h = (isqrt(1+4*d*t)-1)//2
        check(value(sol) == F(5, n), (d,t,"identity"))
        check(value((*sol[:3], m-1)) != F(5, n), (d,t,"mutation"))
        check(not any(search(5, n, m-1)), (d,t,"smaller"))
        check(list(search(5, n, m+h)) == [sol], (d,t,"gap"))
    v = 4*n0
    check(v < 5*m0 and list(search(5, 5*n0, v)) == [(v,)*4], (5,t))
print("104 optima and gaps, 104 mutations, 26 scale-5 controls passed")
