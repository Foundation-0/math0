#!/usr/bin/env python3
"""Independent rational enclosure plus optional numerical quadrature for DelsarteLimit."""
from fractions import Fraction as Q
from math import comb
import sys


def need(ok, label):
    if not ok:
        raise ArithmeticError(label)


def enclose(lo, hi):
    """Outward round two rational endpoints to limit later denominator growth."""
    den = 10**25
    need(lo <= hi, "interval order")
    return Q((lo*den)//1,den), -Q((-hi*den)//1,den)


def series(z, beta=False):
    """2K(sqrt(z))/pi or 4*(1/2-beta(k))/k at z=k²."""
    need(0 < z < 1, "series domain")
    n = 220
    s = Q(0)
    for i in reversed(range(n)):
        s = z*s + Q(comb(2*i,i)**2,16**i*(i+1 if beta else 1))
    return enclose(s,s+z**n/(1-z))


def atan_inv(q):
    n = 32
    s = sum(Q((-1)**i,(2*i+1)*q**(2*i+1)) for i in range(n))
    return enclose(s,s+Q(1,(2*n+1)*q**(2*n+1)))


def log_pos(x):
    need(x > 1, "log domain")
    v = (x-1)/(x+1)
    n = 38
    s = 2*sum(v**(2*i+1)/(2*i+1) for i in range(n))
    return enclose(s,s+2*v**(2*n+1)/((2*n+1)*(1-v*v)))


def certify():
    # beta=1/4 iff k*sum_n binom(2n,n)^2 (k²/16)^n/(n+1) = 1.
    a,b = Q(87351896893268236,10**17),Q(87351896893268237,10**17)
    need(a*series(a*a,True)[1] < 1 < b*series(b*b,True)[0], "root signs")
    u,v = atan_inv(5)
    w,x = atan_inv(239)
    pi0,pi1 = 16*u-4*x,16*v-4*w
    need(3 < pi0 < pi1 < 4, "beta branch")
    l0,l1 = log_pos(Q(2))
    # Evaluate the closed form with positive factors only, by interval inclusion.
    A0,A1 = series(a*a)[0],series(b*b)[1]
    B0,B1 = series(1-b*b)[0],series(1-a*a)[1]
    lo = Q(1,2) + log_pos(1/b)[0]/(4*l1) - (1-a*a)*pi1*A1*B1/(8*l0)
    hi = Q(1,2) + log_pos(1/a)[1]/(4*l0) - (1-b*b)*pi0*A0*B0/(8*l1)
    r0,r1 = Q(3495989460321838,10**16), Q(3495989460321840,10**16)
    need(Q(34955,100000) < r0 < lo <= hi < r1 < Q(34965,100000), "rounding proof")
    print("k in (0.87351896893268236,0.87351896893268237)")
    print("R in (0.3495989460321838,0.3495989460321840) via rational series and closed form")


def quadrature():
    import mpmath as mp
    mp.mp.dps = 60
    # Test the original beta integral without using the K/E subtraction.
    def equation(k):
        return mp.quad(lambda x: k*mp.cos(x)**2/mp.sqrt(1-k*k*mp.sin(x)**2),
                       [0,mp.pi/2])/mp.pi-mp.mpf(1)/4
    k = mp.findroot(equation, ('0.87','0.88'))
    def integrand(x):
        if x == 0:
            return 0
        # K(k') = π/(2 AGM(1,k)) avoids loss of 1-x² at the lower endpoint.
        return (mp.ellipk(x*x)-mp.ellipe(x*x))/(2*x*mp.agm(1,x)*mp.log(2))
    r = mp.quad(integrand,[0,k/2,k])
    need(mp.mpf('0.3495989460321838') < r < mp.mpf('0.3495989460321840'), "quadrature")
    print("original integral k =",mp.nstr(k,35),"R =",mp.nstr(r,35))


def kraw(n,j,w):
    return sum((-1)**i*comb(w,i)*comb(n-w,j-i) for i in range(j+1))


def feasible(n,d,A):
    need(A[0]==1 and all(0<=w<=n and (not w or w>=d) and v>=0 for w,v in A.items()),"primal")
    for j in range(n+1):
        need(sum(v*kraw(n,j,w) for w,v in A.items()) >= 0, "MacWilliams coefficient")


def transfer():
    for n in (8,12,16,20):
        m = n//2
        A = {0:1,m:2*n-2,n:1}
        feasible(n,m,A)
        f = lambda w: 1+kraw(n,1,w)+Q(kraw(n,2,w),m)
        need(all(f(w)<=0 for w in range(m,n+1)) and f(0)==sum(A.values())==2*n,"dual gap")
        print(f"(n,d)=({n},{m}) LP={2*n} primal=dual")
    # Two LP-feasible histograms differing by z³(1-z)⁴/16.
    A = {0:1,3:Q(1,16),5:Q(6,16),7:Q(1,16)}
    B = {0:1,4:Q(4,16),6:Q(4,16)}
    for seq in (A,B):
        feasible(8,2,seq)
    def projection(seq):
        return [sum(v*w**j for w,v in seq.items()) for j in range(4)]+[
            sum(v*w for w,v in seq.items() if w<=2)]
    need(projection(A)==projection(B),"projected moments")
    # Squared ripple at x=1/3, theta=pi/2, evaluated in Q(i).
    def square(seq):
        z = [Q(0),Q(0)]
        for w,v in seq.items():
            if w:
                z[w%2] += Q(2**8,1)*v*Q(1,3)**w*Q(2,3)**(8-w)*(-1)**(w//2)/sum(seq.values())
        return z[0]**2+z[1]**2
    need(square(A)!=square(B),"ripple collision must be visible")
    print("same moments 0..3 and low, unequal ripple squares",square(A),square(B))


if __name__ == "__main__":
    certify()
    transfer()
    if '--quadrature' in sys.argv:
        quadrature()
    print("PASS curve evaluation, finite LP, projection counterexample")
