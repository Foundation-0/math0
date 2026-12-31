"""Oracle B. Quadratic algebra, power halving, and scalar divisibility."""
from fractions import Fraction as F
from math import gcd, isqrt


def integer(v):
    if v.denominator != 1:
        raise ValueError(("unexpected denominator", v))
    return v.numerator


def product(x, y, disc):
    return x[0]*y[0]+disc*x[1]*y[1], x[0]*y[1]+x[1]*y[0]


def root_power(trace, disc, k):
    # Formal r^2=disc. When disc=0 retain r as a dual number, not a field.
    if k == 0:
        return F(1), F(0)
    half = root_power(trace, disc, k >> 1)
    z = product(half, half, disc)
    if k & 1:
        z = product(z, (F(trace, 2), F(1, 2)), disc)
    return z


def smith_by_halves(m, sign, n, disc):
    r, odd = divmod(n, 2)
    if odd and sign == -1:
        return 2 if (m & 1 and n % 3 == 0) else 1
    x, y = root_power(m, disc, r)
    if odd:
        return abs(integer(x+(m+2)*y))
    if sign == -1 and r & 1:
        return abs(integer(2*x))
    return gcd(2, m)*abs(integer(2*y))


def evaluate(m, e, n):
    delta = m**2-4*e
    real, radical = root_power(m, delta, n)
    if real**2-delta*radical**2 != e**n:
        raise ValueError("unit norm")
    norm = integer((real-1)**2 - delta*radical**2)
    g = smith_by_halves(m, e, n, delta)
    if not g:
        if (real, radical) != (1, 0):
            raise ValueError("spurious rank zero")
        h = 0
    else:
        h = integer(F(abs(norm), g))
        if h % g:
            raise ValueError("chain")
    r = 31**2 + 23*31*m + e*23**2
    t = 3*(31*m+23*e)+4*31
    miss = gcd(r, t**n-1)
    if miss != gcd(r, integer(real-1 + (2*t-m)*radical)):
        raise ValueError("evaluation")
    if miss % gcd(r, g) or gcd(r, h) % miss:
        raise ValueError("interlacing")
    return (integer(2*real), integer(radical*2), norm, g, h, miss,
            gcd(32, g)*gcd(32, h), gcd(32, miss))


def geometry():
    # Search a full disk containing a known test vector in each congruence
    # lattice. No eigenvector iteration or torus enumeration.
    minima = {}
    for size in (5, 229, 1145):
        minima[size] = min(x*x+y*y for x in range(-32, 33)
                           for y in range(-isqrt(1025-x*x), isqrt(1025-x*x)+1)
                           if (x or y) and (23*x+31*y) % size == 0)
        s = minima[size]
        if not 5*(s-1)**2 < 4*size**2 <= 5*s*s:
            raise ValueError("barrier")
    for k in range(1, 457):
        d = (5 if k % 4 == 0 else 1)*(229 if k % 114 == 0 else 1)
        print("G", k, d, minima.get(d, 0))


def cyclic():
    # Trace of the two-state no-neighbour automaton obeys the Lucas recurrence.
    # Even lengths identify the two alternating phases with zero.
    prev, now = 2, 1
    for length in range(1, 17):
        if length % 2:
            print("W", length, now, 0, 0)
        else:
            print("W", length, now-2, 3, length//2)
        prev, now = now, prev+now


def return_ages():
    for trace in range(1, 13):
        for den in range(2, 33):
            s, t = 0, 1
            age = 1
            while (s-1) % den or t % den:
                s, t = t % den, (s+trace*t) % den
                age += 1
                if age > den**2:
                    raise ValueError("return exceeds state space")
            print("A", trace, den, age)


if __name__ == "__main__":
    for trace in range(-12, 13):
        for sign in (-1, 1):
            for index in range(1, 61):
                print("M", trace, sign, index, *evaluate(trace, sign, index))
    geometry()
    cyclic()
    return_ages()
