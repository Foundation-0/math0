"""A Poisson majorant under the cubic change of measure."""
from fractions import Fraction as F
from math import factorial


def factor(rows):
    scale = 10**32
    odds = bad = 0
    none = scale
    for p, (a, b) in rows.items():
        if p <= 1000:
            continue
        # Divide the three masses by the cubic moment of D.
        # Numerators use the common denominator (b-a)*p^2*(p-1)^3.
        z = p*(p-1)**3*(p*(b-a)-b)
        o = 8*b*(p-1)**4
        t = p*p*((b-a)*(p-1)**3 + b*(7*p*p-2*p+1))
        if not 0 < z < z+o < t:
            raise ValueError("invalid tilted distribution")
        odds -= (-scale*o)//z
        bad -= (-scale*(t-z-o))//t
        none = -(-none*z//t)
    i = odds//scale
    mode = F(none, scale)*F(odds, scale)**i/factorial(i)
    return F(49,27)*mode+F(bad, scale)
