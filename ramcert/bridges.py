"""Exact consequences for networks, a scalar relaxation and regular spectra."""
from fractions import Fraction
from math import isqrt

from .graphs import check_simple
from .incidence import energy
from .lifts import lift
from .spectral import product


def _exact(x):
    if type(x) not in (int, Fraction):
        raise ValueError("expected an integer or Fraction")
    return Fraction(x)


def double_cover_energy(g, x):
    """Dirichlet energy on the bipartite double cover at (x,-x)."""
    check_simple(g)
    values = tuple(map(_exact, x))
    m = sum(row.bit_count() for row in g)//2
    cover = lift(g, (1 << m)-1)
    potential = values + tuple(-v for v in values)
    return energy(cover, potential, unsigned=False)


def relaxed_mode(value, k1, k2):
    """Half the minimum of k1*value*y^2 + 2*k2*(1-y)^2."""
    value, k1, k2 = map(_exact, (value, k1, k2))
    if value < 0 or k1 <= 0 or k2 <= 0:
        raise ValueError("expected a nonnegative mode and positive stiffnesses")
    return value*k1*k2 / (value*k1 + 2*k2)


def srg_polynomial(n, d, adjacent, nonadjacent):
    """Conditional characteristic polynomial of a connected noncomplete SRG.

    Integrality and parameter identities are necessary conditions only.
    """
    if (any(type(v) is not int for v in (n, d, adjacent, nonadjacent))
            or not (0 <= adjacent < d < n-1 and 0 < nonadjacent <= d)
            or d*(d-adjacent-1) != (n-d-1)*nonadjacent):
        raise ValueError("inconsistent common-neighbor parameters")
    a, b = adjacent-nonadjacent, nonadjacent-d
    disc = a*a - 4*b
    root = isqrt(disc)
    p = (1, -d)
    if root*root != disc:
        if n % 2 == 0 or (n-1)*a != -2*d:
            raise ValueError("unequal conjugate multiplicities")
        for _ in range((n-1)//2):
            p = product(p, (1, -a, b))
    else:
        low, high = (a-root)//2, (a+root)//2
        count, rem = divmod(-d - (n-1)*low, high-low)
        if rem or not (0 < count < n-1):
            raise ValueError("invalid spectral multiplicities")
        for i in range(n-1):
            p = product(p, (1, -high if i < count else -low))
    return p
