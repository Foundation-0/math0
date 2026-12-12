"""Cubic descent, height enclosures and index one for three prime conductors."""

from fractions import Fraction
from itertools import combinations, product
from math import gcd, isqrt

from .models import CURVES, invariants, require


# Points, multiples for Nagell–Lutz, and t with smooth norms F(t).
_DATA = {
    "37a1": (((0, 0),), (8,), ()),
    "389a1": (((-1, 1), (0, 0)), (3, 4), (1,)),
    "5077a1": (((1, 0), (2, 0), (0, 2)), (3, 3, 2), (-1, 1, 3, -5, 5, -8, 9, -18, 0)),
}


def _add(a, p, q):
    if p is None or q is None:
        return p or q
    x, y = p
    u, v = q
    if u == x:
        if y + v == -1:
            return None
        m = Fraction(3*x*x + 2*a[1]*x + a[3], 2*y + 1)
    else:
        m = Fraction(y - v, x - u)
    X = m*m - x - u - a[1]
    return X, m*(x - X) - y - 1


def _lutz(a, p, n):
    x, y = p
    require(y*y + y == x**3 + a[1]*x*x + a[3]*x + a[4], "generator")
    q = None
    for _ in range(n):
        q = _add(a, q, p)
    require(q is not None, "torsion multiple")
    u, v = q
    inv = invariants(a)
    X, Y = 36*u + 3*inv.b2, 216*v + 108
    require(Y**2 == X**3 - 27*inv.c4*X - 54*inv.c6, "short equation")
    require(X.denominator > 1, "integral multiple")
    return u.numerator, u.denominator, v.numerator, v.denominator


def _prime(p):
    return p >= 2 and all(p % q for q in range(2, isqrt(p)+1))


def _class_bound(a, shifts):
    """Generate Cl(K)/2 by degree-one primes. Bound it by explicit relations."""
    D = invariants(a).delta
    require(_prime(D) and D % 2 == 1 and a[0] == 0 and a[2] == 1, "prime discriminant")
    A, B, C = 2*a[1], 4*a[3], 8*a[4]+2

    def F(t):
        return ((t + A)*t + B)*t + C

    disc = A*A*B*B - 4*B**3 - 4*A**3*C - 27*C*C + 18*A*B*C
    require(disc == 4*D and C % 4 == 2 and A % 2 == B % 2 == 0, "cubic")
    bound = isqrt(16*D) // 9
    keys, relations = [], []
    for q in range(2, bound+1):
        if not _prime(q):
            continue
        roots = [(q, t) for t in range(q) if F(t) % q == 0]
        keys.extend(roots)
        if q == 2 or len(roots) == 3:
            relations.append(sum(1 << keys.index(key) for key in roots))
    for t in shifts:
        m, mask = abs(F(t)), 0
        require(m > 0, "zero norm")
        for i, (q, root) in enumerate(keys):
            if t % q == root:
                while m % q == 0:
                    m //= q
                    mask ^= 1 << i
        require(m == 1, "norm prime outside generating set")
        relations.append(mask)
    pivots = {}
    for v in relations:
        while v and v.bit_length() in pivots:
            v ^= pivots[v.bit_length()]
        if v:
            pivots[v.bit_length()] = v
    # At the least real root, x-theta/2 is positive. For D=37 the
    # norm-one unit theta-1 has the opposite sign and cuts one dimension.
    signs = int(F(1) == -1 and F(0) > 0)
    upper = 2 - signs + len(keys) - len(pivots)
    return bound, len(keys), len(pivots), signs, upper, *relations


def _dup(z, u, v):
    return (u**4 - z.b4*u*u*v*v - 2*z.b6*u*v**3 - z.b8*v**4,
            v*(4*u**3 + z.b2*u*u*v + 2*z.b4*u*v*v + z.b6*v**3))


def _distortion(z):
    """Bound max(|F|,|G|) on max(|u|,|v|)=1, using a rational mesh."""
    size = max(1 + abs(z.b4) + 2*abs(z.b6) + abs(z.b8),
               4 + abs(z.b2) + 2*abs(z.b4) + abs(z.b6))
    require(size <= 128, "duplication upper bound")
    n = 4096
    for t in range(-n+1, n, 2):
        for u, v in ((t, n), (n, t)):
            F, G = _dup(z, u, v)
            require(max(abs(F), abs(G)) >= n**4//4 + 512*n**3, "duplication lower bound")


def _bits(z, p, steps):
    require(p is not None, "zero point")
    u, v = p[0].numerator, p[0].denominator
    for _ in range(steps):
        u, v = _dup(z, u, v)
        require(gcd(u, v) == 1 and v > 0, "bad duplication")
    return max(abs(u), v).bit_length()


def _heights(a, points):
    """Enclose the canonical pairing in units 1/192, with log base two."""
    z = invariants(a)
    _distortion(z)
    result = []
    margins = []
    weights = (1, 2) if len(points) == 2 else (1,) * len(points)
    trace = 0
    for i, P in enumerate(points):
        b = _bits(z, P, 3)
        lo, hi = 3*b - 5, 3*b + 7
        trace += hi
        margins.append(lo * weights[i])
        result.append((i, i, lo, hi))
    for i, j in combinations(range(len(points)), 2):
        P, Q = points[i], points[j]
        s = _bits(z, _add(a, P, Q), 2)
        t = _bits(z, _add(a, P, (Q[0], -1-Q[1])), 2)
        lo, hi = 3*(s-t) - 12, 3*(s-t) + 12
        for k in (i, j):
            margins[k] -= max(abs(lo), abs(hi)) * weights[i+j-k]
        result.append((i, j, lo, hi))
    require(min(margins) > 0, "height pairing not positive definite")
    require(trace + 512 < 1536, "coset height bound")
    return result


def _small(a, points):
    # Every coset has a representative with x-height < 2 bits.
    # Thus its reduced denominator, a square, is 1.
    found = {}
    bound = 1 << (3 - len(points))
    for coeff in product(range(-bound, bound + 1), repeat=len(points)):
        if not any(coeff):
            continue
        if next(k for k in coeff if k) < 0:
            continue
        q = None
        for k, (x, y) in zip(coeff, points):
            if k:
                for _ in range(abs(k)):
                    q = _add(a, q, (x, y if k > 0 else -1-y))
        require(q is not None, "short relation")
        found[q[0]] = coeff
    for x in range(-3, 4):
        d = 4*(x**3 + a[1]*x*x + a[3]*x + a[4]) + 1
        if d > 0 and isqrt(d)**2 == d:
            require(x in found, "uncovered coset")
            yield x, *found[x]


def rows():
    for name, (points, multiples, shifts) in _DATA.items():
        a = CURVES[name]
        for (x, y), n in zip(points, multiples, strict=True):
            witness = _lutz(a, (x, y), n)
            yield " ".join(map(str, ("lutz", name, x, y, n, *witness)))
        descent = _class_bound(a, shifts)
        require(descent[4] == len(points), "rank gap")
        yield " ".join(map(str, ("class", name, *descent)))
        for i, j, lo, hi in _heights(a, points):
            yield f"height {name} {i} {j} {lo} {hi} 192"
        for member in _small(a, points):
            yield " ".join(map(str, ("small", name, *member)))
        yield f"basis {name} {len(points)} 1"
