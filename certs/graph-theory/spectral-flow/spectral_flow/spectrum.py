"""Conductance witnesses and exact root counts for the random-walk gap.

Polynomials are lists in ascending order. The certificate stores the
unnormalized determinant, including multiplicities. Sturm evaluation uses
only distinct nonzero roots, so a threshold equal to a repeated eigenvalue
can be tested without an infinitesimal perturbation.
"""

from fractions import Fraction as Q
from math import lcm, prod

from .core import require


def cuts(g):
    """Visit every nonempty subset once using Gray order.

    Toggling vertex v adds deg(v)-2*inside(v) crossing edges on insertion,
    or its negative on removal. Complements of half-volume cuts both count.
    """
    neighbors = [sum(1 << v for v in row) for row in g]
    half = sum(map(len, g)) // 2
    mask = vol = boundary = count = ties = 0
    best = best_vol = 0
    best_boundary = 1
    for step in range(1, 1 << len(g)):
        bit = step & -step
        v = bit.bit_length() - 1
        change = -1 if mask & bit else 1
        degree = len(g[v])
        vol += change * degree
        boundary += change * (degree - 2 * (mask & neighbors[v]).bit_count())
        mask ^= bit
        if vol > half:
            continue
        count += 1
        diff = boundary * best_vol - best_boundary * vol
        if diff <= 0:
            ties = 1 if diff < 0 else ties + 1
            if diff < 0 or mask < best:
                best, best_vol, best_boundary = mask, vol, boundary
    require(best_boundary > 0 and best_vol > 0, "expected a connected graph")
    return best, best_vol, best_boundary, count, ties, Q(best_boundary, best_vol)


def characteristic(g):
    """Compute det(xD-D+A) via Newton sums on an integer multiple of L_rw."""
    n = len(g)
    deg = list(map(len, g))
    scale = lcm(*deg)
    power = [[int(i == j) for j in range(n)] for i in range(n)]
    traces = [0]
    coeff = [1]
    for k in range(1, n + 1):
        power = [[scale * power[i][j] - (scale // deg[i]) *
                  sum(power[v][j] for v in row)
                  for j in range(n)] for i, row in enumerate(g)]
        traces.append(sum(power[i][i] for i in range(n)))
        total = sum(traces[k - j] * coeff[j] for j in range(k))
        term, rem = divmod(-total, k)
        require(rem == 0, "nonintegral Newton coefficient")
        coeff.append(term)
    det_d = prod(deg)
    polynomial = []
    for k, c in enumerate(coeff):
        term, rem = divmod(c * det_d, scale ** k)
        require(rem == 0, "nonintegral determinant coefficient")
        polynomial.append(term)
    return polynomial[::-1]


def _det(g, x):
    """Independent fraction-free determinant evaluation with row pivots."""
    n = len(g)
    a = [[(x - 1) * len(row) if i == j else int(j in row)
          for j in range(n)] for i, row in enumerate(g)]
    prev = sign = 1
    for i in range(n - 1):
        if not a[i][i]:
            pivot = next((r for r in range(i + 1, n) if a[r][i]), None)
            if pivot is None:
                return 0
            a[i], a[pivot] = a[pivot], a[i]
            sign = -sign
        for r in range(i + 1, n):
            for c in range(i + 1, n):
                value = a[r][c] * a[i][i] - a[r][i] * a[i][c]
                a[r][c], rem = divmod(value, prev)
                require(rem == 0, "inexact determinant division")
        prev = a[i][i]
    return sign * a[-1][-1]


def _evaluate(p, x):
    value = 0
    for c in reversed(p):
        value = x * value + c
    return value


def _divrem(a, b):
    remainder = a.copy()
    quotient = [Q(0)] * (len(a) - len(b) + 1)
    while len(remainder) >= len(b):
        i = len(remainder) - len(b)
        c = remainder[-1] / b[-1]
        quotient[i] = c
        for j, d in enumerate(b):
            remainder[i + j] -= d * c
        while remainder and not remainder[-1]:
            remainder.pop()
    return quotient, remainder


def _chain(p):
    terms = [p, [i * c for i, c in enumerate(p) if i]]
    while len(terms[-1]) > 1:
        _, rem = _divrem(terms[-2], terms[-1])
        if not rem:
            break
        terms.append([-c for c in rem])
    return terms


def sturm(poly):
    """Remove the simple zero and divide out gcd(p,p') with positive scale."""
    require(poly[0] == 0 and poly[1] != 0, "expected simple zero")
    p = list(map(Q, poly[1:]))
    terms = _chain(p)
    if len(terms[-1]) > 1:
        divisor = terms[-1]
        p, rem = _divrem(p, [v / divisor[-1] for v in divisor])
        require(not rem, "inexact square-free reduction")
        terms = _chain(p)
    require(len(terms[-1]) == 1, "Sturm sequence is not coprime")
    return terms


def _variations(terms, x):
    prior = count = 0
    for poly in terms:
        v = _evaluate(poly, x)
        if v:
            sign = 1 if v > 0 else -1
            count += sign * prior < 0
            prior = sign
    return count


def _isolate(terms):
    lo, hi = Q(0), Q(2)
    v0 = _variations(terms, lo)
    for _ in range(11):
        mid = (lo + hi) / 2
        if _variations(terms, mid) < v0:
            hi = mid
        else:
            lo = mid
    require(_variations(terms, hi) == v0 - 1, "gap needs finer resolution")
    # Prefer exact equality when a small-denominator root lies in (lo, hi].
    candidate = ((lo + hi) / 2).limit_denominator(32)
    if lo < candidate <= hi and _evaluate(terms[0], candidate) == 0:
        return candidate, candidate
    return lo, hi


def _counts(terms, lo, hi, h, kappa):
    require(0 < lo <= hi <= 2 and hi - lo <= Q(1, 1024), "gap bracket")
    require(max(lo.denominator, hi.denominator) <= 1024, "endpoint precision")
    lower, upper, curvature = h * h / 2, 2 * h, max(Q(0), kappa)
    points = (Q(0), lo, hi, lower, upper, curvature)
    v0, vl, vr, va, vb, vk = counts = tuple(_variations(terms, x) for x in points)
    # V(0)-V(t) includes a root exactly at t. Discard it for a strict test.
    def below(x, variation):
        return v0 - variation - int(_evaluate(terms[0], x) == 0)

    require(below(lo, vl) == 0 and v0 - vr == 1, "first positive root")
    require(below(lower, va) == 0 and v0 - vb >= 1, "Cheeger inequalities")
    require(below(curvature, vk) == 0, "curvature gap inequality")
    return counts


def _line(values):
    return " ".join(map(str, values)) + "\n"


def generate(g, kappa):
    witness = cuts(g)
    poly = characteristic(g)
    terms = sturm(poly)
    lo, hi = _isolate(terms)
    counts = _counts(terms, lo, hi, witness[-1], kappa)
    return _line(witness) + _line(poly) + _line((lo, hi)) + _line(counts)


def verify(g, kappa, r):
    witness = tuple(r.integer() for _ in range(5)) + (r.rational(),)
    require(witness == cuts(g), "optimal cut witness")
    poly = [r.integer() for _ in range(len(g) + 1)]
    for x in range(len(g) + 1):
        require(_evaluate(poly, x) == _det(g, x), "characteristic polynomial")
    terms = sturm(poly)
    lo, hi = r.rational(), r.rational()
    expected = _counts(terms, lo, hi, witness[-1], kappa)
    require(tuple(r.integer() for _ in expected) == expected, "Sturm variations")
    return witness[-1], lo, hi
