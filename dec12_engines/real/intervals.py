"""Closed rational intervals and a preconditioned interval Newton step."""

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from math import ceil, floor

from algebra import dot, rref, unit


@dataclass(frozen=True)
class I:
    lo: Q
    hi: Q

    def __post_init__(self):
        if self.lo > self.hi:
            raise ValueError("inverted interval")

    @property
    def mid(self):
        return (self.lo + self.hi) * Q(1, 2)

    @property
    def width(self):
        return self.hi - self.lo

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __add__(self, b):
        if isinstance(b, I):
            return I(self.lo + b.lo, self.hi + b.hi)
        return I(self.lo + b, self.hi + b)

    __radd__ = __add__

    def __mul__(self, b):
        if isinstance(b, I):
            p = (self.lo * b.lo, self.lo * b.hi, self.hi * b.lo, self.hi * b.hi)
            return I(min(p), max(p))
        a, c = self.lo * b, self.hi * b
        return I(min(a, c), max(a, c))

    __rmul__ = __mul__

    def __pow__(self, n):
        a, b = self.lo ** n, self.hi ** n
        if n and n % 2 == 0 and self.lo <= 0 <= self.hi:
            return I(Q(0), max(a, b))
        return I(min(a, b), max(a, b))

    def outside(self):
        return self.hi < 0 or self.lo > 0

    def rounded(self, bits):
        scale = 1 << bits
        return I(Q(floor(self.lo * scale), scale), Q(ceil(self.hi * scale), scale))


def point(x):
    return I(x, x)


@lru_cache(maxsize=2048)
def exp_bounds(x, bits=96):
    """Positive Taylor sum, geometric tail, directed dyadic rounding."""
    if x < 0:
        b = exp_bounds(-x, bits)
        return I(1 / b.hi, 1 / b.lo).rounded(bits)
    shifts = max(0, x.numerator.bit_length() - x.denominator.bit_length() + 2)
    y = Q(x, 1 << shifts)  # 0 <= y <= 1/2
    term = total = Q(1)
    j = 0
    while True:
        j += 1
        term *= y / j
        if term * (1 << (bits + shifts + 2)) <= 1:
            break
        total += term
    out = I(total, total + 2 * term).rounded(bits + shifts)
    for _ in range(shifts):
        out = (out ** 2).rounded(bits + shifts)
    return out.rounded(bits)


def evaluate(poly, box):
    # Group equal exponential arguments first. This also recognizes exact
    # zeros at rational points without any transcendental comparisons.
    groups = {}
    for (powers, k), c in poly.items():
        term = point(c)
        for x, p in zip(box, powers, strict=True):
            if p:
                term *= x ** p
        arg = dot(k, box) if box else point(Q(0))
        key = (arg, None if arg.width == 0 else k)
        groups[key] = groups.get(key, point(Q(0))) + term
    result = point(Q(0))
    for (arg, _), term in groups.items():
        if term.lo or term.hi:
            result += term * I(exp_bounds(arg.lo).lo, exp_bounds(arg.hi).hi)
    return result


def krawczyk(box, equations, jacobian):
    """Return (enclosure, contraction bound, inclusion), or None if singular."""
    n = len(box)
    c = tuple(point(x.mid) for x in box)
    rows = [tuple(evaluate(p, c).mid for p in row) + unit(n, i)
            for i, row in enumerate(jacobian)]
    pivots = rref(rows)
    if set(pivots) != set(range(n)):
        return None
    jcols = list(zip(*[[evaluate(p, box) for p in row] for row in jacobian]))
    residual = [evaluate(p, c) for p in equations]
    delta = [x + (-y.mid) for x, y in zip(box, c)]
    image = []
    rho = Q(0)
    for i in range(n):
        inv = pivots[i][n:]
        defect = [int(i == j) + (-dot(inv, col)) for j, col in enumerate(jcols)]
        rho = max(rho, sum(max(abs(x.lo), abs(x.hi)) for x in defect))
        image.append((c[i] + (-dot(inv, residual)) + dot(defect, delta)).rounded(72))
    inside = all(x.lo <= y.lo <= y.hi <= x.hi for x, y in zip(box, image))
    return tuple(image), rho, inside and rho < 1
