"""Right-cut moments and the identical-particle forward crossing projection."""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations

from .algebra import determinant, dot, ldl, minors, natural, rational


def hankel(sequence, shift=0):
    """Largest complete square Hankel section at the requested shift."""
    s = tuple(map(rational, sequence))
    n = (len(s) + 1 - natural(shift)) // 2
    if n < 1:
        raise ValueError("not enough moments")
    return tuple(tuple(s[i+j+shift] for j in range(n)) for i in range(n))


def stieltjes(sequence):
    """Necessary truncated Stieltjes conditions. Check *all* available minors."""
    s = tuple(map(rational, sequence))
    if len(s) < 2:
        raise ValueError("need at least two moments")
    for shift in (0, 1):
        h = hankel(s, shift)
        if not ldl(h).psd or any(d < 0 for _, _, d in minors(h)):
            return False
    return True


def _product(p, q):
    out = [Q(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i+j] += a * b
    return tuple(out)


def facets(grid, projected=False):
    """Generate supporting polynomials by the adjacent-pair form of Gale evenness."""
    natural(grid, 4)
    nodes = [Q(j, grid) ** (2 if projected else 1) for j in range(grid + 1)]
    adjacent = [_product((-u, 1), (-v, 1)) for u, v in zip(nodes, nodes[1:])]
    ends = (0, 1, -1)  # t(1-t)
    if projected:
        yield from adjacent
        yield ends
    else:
        for i, j in combinations(range(grid), 2):
            if i + 1 < j:
                yield _product(adjacent[i], adjacent[j])
        for pair in adjacent[1:-1]:
            yield _product(ends, pair)


_ZERO = (Q(0),) * 5


@dataclass(frozen=True)
class Witness:
    """A linear inequality u.h + v.a >= 0, oriented to give a negative value."""

    test: str
    right: tuple
    crossed: tuple
    value: Q

    def evaluate(self, h, a):
        return dot(self.right, map(rational, h)) + dot(self.crossed, map(rational, a))


@dataclass(frozen=True)
class Report:
    moments: tuple
    crossed: tuple
    violations: tuple
    determinants: tuple
    facet_count: int

    @property
    def ok(self):
        return not self.violations


def check_moments(h, a, grid=0):
    """Test degree four on [0,1] and optionally on the specified finite grid."""
    h, a = tuple(map(rational, h)), tuple(map(rational, a))
    if len(h) != 5 or len(a) != 5:
        raise ValueError("supply five right and five crossed coefficients")
    if 0 < natural(grid) < 4 or grid > 16:
        raise ValueError("grid must be zero or 4 through 16")
    failed = []

    def check(label, u, v=_ZERO):
        u, v = tuple(map(rational, u)), tuple(map(rational, v))
        value = dot(u, h) + dot(v, a)
        if value < 0:
            failed.append(Witness(label, u, v, value))

    for i in range(5):
        e = tuple(int(j == i) for j in range(5))
        c = 1 + (-1)**i
        sign = 1 if a[i] < c * h[i] else -1
        check(f"crossing-{i+2}", [-sign * c * t for t in e], [sign * t for t in e])

    check("leading", (1, 0, 0, 0, 0))
    check("slope", (0, 1, 0, 0, 0))
    check("gap", (1, -1, 0, 0, 0))
    check("third-difference", (0, 0, 1, -1, 0))
    check("fourth-difference", (0, 0, 0, 1, -1))

    base, shift = hankel(h), hankel(h, 1)
    local = hankel([h[i] - h[i+1] for i in range(1, 4)])
    sections = (("hankel", base, (1,)), ("shift", shift, (0, 1)),
                ("localizer", local, (0, 1, -1)))
    for label, section, factor in sections:
        result = ldl(section)
        if not result.psd:
            q = result.negative
            weights = _product(factor, _product(q, q))
            check(label, weights + (0,) * (5 - len(weights)))
    # For degree four the two compact-interval PSD conditions imply all minors.
    # Keep a separate evaluation, so a disagreement breaks verification.
    total = stieltjes(h)
    if not total and not failed:
        raise ArithmeticError("minor and compact moment tests disagree")
    count = 0
    if grid:
        for f in facets(grid, True):
            check("crossed-facet", _ZERO, (f[0], 0, f[1], 0, f[2]))
            count += 1
        for f in facets(grid):
            check("facet", f)
            count += 1
    determinants = (h[0]*h[2] - h[1]**2, determinant(base),
                    determinant(shift), determinant(local))
    return Report(h, a, tuple(failed), determinants, count)


def wilson(gap, right, crossed, grid=0):
    """Unscaled coefficients of orders 2..6. gap is the squared mass threshold."""
    gap = rational(gap)
    if gap <= 0:
        raise ValueError("mass gap must be positive")

    def scale(coefficients):
        return tuple(rational(x) * gap**i for i, x in enumerate(coefficients))

    return check_moments(scale(right), scale(crossed), grid)
