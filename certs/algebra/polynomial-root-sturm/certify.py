"""Produce rational root, bisection and multiplicity certificates."""

from fractions import Fraction as Q

from exact import (bounds, changes, evaluate, homogeneous, infinities, poly,
                   primitive, rational, require, sign, signed_remainders,
                   square_free_part, sturm, variation)
from families import linear_product


def _bisect(rows, radius, bits, cuts=None):
    """Split in dyadic halves. Carve out a neighborhood of any midpoint root."""
    require(type(bits) is int and bits >= 0, "invalid width")
    limit = Q(1, 1 << bits)
    brackets = []

    # For a rational root encountered exactly, join the two adjacent leaves.
    before, after = {}, {}
    vl, vr = infinities(rows)
    stack = [(-Q(radius), Q(radius), vl, vr, False, False)]
    while stack:
        a, b, va, vb, root_a, root_b = stack.pop()
        count = va - vb
        if not count and not root_a:
            continue
        if b - a <= limit / 2:
            if not count:
                after[a] = b
                continue
            if count == 1 and not root_a:
                if root_b:
                    before[b] = a
                else:
                    brackets.append((a, b))
                continue
        mid = (a + b) / 2
        vm = variation(rows, mid)
        require(va >= vm >= vb, "nonmonotone Sturm variations")
        hit = homogeneous(rows[0], mid.numerator, mid.denominator) == 0
        if cuts is not None:
            cuts.append([str(mid), vm])
        stack.append((mid, b, vm, vb, hit, root_b))
        stack.append((a, mid, va, vm, root_a, hit))
    require(before.keys() == after.keys(), "unpaired dyadic endpoint")
    brackets.extend((before[x], after[x]) for x in before)
    return sorted(brackets)


def isolate(p, bits=16):
    """Return disjoint open brackets of width <= 2**(-bits), square-free p."""
    p = poly(p)
    rows = tuple(map(primitive, sturm(p)))
    radius = 1 << int(min(bounds(p))).bit_length()
    return _bisect(rows, radius, bits)


def _descartes(p, counts):
    return [[changes(c * s**i for i, c in enumerate(p)), count]
            for s, count in zip((1, -1), counts)]


def _encode(chain):
    return [list(map(str, row)) for row in chain]


def certificate(name, p, bits):
    p = poly(p)
    chain = sturm(p)
    z = tuple(map(primitive, chain))
    c, f = bounds(p)
    radius = 1 << int(min(c, f)).bit_length()
    cuts = []
    brackets = _bisect(z, radius, bits, cuts)
    left, right = infinities(z)
    v0 = variation(z, 0)
    counts = [v0 - right, left - v0 - int(p[0] == 0)]
    return dict(name=name, bits=bits, chain=_encode(chain), gcd=["1"],
                cauchy=str(c), fujiwara=str(f), radius=radius, cuts=cuts,
                infinity=[left, right], descartes=_descartes(p, counts),
                brackets=[[str(a), str(b)] for a, b in brackets])


def repeated(name, roots):
    p = linear_product(roots)
    raw = signed_remainders(p)
    part, g = square_free_part(p)
    reduced = sturm(part)
    points = sorted(set(map(rational, roots)))
    points = sorted(points + [points[0]-1, points[-1]+1] +
                    [(x+y)/2 for x, y in zip(points, points[1:])])

    def table(rows):
        return [[sign(evaluate(f, x)) for f in rows] for x in points]

    counts = [sum(r > 0 for r in roots), sum(r < 0 for r in roots)]
    return dict(name=name, raw=_encode(raw), gcd=list(map(str, g)),
                reduced=_encode(reduced), points=list(map(str, points)),
                raw_signs=table(raw), reduced_signs=table(reduced),
                descartes=_descartes(p, counts))
