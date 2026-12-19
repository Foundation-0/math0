"""Condition on a core of primes and charge each further coset on the fibres it meets."""

from fractions import Fraction
from functools import cache
from itertools import product
from math import gcd, lcm, prod


def _restrict(basis, row):
    """Intersect <(u,0),(v,w)> with one kernel and count inequivalent shifts."""
    u, v, w = basis
    _, d, a, b = row
    x, y = a * u, a * v + b * w
    g = gcd(x, d)
    shifts = gcd(g, y)
    step = g // shifts
    offset = -(y // shifts) * pow(x // g, -1, d // g)
    width = u * (d // g)
    return (width, (v * step + u * offset) % width, w * step), shifts


@cache
def _masks(u, w, a, b, h):
    """Each bit identifies a representative in the HNF rectangle."""
    parts = [bytearray((u * w + 7) // 8) for _ in range(h)]
    for y in range(w):
        for x in range(u):
            i = y * u + x
            parts[(a * x + b * y) % h][i // 8] |= 1 << (i % 8)
    return tuple(int.from_bytes(z, "little") for z in parts)


def _peak(region, parts):
    return max((region & block).bit_count() for block in parts)


def _refine(region, terms, parent, budget):
    """Stop when even the parent's remaining maxima cannot improve the gap."""
    if budget <= 0:
        return None
    values = []
    for (weight, parts), old in zip(terms, parent, strict=True):
        value = weight * _peak(region, parts)
        budget -= old - value
        if budget <= 0:
            return None
        values.append(value)
    return values


def _condition(pool, primes):
    core, tail = [], []
    for row in sorted(pool):
        p, d, a, b = row
        if d < 1 or gcd(a, b, d) != 1:
            raise ValueError("invalid character")
        (core if p in primes else tail).append(row)
    if [row[0] for row in core] != primes:
        raise ValueError("incomplete core")

    basis = (1, 0, 1)
    counts = []
    for row in core:
        basis, count = _restrict(basis, row)
        counts.append(count)
    u, v, w = basis
    size = u * w
    blocks = [_masks(u, w, a, b, d) for _, d, a, b in core]
    regions = []
    for shifts in product(*(range(count) for count in counts)):
        region = (1 << size) - 1
        for masks, t in zip(blocks, shifts, strict=True):
            region &= ~masks[t]
        regions.append(region)
    projections = []
    for _, d, a, b in tail:
        h = gcd(d, u * a, v * a + w * b)
        projections.append((d, h, _masks(u, w, a % h, b % h, h)))
    return basis, counts, regions, projections


def _gap(region, scale, projections):
    charge = sum((scale // d) * h * _peak(region, parts)
                 for d, h, parts in projections)
    return scale * region.bit_count() - charge


def base_bound(pool):
    """Upper bound on the union for the initial 3-smooth moduli."""
    (u, _, w), _, regions, projections = _condition(pool, [5, 7, 13, 17, 19])
    scale = lcm(*(d for d, _, _ in projections))
    missing = min(_gap(region, scale, projections) for region in regions)
    return 1 - Fraction(missing, scale * u * w)


def project(pool, period):
    """Return upper bounds for ordinary and power-augmented coverage."""
    if period not in (5040, 720720, 1441440):
        raise ValueError("outside the certified periods")
    basis, counts, regions, projections = _condition(pool, [5, 7, 11, 13, 17, 19])
    u, v, w = basis
    size = u * w
    if basis != (360, 228, 24):
        raise ValueError("unexpected core lattice")

    # K vanishes modulo 3 and 4. Modulo 5 it spans the kernel of x + 3y.
    cubes = _masks(u, w, 1, 0, 3)
    fourths = _masks(u, w, 1, 0, 4)
    squares3 = [x & y for x in cubes for y in _masks(u, w, 0, 1, 3)]
    squares4 = [x & y for x in fourths for y in _masks(u, w, 0, 1, 4)]
    large = (7, 11, 13)
    scale = period * prod(q * q - 1 for q in large)
    terms = [(scale // 5, _masks(u, w, 1, 3, 5))]
    for d, h, parts in projections:
        if period % d:
            raise ValueError("wrong period")
        weight = (scale // d) * h
        for q in large:
            if d % q == 0:
                weight = (weight // (q * q - 1)) * q * q
        terms.append((weight, parts))
    terms.sort(key=lambda term: len(term[1]))

    plain = min(_gap(region, scale, projections) for region in regions)
    gap = scale * size
    for base in regions:
        initial = [s * _peak(base, blocks) for s, blocks in terms]
        for c in squares3:
            middle = base & ~c
            # Remove the most favourable fourth-power class before pruning.
            least = middle.bit_count() - _peak(middle, squares4)
            budget = gap + sum(initial) - scale * least
            partial = _refine(middle, terms, initial, budget)
            if partial is None:
                continue
            for f in squares4:
                rest = middle & ~f
                mass = scale * rest.bit_count()
                values = _refine(rest, terms, partial, gap + sum(partial) - mass)
                if values is not None:
                    gap = mass - sum(values)

    if gap <= 0:
        raise AssertionError("positive conditional gap required")
    zeta_upper = sum(Fraction(1, j * j) for j in range(1, 33)) + Fraction(1, 32)
    retention = Fraction(949, 1000)
    if retention * Fraction(16, 25) * zeta_upper > 1:
        raise AssertionError("insufficient product estimate")
    delta = Fraction(gap, scale * size)
    return {
        "quotient_size": size,
        "shift_counts": counts,
        "core_configurations": prod(counts),
        "power_configurations": prod(counts) * len(squares3) * len(squares4),
        "cover_bound": str(1 - Fraction(plain, scale * size)),
        "conditional_gap": str(delta),
        "power_bound": str(1 - retention * delta),
    }
