"""Recompute the projection bounds by orbit enumeration on the 720-torus."""

from array import array
from fractions import Fraction
from functools import cache
from itertools import product
from math import gcd, isqrt, lcm, prod


_PRIMES = (5, 7, 11, 13, 17, 19)


def _encode(signature):
    value = 0
    for p, z in zip(_PRIMES, signature, strict=True):
        value = p * value + z
    return value


@cache
def _orbits():
    # Use actual multiplicative residues, independent of the input characters.
    words = {}
    kernel = []
    for x in range(720):
        signature = tuple(pow(2, x, p) for p in _PRIMES)
        for y in range(720):
            words.setdefault(signature, (x, y))
            if all(z == 1 for z in signature):
                kernel.append((x, y))
            signature = tuple(3 * z % p for z, p in zip(signature, _PRIMES))
    if any((x % 12 or y % 12) for x, y in kernel):
        raise AssertionError("power classes vary inside a fibre")

    alphabets = [sorted(set(col)) for col in zip(*words)]
    widths = [len({s[:i] for s in words}) for i in range(7)]
    steps = [len(col) * widths[j] // widths[j + 1]
             for j, col in enumerate(alphabets)]

    # Each address records the orbit number and the translation modulo 12.
    table = array("i", [-1]) * prod(_PRIMES)
    representatives = []
    for target in product(*alphabets):
        if table[_encode(target)] >= 0:
            continue
        number = len(representatives)
        representatives.append(target)
        for sig, (x, y) in words.items():
            address = 0
            for p, a, b in zip(_PRIMES, target, sig):
                address = address * p + (a * b) % p
            table[address] = 144 * number + 12 * (y % 12) + x % 12
    if len(representatives) != prod(steps) or -1 in (
        table[_encode(t)] for t in product(*alphabets)
    ):
        raise AssertionError("incomplete translation orbits")

    # A simultaneous dilation by a unit preserves each projected partition.
    # Keep the least translation orbit, then the least mod-12 offset under
    # its stabiliser. Each offset encodes one mod-3 and one mod-4 choice.
    units = [i for i in range(720) if gcd(i, 720) == 1]
    bare, extended = [], []
    for j, c in enumerate(representatives):
        stabiliser = set()
        for t in units:
            key = _encode(pow(z, t, p) for z, p in zip(c, _PRIMES))
            orbit, r = divmod(table[key], 144)
            if orbit < j:
                break
            if orbit == j:
                stabiliser.add((t % 12, r % 12, r // 12))
        else:
            indices = [i for i, s in enumerate(words)
                       if all(z != a for z, a in zip(s, c))]
            bare.append(sum(1 << i for i in indices))
            for r in range(144):
                b, a = divmod(r, 12)
                if any(12 * ((t * b - y) % 12) + (t * a - x) % 12 < r
                       for t, x, y in stabiliser):
                    continue
                extended.append((len(bare) - 1, a, b))
    points = tuple(words.values())
    deletions = []
    for a, b in product(range(12), repeat=2):
        deletions.append(sum(1 << i for i, (x, y) in enumerate(points)
                             if any((x - a) % n == (y - b) % n == 0 for n in (3, 4))))
    regions = bare + [bare[i] & ~deletions[12 * x + y] for i, x, y in extended]
    return points, kernel, steps, len(representatives), len(bare), regions


@cache
def _column(d, a, b):
    """Maximum overlap in every orbit, aggregated over equal projected cosets."""
    points, kernel, _, _, _, regions = _orbits()
    if d == 0:
        # Directly collapse the 25 possible offsets of the fifth powers.
        def label(x, y):
            return min(((x + i) % 5, (y + j) % 5) for i, j in kernel)
    else:
        modulus = gcd(d, 720)
        subgroup = {(a * i + b * j) % modulus for i, j in kernel}
        lookup = [min((v + z) % modulus for z in subgroup) for v in range(modulus)]

        def label(x, y):
            return lookup[(a * x + b * y) % modulus]

    masks = {}
    for bit, point in enumerate(points):
        key = label(*point)
        masks[key] = masks.get(key, 0) | (1 << bit)
    values = tuple(max((r & m).bit_count() for m in masks.values()) for r in regions)
    return len(masks), values


def recheck(pool, period):
    """Use a direct dot product on the surviving translation and dilation orbits."""
    points, _, steps, total, split, regions = _orbits()
    primes = [q for q in range(7, 1001)
              if all(q % j for j in range(2, isqrt(q) + 1))]
    # The product over all integers greater than 1000 telescopes.
    floor = Fraction(949, 1000)
    if Fraction(1000, 1001) * prod(Fraction(p*p-1, p*p) for p in primes) < floor:
        raise AssertionError("product estimate failed")
    if sorted(p for p, *_ in pool if p in _PRIMES) != list(_PRIMES):
        raise ValueError("core mismatch")
    cols = []
    for p, d, a, b in pool:
        if period % d or gcd(a, b, d) > 1:
            raise ValueError("invalid row")
        if p in _PRIMES:
            if any(((a*x + b*y) % d == 0) != (pow(2, x, p) * pow(3, y, p) % p == 1)
                   for x, y in points):
                raise ValueError("wrong core character")
            continue
        n = gcd(720, d)
        length, vector = _column(n, a % n, b % n)
        ordinary = Fraction(length, d)
        conditional = ordinary * prod(Fraction(q*q, q*q-1) for q in primes if d % q == 0)
        cols.append((ordinary, conditional, vector))
    fifths, vec = _column(0, 0, 0)
    cols.append((Fraction(), Fraction(fifths, 25), vec))

    def minimum(start, end, which):
        unit = lcm(*(row[which].denominator for row in cols))
        weights = [int(row[which] * unit) for row in cols]
        sums = [unit * region.bit_count() for region in regions[start:end]]
        for factor, (_, _, values) in zip(weights, cols):
            sums = [x - factor * y for x, y in zip(sums, values[start:end], strict=True)]
        return Fraction(min(sums), unit * len(points))

    missed = minimum(0, split, 0)
    gap = minimum(split, len(regions), 1)
    return {
        "quotient_size": len(points),
        "shift_counts": steps,
        "core_configurations": total,
        "power_configurations": 144 * total,
        "cover_bound": str(1 - missed),
        "conditional_gap": str(gap),
        "power_bound": str(1 - floor * gap),
    }


def recheck_base(pool):
    """Count on the whole 144-square, using multiplicative shifts in the core."""
    core = [5, 7, 13, 17, 19]
    if sorted(p for p, *_ in pool if p in core) != core:
        raise ValueError("incomplete core")
    points = list(product(range(144), repeat=2))
    stable = points
    shifts = []
    for p in core:
        def residue(x, y):
            return pow(2, x, p) * pow(3, y, p) % p

        subgroup = {residue(*point) for point in stable}
        stable = [point for point in stable if residue(*point) == 1]
        fibres = {}
        for i, point in enumerate(points):
            z = residue(*point)
            fibres[z] = fibres.get(z, 0) | (1 << i)
        shifts.append([bits for z, bits in fibres.items()
                       if z == min(z * t % p for t in subgroup)])

    # Given a residue pair mod 144, a primitive d-character takes each
    # admissible value with conditional probability gcd(144,d) / d.
    charges = []
    for p, d, a, b in pool:
        if p in core:
            continue
        h = gcd(144, d)
        cells = [0] * h
        for i, (x, y) in enumerate(points):
            cells[(a*x + b*y) % h] |= 1 << i
        charges.append((Fraction(h, d), cells))
    minimum = len(points)
    for chosen in product(*shifts):
        free = (1 << len(points)) - 1
        for forbidden in chosen:
            free ^= free & forbidden
        loss = sum(factor * max((cell & free).bit_count() for cell in cells)
                   for factor, cells in charges)
        minimum = min(minimum, free.bit_count() - loss)
    return 1 - Fraction(minimum, len(points))
