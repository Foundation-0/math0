"""Audit one-prime replacements on the product of two smaller tori."""

from collections import defaultdict
from itertools import product
from math import gcd

LEFT, RIGHT = 144, 35


def _shift(p, d, a, b, m):
    # Lift 1 through the given linear form and check the resulting generator.
    if d <= 0 or (LEFT * RIGHT) % d or gcd(a, b, d) != 1:
        raise AssertionError(f"invalid linear form for {p}")
    h = gcd(a, d)
    v = pow(b, -1, h)
    u = (1 - b * v) // h * pow(a // h, -1, d // h)
    g = pow(2, u, p) * pow(3, v, p) % p
    if pow(g, a, p) != 2 or pow(g, b, p) != 3 or pow(g, d, p) != 1:
        raise AssertionError(f"wrong generator for {p}")
    if any(pow(g, d // q, p) == 1 for q in (2, 3, 5, 7) if d % q == 0):
        raise AssertionError(f"wrong index for {p}")
    for c in range(d):
        if (m * pow(g, c, p) + 1) % p == 0:
            return c
    raise AssertionError(f"no chosen coset for {p}")


def _right_masks(a, b, modulus):
    masks = [0] * modulus
    for k, ell in product(range(RIGHT), repeat=2):
        masks[(a * k + b * ell) % modulus] |= 1 << (k * RIGHT + ell)
    return masks


def check_swaps(pool, m):
    """Count uncovered pairs in each alternative coset and losses on removal."""
    primes = {row[0] for row in pool}
    if not primes or len(primes) != len(pool) or m <= max(primes) or m % 6 not in (1, 5):
        raise AssertionError("invalid pool or multiplier")
    forms = []
    for p, d, a, b in pool:
        c = _shift(p, d, a, b, m)
        forms.append((a, b, gcd(d, LEFT), gcd(d, RIGHT), c))

    # Left points with the same active primes have identical right fibres.
    classes = defaultdict(list)
    for k, ell in product(range(LEFT), repeat=2):
        active = tuple(i for i, (a, b, h, _, c) in enumerate(forms)
                       if (a * k + b * ell - c) % h == 0)
        classes[active].append((k, ell))
    right = [_right_masks(a, b, t) for a, b, _, t, _ in forms]
    chosen = [masks[c % t] for masks, (_, _, _, t, c) in zip(right, forms)]
    exclusive = [0] * len(forms)
    holes = []
    for active, points in classes.items():
        zero = (1 << (RIGHT * RIGHT)) - 1
        one = 0
        for i in active:
            one = (one & ~chosen[i]) | (zero & chosen[i])
            zero &= ~chosen[i]
        for i in active:
            exclusive[i] += len(points) * (one & chosen[i]).bit_count()
        if zero:
            holes.append((points, zero))
    missed = sum(len(points) * zero.bit_count() for points, zero in holes)

    tested = 0
    for i, (a, b, h, t, c) in enumerate(forms):
        # Each pair of residues modulo h and t specifies exactly one shift.
        counts = [[0] * t for _ in range(h)]
        for points, zero in holes:
            weights = [(mask & zero).bit_count() for mask in right[i]]
            for k, ell in points:
                row = counts[(a * k + b * ell) % h]
                for j, weight in enumerate(weights):
                    row[j] += weight
        if sum(map(sum, counts)) != missed or counts[c % h][c % t]:
            raise AssertionError("wrong distribution of uncovered points")
        # A different shift loses all exclusive points and gains only holes.
        if max(map(max, counts)) > exclusive[i]:
            raise AssertionError(f"better shift for {pool[i][0]}")
        tested += h * t
    return (LEFT * RIGHT) ** 2 - missed, tested
