"""Count intersections of two old conditions before exposing the next prime power."""

from collections import defaultdict
from fractions import Fraction
from math import gcd, lcm


SCALE = 10**16


def prices(q, size):
    """Sharp ordered-pair costs with up to size rows and a loss threshold of 2/5."""
    if 5 * size <= 2 * q:
        return Fraction(), Fraction()
    counts = range(2, min(q, size) + 1)
    a = max(Fraction(5*q*i - 2*q*q, 3*i*(i-1)) for i in counts)
    b = max(Fraction(5*(q*i-i+1) - 2*q*q, 3*i*(i-1)) for i in counts)
    return a, max(b, Fraction(q, q+1) if size > q else Fraction())


def layers(pool, factors):
    base = []
    groups = defaultdict(list)
    for row in pool:
        p, d, a, b = row
        powers = factors(d)
        q, s = powers[-1]
        if q <= 3:
            base.append(row)
            continue
        k = d // s
        support = sum(1 << t for t, _ in powers[:-1] if t > 3)
        joint = 4*k // gcd(4, k, a+b)  # intersect with the kernel at 5
        groups[q].append((k, d, a, b, support, joint))
    return base, groups


def charge(q, group):
    """Round the combined contribution of the two orders of each pair upwards."""
    size = len(group)
    high, low = prices(q, size)
    if not high:
        return None
    if q > 500:
        raise AssertionError("missing slope for an active layer")
    count = transverse = forced = total = 0
    for i, (k, d, a, b, mask, x) in enumerate(group):
        for n, e, c, f, support, y in group[:i]:
            count += 1
            det = a*f - b*c
            g = gcd(k, n, det)
            index = k*n // g
            different = d == k*q and e == n*q and det % q != 0
            transverse += different
            price = low if different else high
            r = (mask | support).bit_count()
            top = SCALE * 2 * g * price.numerator * 5**r
            bottom = d * e * price.denominator * 3**r
            if lcm(index, x, y) == 4 * index:
                forced += 1
                top *= 3
                bottom *= 4
            total += (top + bottom - 1) // bottom
    return [q, size, str(high), str(low), count, transverse, forced, total]
