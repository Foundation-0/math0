"""Integer replays for the binomial minima, consecutive differences and sieve."""

from fractions import Fraction
from itertools import product
from math import isqrt, prod


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n) + 1))


def allowed(k, p):
    """Return the period and good digits as a Cartesian product in base p."""
    q, residues = 1, [0]
    while q <= k:
        residues = [r + q * digit for digit in range(k // q % p, p)
                    for r in residues]
        q *= p
    return q, residues


def minimum(k):
    """Apply the sparsest local conditions first and stream the surviving classes."""
    conditions = []
    for p in range(2, k + 1):
        if prime(p):
            q, residues = allowed(k, p)
            conditions.append((Fraction(len(residues), q), q, residues))
    period, wheel, rest = 1, [0], []
    for _, q, residues in sorted(conditions):
        if len(wheel) * len(residues) > 2048:
            rest.append((q, set(residues)))
            continue
        inverse = pow(period, -1, q)
        wheel = [x + period * ((r - x) * inverse % q)
                 for x in wheel for r in residues]
        period *= q
    wheel.sort()
    offset = 0
    while True:
        for r in wheel:
            n = offset + r
            if n > k + 1 and all(n % q in good for q, good in rest):
                return n
        offset += period


def jump(k, x, y):
    m = k + 2 + int(prime(k + 2))
    difference = y - x
    value = prod(difference - r for r in range(k + 2 - m, m - k))
    quotient, remainder = divmod(value, m)
    if remainder:
        raise ValueError("consecutive difference fails the divisor test")
    return [m, difference, quotient]


def saving():
    """Floor each lower summand at scale 10^9, before summing."""
    scale = 10**9
    total = 0
    for j in range(1, 129):
        z = Fraction(1, 4 * j + 1)
        lower = Fraction(1, j) - 4 * (z + z**3 / 3 + z**5 / (5 * (1 - z**2)))
        total += (scale * lower) // 1
    if 3 * total <= scale:
        raise ValueError("insufficient lower bound on the integral")
    return [128, total, scale]


def sieve_row(k, d):
    """Evaluate the minorant on the whole Boolean cube after clearing denominators."""
    local = []
    for p in range(isqrt(2*k) + 1, k + 1):
        if prime(p):
            a, r = divmod(k, p)
            if 2 * r < p:
                local.append((r * p + a * (p - r), p**2))
            else:
                local.append((a, p))
    period = prod(q for _, q in local)
    good = prod(q - b for b, q in local)
    moment = cumulative = boundary = 0
    for bits in product((0, 1), repeat=len(local)):
        coefficient = [1] + [0] * d
        multiplicity = 1
        for bit, (b, q) in zip(bits, local):
            multiplicity *= b if bit else q - b
            for j in range(d, 0, -1):
                coefficient[j] = ((q - b) * coefficient[j]
                                  + (b - q * bit) * coefficient[j - 1])
            coefficient[0] *= q - b
        count = sum(bits)
        value = (1 - count) * sum(coefficient)**2
        if value > int(count == 0) * period**2:
            raise ValueError("pointwise minorant failed")
        moment += multiplicity * value
        if count <= d:
            cumulative += multiplicity
        if count == d + 1:
            boundary += multiplicity * sum((q - b) * (period // q)
                                           for bit, (b, q) in zip(bits, local) if bit)
    if moment != good * (period * cumulative - boundary):
        raise ValueError("boundary shell identity failed")
    mean = Fraction(moment, period**3)
    return [k, d, len(local), mean.numerator, mean.denominator]


def build():
    minima = [minimum(k) for k in range(1, 65)]
    jumps = [jump(k, x, y) for k, (x, y) in enumerate(zip(minima, minima[1:]), 1)]
    return dict(minima=minima, jumps=jumps, saving=saving(),
                sieves=[sieve_row(k, d) for k in (19, 31, 43) for d in range(4)])


def verify(data):
    """Reject type changes too, including booleans in place of integers."""
    if (type(data) is not dict or any(type(key) is not str for key in data)
            or any(type(row) is not list for row in data.values())):
        raise ValueError("malformed carry result")
    for key, row in data.items():
        rows = [row] if key in ("minima", "saving") else row
        if any(type(r) is not list or any(type(x) is not int for x in r) for r in rows):
            raise ValueError("expected integral entries")
    if data != build():
        raise ValueError("carry result differs from replay")
