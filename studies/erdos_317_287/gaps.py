"""Project a partially specified unit fraction sum onto one prime at a time."""

from fractions import Fraction
from math import gcd, isqrt, lcm


def layer(a, b, p, forced=(), omitted=()):
    """Exact feasibility for one prime. Either endpoint may be omitted.

    Assume p prime, 2 <= a <= b and all constraints inside the interval.
    """
    yes, no = set(forced), set(omitted)
    cap = 1
    while cap * p <= b - a:
        cap *= p
    step = cap * p
    no.update(range(-(-a // step) * step, b + 1, step))
    for m in no:
        if m > a:
            yes.add(m - 1)
        if m < b:
            yes.add(m + 1)
    if yes & no:
        return False

    # Discard an initial sequence of digits with enough free terms to lift.
    low = 1
    while low < cap:
        step = low * p
        free = 0
        for m in range(-(-a // step) * step, b + 1, step):
            if m % (step * p) and m not in yes and m not in no:
                free += 1
                if free >= p - 1:
                    break
        if free < p - 1:
            break
        low = step
    if low == cap:
        return True

    modulus = cap // low
    residues = {0}
    step = low * p
    for m in range(-(-a // step) * step, b + 1, step):
        if m in no:
            continue
        power = gcd(cap, m)
        term = cap // power * pow(m // power, -1, modulus)
        shifted = {(v + term) % modulus for v in residues}
        residues = shifted if m in yes else residues | shifted
    return 0 in residues


def propagate(a, b):
    """Return None on contradiction, otherwise the forced and omitted sets."""
    inside = set(range(a, b + 1))
    yes, no = {a, b}, set()
    primes = [p for p in range(2, b + 1)
              if all(p % j for j in range(2, isqrt(p) + 1))]
    while True:
        before = len(yes) + len(no)
        yes.update(m + h for m in no for h in (-1, 1) if m + h in inside)
        if yes & no:
            return None
        minimum = sum((Fraction(1, m) for m in yes), Fraction())
        maximum = sum((Fraction(1, m) for m in inside - no), Fraction())
        if minimum > 1 or maximum < 1:
            return None
        for m in sorted(inside - yes - no):
            if minimum + Fraction(1, m) > 1:
                no.add(m)
            if maximum - Fraction(1, m) < 1:
                yes.add(m)
        for p in primes:
            if not layer(a, b, p, yes, no):
                return None
            for m in sorted(inside - yes - no):
                if not layer(a, b, p, yes | {m}, no):
                    no.add(m)
                elif not layer(a, b, p, yes, no | {m}):
                    yes.add(m)
        if len(yes) + len(no) == before:
            return yes, no


def exceptions(k, *, reduced):
    """Prime factors of nonzero subset sums with or without cancellation."""
    common = lcm(*range(1, k + 1))
    sums = {0}
    for j in range(1, k + 1):
        sums |= {v + common // j for v in sums}
    result = set()
    for v in sums - {0}:
        if reduced:
            v //= gcd(v, common)
        d = 2
        while d * d <= v:
            if v % d == 0:
                result.add(d)
                while v % d == 0:
                    v //= d
            d += 1
        if v > 1:
            result.add(v)
    return sorted(result)


def small_sieve(limit=20000):
    """Compare consecutive omissions at depths one and two in the same core."""
    # Starting a > floor((b+1)/2) gives mass < 1, so this suffix suffices.
    powers = {}
    for p in range(2, limit + 1):
        if all(p % j for j in range(2, isqrt(p) + 1)):
            q = p
            while q <= limit:
                powers[q] = p
                q *= p
    # The last b for which a position is ruled out. At depth two use the
    # conservative exception set {2,3} even when the cleared test loses a row.
    results = []
    for depth in (1, 2):
        expiry = [0] * (limit + 1)
        for q, p in powers.items():
            expiry[q] = max(expiry[q], 2 * q - 1)
            if depth == 2 and p > 3:
                expiry[q] = max(expiry[q], 3 * q - 1)
                if 2 * q <= limit:
                    expiry[2 * q] = max(expiry[2 * q], 3 * q - 1)
        end = 0
        survivors = []
        for b in range(2, limit + 1):
            # m=b-1 enters. It remains in the suffix through 2m.
            end = max(end, min(expiry[b - 1], expiry[b], 2 * (b - 1)))
            if b >= 6 and b > end:
                survivors.append(b)
        results.append(survivors)
    return results
