"""Compute the omitted sum over smooth n with exact common denominators."""

import hashlib
import json
import sys
from bisect import bisect_right
from fractions import Fraction
from math import isqrt, lcm, prod
from pathlib import Path

PIN = "5d5b71771a6b115f152cc7798a1fefd3faf9951d9c733213e4e5c11049bfe707"
LOW = 10**10
HIGH = 10**13


def require(condition, message):
    if not condition:
        raise ValueError(message)


def prime_power(p, bound):
    x = p
    while x * p <= bound:
        x *= p
    return x


def shearer(primes, cutoff):
    """Use a denominator for each support that multiplies over disjoint unions."""
    count = 1 << len(primes)
    denominators = [1]
    weights = [0]
    for p in primes:
        power = prime_power(p, cutoff - 1)
        denominators += [x * power * (p - 1) for x in denominators]
        weights += [power] + [x * power for x in weights[1:]]
    for d in range(2, cutoff):
        remainder, mask = d, 0
        for i, p in enumerate(primes):
            if remainder % p == 0:
                mask += 1 << i
                while remainder % p == 0:
                    remainder //= p
        if remainder == 1:
            weights[mask] -= denominators[mask] // d
    require(min(weights) >= 0, "negative support weight")

    numerators = [1]
    for mask in range(1, count):
        lead = 1 << (mask.bit_length() - 1)
        value = denominators[lead] * numerators[mask ^ lead]
        part = mask
        while part >= lead:
            value -= weights[part] * numerators[mask ^ part]
            part = (part - 1) & mask
        numerators.append(value)
    require(min(numerators) > 0, "Shearer positivity failed")
    q = [Fraction(a, b) for a, b in zip(numerators, denominators, strict=True)]

    weighted = []
    base = prod(Fraction(p - 1, p) for p in primes)
    for support in range(count):
        absent = count - 1 - support
        value = q[absent]
        prefix = Fraction(1)
        for i, p in enumerate(primes):
            if support & (1 << i):
                break
            prefix *= Fraction(p, p - 1)
            value -= prefix * (q[absent ^ (1 << i)] - q[absent]) / p
        weighted.append(value * base)
    require(min(weighted) > 0, "nonpositive effective weight")
    total = sum(
        weighted[s] / prod(p - 1 for i, p in enumerate(primes) if s >> i & 1)
        for s in range(count)
    )
    require(total == q[-1], "normalization")
    return weighted, q[-1]


def census(primes, weighted, thresholds, dmax):
    """Tabulate divisibility masses, indexed by the last threshold met."""
    denom = lcm(*(w.denominator for w in weighted))
    scale = prod(prime_power(p, HIGH) for p in primes)
    factors = [int(w * denom) for w in weighted]
    rows = [[0] * (dmax + 1) for _ in range(len(thresholds) + 1)]
    bins = [bisect_right(thresholds, t) for t in range(thresholds[-1] + 1)]
    seen = 0

    def visit(depth, n, mask, tau, divisors):
        nonlocal seen
        if depth == 0:
            if n > LOW:
                seen += 1
                row = rows[bins[min(tau, len(bins) - 1)]]
                mass = factors[mask] * (scale // n)
                for d in divisors:
                    row[d] += mass
            return
        depth -= 1
        p = primes[depth]
        visit(depth, n, mask, tau, divisors)
        if n * p > HIGH:
            return
        mask |= 1 << depth
        multiplier, power = 1, 1
        new = divisors
        while n * p <= HIGH:
            multiplier += 1
            power *= p
            n *= p
            if power <= dmax:
                new = new + [d * power for d in divisors if d * power <= dmax]
            visit(depth, n, mask, tau * multiplier, new)

    visit(len(primes), 1, 0, 1, [1])
    for i in range(len(thresholds) - 1, -1, -1):
        rows[i] = [a + b for a, b in zip(rows[i], rows[i + 1], strict=True)]
    return seen, rows, scale * denom


def evaluate(path, cutoff):
    source = Path(path).read_bytes()
    require(hashlib.sha256(source).hexdigest() == PIN, "certificate hash")
    data = json.loads(source)
    require(13090 <= cutoff <= 13100, "unsupported K")
    primes = [x for x in range(2, cutoff) if all(x % y for y in range(2, isqrt(x) + 1))]
    initial = primes[:11]
    require(initial == data["P0"] and data["N_lim"] == LOW, "bad partition")
    weighted, q = shearer(initial, cutoff)
    scale = data["delta_scale"]
    deltas = dict(zip(primes[11:], data["deltas_num"]))
    targets = [p for p in deltas if 16 * p <= cutoff]
    thresholds = {p: -(-2 * (p - 1) * deltas[p] // scale) for p in targets}
    levels = sorted(set(thresholds.values()))
    dmax = (cutoff - 1) // targets[0]
    require(dmax * dmax < LOW, "divisor pairing failed")
    count, census_rows, denom = census(initial, weighted, levels, dmax)
    gain = Fraction(0)
    for p in targets:
        row = census_rows[levels.index(thresholds[p]) + 1]
        first = sum(row[1 : 1 + (cutoff - 1) // p])
        second = sum(row[1 : 1 + (cutoff - 1) // (p * p)])
        gain += Fraction(
            (p * first + second) * scale, (scale - deltas[p]) * p * p * denom
        )
    require(count == 3745563 and len(targets) == 130, "enumeration")
    require(gain > Fraction("0.000088465440"), "insufficient gain")
    print("K", cutoff, "smooth integers", count, "stages", len(targets))
    print("floor(gain * 10^30)", gain * 10**30 // 1)
    return gain, q


if __name__ == "__main__":
    evaluate(sys.argv[1], int(sys.argv[2]))
