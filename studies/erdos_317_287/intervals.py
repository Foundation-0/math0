"""Check entire intervals of constant least common multiple for problem 317."""

from itertools import compress, islice
from math import isqrt


def prime_range(lo, hi):
    """Segmented odd sieve, inclusive endpoints."""
    if lo <= 2 <= hi:
        yield 2
    base = list(prime_range(3, isqrt(hi))) if hi >= 9 else []
    left = max(lo, 3) | 1
    while left <= hi:
        count = min(1 << 21, (hi - left) // 2 + 1)
        flags = bytearray(b'\x01') * count
        for p in base:
            if p * p >= left + 2 * count:
                break
            start = max(p, -(-left // p)) | 1
            j = (start * p - left) // 2
            if j < count:
                flags[j::p] = bytes((count - 1 - j) // p + 1)
        yield from compress(range(left, left + 2 * count, 2), flags)
        left += 2 * count


def changes(hi):
    """Yield (prime power, base prime) in increasing order, exponent >= 1."""
    higher = []
    for p in prime_range(2, isqrt(hi)):
        power = p * p
        while power <= hi:
            higher.append((power, p))
            power *= p
    higher.sort(reverse=True)
    next_power = higher.pop() if higher else (hi + 1, 0)
    for p in prime_range(2, hi):
        while next_power[0] < p:
            yield next_power
            next_power = higher.pop() if higher else (hi + 1, 0)
        yield p, p
    if next_power[0] <= hi:
        yield next_power
    yield from reversed(higher)


def band(hi):
    """Three primes above hi/2 suffice if one distance exceeds sqrt(hi)."""
    p, q, r = islice(prime_range(hi // 2 + 1, hi), 3)
    threshold = isqrt(hi)
    a = b = c = 1
    count = 0
    for event, f in changes(hi):
        if event < p:
            a = a * f % p
            b = b * f % q
            c = c * f % r
            continue
        if event != p:
            a = a * f % p
        if event != q:
            b = b * f % q
        if event != r:
            c = c * f % r
        if event < r:
            continue
        count += 1
        if threshold < a < p - threshold:
            continue
        if threshold < b < q - threshold:
            continue
        if threshold < c < r - threshold:
            continue
        raise AssertionError((event, hi, p, q, r, a, b, c))
    return [r, hi, p, q, count]


def bands(upper=2_000_000_000):
    rows = []
    while upper > 2000:
        row = band(upper)
        rows.append(row)
        upper = row[0] - 1
    return rows


if __name__ == "__main__":
    import json
    print(json.dumps(bands()))
