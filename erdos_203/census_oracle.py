"""Reconstruct the prime and index pairs independently, using only integers."""

from math import gcd, isqrt


def _small_primes():
    """Sundaram's sieve. Index i represents the odd number 2i+1."""
    limit = 500_000
    marked = bytearray(limit)
    for i in range(1, 501):
        # (2i+1)(2j+1) has index i + (2i+1)j. Start with j=i.
        for index in range(2 * i * (i + 1), limit, 2 * i + 1):
            marked[index] = 1
    return [2] + [2 * i + 1 for i in range(1, limit) if not marked[i]]


def _index(p):
    """Try the divisors of p-1 in increasing order."""
    n = p - 1
    large = []
    for d in range(1, isqrt(n) + 1):
        if n % d == 0:
            if pow(2, d, p) == pow(3, d, p) == 1:
                return d
            large.append(n // d)
    for d in reversed(large):
        if pow(2, d, p) == pow(3, d, p) == 1:
            return d
    raise AssertionError(("missing order", p))


def _indices(primes):
    """Enumerate increasing prime factorizations, pruning whole branches."""
    def visit(d, start, factors, weight):
        yield d, factors
        for i in range(start, len(primes)):
            q = primes[i]
            fresh = not factors or factors[-1] != q
            w = weight + int(fresh and q >= 5)
            n = d * q
            if n > 20_000 and n * 3**w >= 14_000 * 5**w:
                # The next prime may increase the weight even if q didn't.
                if n * 3**(weight + 1) >= 14_000 * 5**(weight + 1):
                    break
                continue
            yield from visit(n, i, factors + (q,) if fresh else factors, w)

    # Both tests are closed under taking divisors. Each eligible prime is
    # at most 23,333, since introducing q>=5 scales the weighted index by 3q/5.
    return sorted(visit(1, 0, (), 0))


def _common(d):
    # Fold once modulo 2^d-1 since 3^d < 2^(2d).
    mask = (1 << d) - 1
    t = 3**d - 1
    return gcd(mask, (t & mask) + (t >> d))


def _new_primes(n, step):
    """All prime divisors of n are 1 modulo step. The first divisor is prime."""
    candidate = 1 + step
    while candidate * candidate <= n:
        if n % candidate == 0:
            yield candidate
            while n % candidate == 0:
                n //= candidate
        candidate += step
    if n > 1:
        yield n


def census():
    primes = _small_primes()
    found = {p: _index(p) for p in primes if p >= 5}
    common = {}
    for d, factors in _indices(primes):
        common[d] = n = _common(d)
        # A proper divisor of d divides d/q for some prime q dividing d.
        for q in factors:
            while (part := gcd(n, common[d // q])) > 1:
                n //= part
        for p in _new_primes(n, d):
            if p <= 1_000_000:
                if found.get(p) != d:
                    raise AssertionError(("inconsistent order", p, d))
            else:
                found[p] = d

    period = 1_441_440
    n = _common(period)
    for p, d in found.items():
        if period % d == 0:
            while n % p == 0:
                n //= p
    for p in _new_primes(n, 1):
        found[p] = _index(p)
    return sorted(found.items())
