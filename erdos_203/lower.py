"""An explicit partial cover and a search over one prime at a time."""

from math import gcd, isqrt

M = 442309846495132437086437459092361272713231375021608599717068653579
D = 5040
FULL = (1 << D) - 1


def rows(p, m):
    """Bit k of row ell records p dividing m * 2^k * 3^ell + 1."""
    columns = {}
    x = m % p
    for k in range(D):
        columns[x] = columns.get(x, 0) | (1 << k)
        x = x * 2 % p
    inverse = pow(3, -1, p)
    y = p - 1
    for _ in range(D):
        yield columns.get(y, 0)
        y = y * inverse % p


def gains(p, free):
    """Group points missed by all other primes by their value of 2^k 3^ell."""
    powers = {1: 0}
    x = 2
    while x != 1:
        powers[x] = len(powers)
        x = x * 2 % p
    a = len(powers)
    b = 1
    y = 3
    while y not in powers:
        b += 1
        y = y * 3 % p
    # 3^b = 2^s, so a shift of s columns aligns rows b apart.
    s = powers[y]
    if D % a or D % b:
        raise AssertionError("wrong period")
    ruler = FULL // ((1 << a) - 1)
    for r in range(b):
        planes = []
        for j, row in enumerate(free[r::b]):
            t = s * j % a
            carry = ((row << t) & FULL) | (row >> (D - t))
            # Add independently in each column, one binary digit at a time.
            for bit, plane in enumerate(planes):
                if not carry:
                    break
                planes[bit] ^= carry
                carry &= plane
            if carry:
                planes.append(carry)
        for x, k in powers.items():
            # The shifted ruler selects every column congruent to k modulo a.
            count = sum(((ruler << k) & plane).bit_count() << j
                        for j, plane in enumerate(planes))
            yield x * pow(3, r, p) % p, count


def _sweep(primes, m, improve):
    """The prefix uses the new choices, the suffix the old ones."""
    if not primes or len(set(primes)) != len(primes):
        raise AssertionError("expected a nonempty list of distinct primes")
    suffix = [[0] * D]
    for p in reversed(primes):
        if p < 5 or any(p % j == 0 for j in range(2, isqrt(p) + 1)):
            raise AssertionError(f"invalid prime {p}")
        if pow(2, D, p) != 1 or pow(3, D, p) != 1:
            raise AssertionError(f"wrong period for {p}")
        suffix.append([x | y for x, y in zip(suffix[-1], rows(p, m))])
    covered = sum(v.bit_count() for v in suffix.pop())
    prefix = [0] * D
    lift, period = 1, 6
    changed = False
    tested = 0
    for p in primes:
        free = [FULL ^ (x | y) for x, y in zip(prefix, suffix.pop())]
        scores = dict(gains(p, free))
        tested += len(scores)
        size = sum(x.bit_count() for x in free)
        current = -pow(m, -1, p) % p if m % p else None
        base = D * D - size
        if sum(scores.values()) != size or base + scores.get(current, 0) != covered:
            raise AssertionError(f"incorrect coset counts for {p}")
        best = max(scores, key=scores.get)
        residue = m % p
        if base + scores[best] > covered:
            if not improve:
                raise AssertionError(f"changing the shift at {p} improves the cover")
            residue = -pow(best, -1, p) % p
            changed = True
            covered = base + scores[best]
        lift += period * ((residue - lift) * pow(period, -1, p) % p)
        period *= p
        prefix = [x | y for x, y in zip(prefix, rows(p, residue))]
    if sum(x.bit_count() for x in prefix) != covered:
        raise AssertionError("incorrect union size")
    if lift <= max(primes):
        lift += period
    return lift, covered, tested, changed


def optimise(primes, m):
    """Start at any integer m. Every change increases the union by at least one."""
    while True:
        m, _, _, changed = _sweep(primes, m, True)
        if not changed:
            return m


def verify(primes, m=M):
    """Return the union size and number of shifts tested at a local maximum."""
    if not primes or m <= max(primes) or gcd(m, 6) != 1:
        raise AssertionError("invalid multiplier")
    _, covered, tested, _ = _sweep(primes, m, False)
    return covered, tested
