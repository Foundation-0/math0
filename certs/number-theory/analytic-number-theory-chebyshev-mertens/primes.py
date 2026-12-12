"""Integer Mangoldt factors, rational prime sums, gaps and the race modulo four."""

from bisect import bisect_right
from copy import deepcopy
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from math import gcd, isqrt

INVERSION_LIMIT = 8192
SUM_LIMIT = 4096
RACE_LIMIT = 1_000_000
DIVISOR_SAMPLES = (1, 2, 4, 6, 8, 12, 27, 30, 81, 210, 625, 2310, 8192)
SUM_SAMPLES = (1, 2, 3, 7, 10, 100, 1000, SUM_LIMIT)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def inversion_rows(primes):
    """Sieve prime powers, then send the factors to all their multiples."""
    size = INVERSION_LIMIT + 1
    mu = [1] * size
    factors = [1] * size
    products = [1] * size
    top = [1] * size
    bottom = [1] * size
    for p in primes:
        if p >= size:
            break
        for n in range(p, size, p):
            mu[n] = -mu[n]
        for n in range(p * p, size, p * p):
            mu[n] = 0
        power = p
        while power < size:
            factors[power] = p
            for n in range(power, size, power):
                products[n] *= p
            power *= p
    for d in range(1, size):
        if mu[d]:
            dest = top if mu[d] == 1 else bottom
            for n in range(d, size, d):
                dest[n] *= n // d
    for n in range(1, size):
        yield [n, mu[n], factors[n], products[n], top[n], bottom[n]]


def divisor_rows(least):
    """Reconstruct mu by divisor sums and identify prime powers by division."""
    mu = [0, 1]
    weights = [1] * (INVERSION_LIMIT + 1)
    for n in range(1, INVERSION_LIMIT + 1):
        if n > 1:
            rest = n
            while rest % least[n] == 0:
                rest //= least[n]
            if rest == 1:
                weights[n] = least[n]
        divisors = []
        for d in range(1, isqrt(n) + 1):
            q, r = divmod(n, d)
            if r == 0:
                divisors.append(d)
                if q != d:
                    divisors.append(q)
        if n > 1:
            mu.append(-sum(mu[d] for d in divisors if d < n))
        product = top = bottom = 1
        for d in divisors:
            if d != 1:
                product *= weights[d]
            if mu[d] == 1:
                top *= n // d
            if mu[d] == -1:
                bottom *= n // d
        yield [n, mu[n], weights[n], product, top, bottom]


def inversion_certificate(rows):
    digest = sha256()
    samples = []
    powers = 0
    for row in rows:
        n, mu, factor, product, top, bottom = row
        require(mu in (-1, 0, 1), 'Möbius value')
        require(product == n and top == factor * bottom, 'Mangoldt inversion')
        powers += factor > 1
        digest.update((' '.join(map(str, row)) + '\n').encode('ascii'))
        if n in DIVISOR_SAMPLES:
            samples.append(row)
    return {'limit': INVERSION_LIMIT, 'prime_powers': powers,
            'samples': samples, 'sha256': digest.hexdigest()}


def pair(q):
    return [q.numerator, q.denominator]


def sum_rows(prime_set):
    harmonic = prime_sum = Fraction(0)
    euler = Fraction(1)
    for n in range(1, SUM_LIMIT + 1):
        harmonic += Fraction(1, n)
        if n in prime_set:
            prime_sum += Fraction(1, n)
            euler *= Fraction(n, n - 1)
        if n in SUM_SAMPLES:
            yield [n, pair(prime_sum), pair(harmonic), pair(euler)]


def rational(a, b):
    divisor = gcd(a, b)
    return [a // divisor, b // divisor]


def check_sums(least):
    # Use a common denominator lcm(1,...,n) and an unreduced Euler product.
    h = s = 0
    den = top = bottom = 1
    samples = []
    for n in range(1, SUM_LIMIT + 1):
        scale = n // gcd(n, den)
        den *= scale
        h = h * scale + den // n
        s *= scale
        if least[n] == n:
            s += den // n
            top *= n
            bottom *= n - 1
        if n == 1:
            require(top * den == bottom * h, 'Euler equality at one')
        else:
            require(top * den > bottom * h, 'strict Euler comparison')
        if n == 7:
            initial = (top, bottom, s, den)
        if n in SUM_SAMPLES:
            samples.append([n, rational(s, den), rational(h, den), rational(top, bottom)])
    a, b, c, d = initial
    require(h * b > 2 * a * den, 'harmonic obstruction')
    require(2 * (s * d - c * den) > den * d, 'reciprocal prime tail')
    return samples


def race(primes):
    gaps, changes, leads = [], [], []
    record = one = three = side = start = 0
    previous = 2
    for p in primes[1:]:
        if p - previous > record:
            record = p - previous
            gaps.append([previous, p, record])
        previous = p
        if p % 4 == 1:
            one += 1
        else:
            three += 1
        if one > three and not start:
            start = p
        if one <= three and start:
            leads.append([start, p])
            start = 0
        if one != three:
            new = 1 if one > three else -1
            if side and side != new:
                changes.append([p, one, three])
            side = new
    if start:
        leads.append([start, RACE_LIMIT + 1])
    return {'limit': RACE_LIMIT, 'counts': [one, three], 'strict_changes': changes,
            'one_ahead': leads, 'gap_records': gaps}


def check_race(primes):
    ones = [p for p in primes if p % 4 == 1]
    threes = [p for p in primes if p % 4 == 3]
    gaps, changes, leads = [], [], []
    last = 0
    for i in range(1, len(primes)):
        a, b = primes[i - 1], primes[i]
        if not gaps or b - a > gaps[-1][2]:
            gaps.append([a, b, b - a])
        u, v = bisect_right(ones, b), bisect_right(threes, b)
        if (u - v) * last < 0:
            changes.append([b, u, v])
        if u != v:
            last = u - v
        if u > v:
            end = primes[i + 1] if i + 1 < len(primes) else RACE_LIMIT + 1
            if leads and leads[-1][1] == b:
                leads[-1][1] = end
            else:
                leads.append([b, end])
    require(changes[0] == [26861, 1473, 1472], 'first reversal')
    return {'limit': RACE_LIMIT, 'counts': [len(ones), len(threes)],
            'strict_changes': changes, 'one_ahead': leads, 'gap_records': gaps}


def generate():
    flags = bytearray([1]) * (RACE_LIMIT + 1)
    for p in range(2, isqrt(RACE_LIMIT) + 1):
        if flags[p]:
            flags[p * p::p] = bytes(1 + (RACE_LIMIT - p * p) // p)
    primes = [p for p in range(2, RACE_LIMIT + 1) if flags[p]]
    return {'inversion': inversion_certificate(inversion_rows(primes)),
            'sums': list(sum_rows(set(primes))), 'race': race(primes)}


@lru_cache(maxsize=1)
def reference():
    """Build independent values once. Only the mutation tests reuse them."""
    least = [0] * (RACE_LIMIT + 1)
    primes = []
    for n in range(2, RACE_LIMIT + 1):
        if not least[n]:
            least[n] = n
            primes.append(n)
        for p in primes:
            if p > least[n] or n * p > RACE_LIMIT:
                break
            least[n * p] = p
    return {'inversion': inversion_certificate(divisor_rows(least)),
            'sums': check_sums(least), 'race': check_race(primes)}


def verify(data):
    expected = reference()
    require(set(data) == set(expected), 'prime sections')
    for field, value in expected.items():
        require(data[field] == value, field + ' certificate')


def mutations(data):
    for name, path in (
        ('Möbius sign', ('inversion', 'samples', 1, 1)),
        ('prime power weight', ('inversion', 'samples', 2, 2)),
        ('divisor product', ('inversion', 'samples', -1, 3)),
        ('inverse denominator', ('inversion', 'samples', -2, 5)),
        ('prime sum numerator', ('sums', -1, 1, 0)),
        ('harmonic denominator', ('sums', -1, 2, 1)),
        ('Euler product', ('sums', 3, 3, 0)),
        ('race final total', ('race', 'counts', 0)),
        ('race first reversal', ('race', 'strict_changes', 0, 0)),
        ('race interval end', ('race', 'one_ahead', 0, 1)),
        ('record gap width', ('race', 'gap_records', -1, 2)),
    ):
        bad = deepcopy(data)
        parent = bad
        for key in path[:-1]:
            parent = parent[key]
        parent[path[-1]] += 1
        yield name, bad
