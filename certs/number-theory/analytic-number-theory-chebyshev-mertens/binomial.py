"""Exact central binomial certificates and the first 32 Ramanujan primes."""

from copy import deepcopy
from hashlib import sha256
from math import comb, isqrt, prod

GRID = 512
PRIME_LIMIT = 2 * GRID
K = 32
FIRST_BLOCK = 12
CUTOFF = 1 << (FIRST_BLOCK + 1)
SAMPLES = (1, 2, 3, 4, 8, 16, 32, 64, 128, 256, 512)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def legendre(n, p):
    """Exponent of the prime p in n! by counting multiples of powers of p."""
    total = 0
    while n:
        n //= p
        total += n
    return total


def digits(n, p):
    total = 0
    while n:
        n, digit = divmod(n, p)
        total += digit
    return total


def carries(n, p):
    total = incoming = 0
    while n:
        n, digit = divmod(n, p)
        incoming = (digit + digit + incoming) // p
        total += incoming
    return total


def sieve(limit):
    flags = bytearray([1]) * (limit + 1)
    flags[0:2] = b'\x00\x00'
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            start = p * p
            flags[start::p] = bytes(1 + (limit - start) // p)
    return [p for p, mark in enumerate(flags) if mark]


def grid_certificate(primes):
    digest = sha256()
    upper = middle = 0
    exceptions = []
    for n in range(GRID + 1):
        for p in primes:
            v = legendre(n, p)
            e = legendre(2 * n, p) - 2 * v
            digest.update(f'{v},{e}\n'.encode('ascii'))
            if n < p <= 2 * n and e == 1:
                upper += 1
            if 2 * n < 3 * p <= 3 * n:
                if e:
                    exceptions.append([n, p, e])
                else:
                    middle += 1
    return {
        'max_n': GRID, 'max_prime_argument': PRIME_LIMIT,
        'pairs': (GRID + 1) * len(primes), 'valuations_sha256': digest.hexdigest(),
        'upper_ones': upper, 'middle_zeros': middle, 'middle_exceptions': exceptions,
    }


def generate():
    primes = sieve(CUTOFF - 1)
    grid = [p for p in primes if p <= PRIME_LIMIT]
    pi = [0] * CUTOFF
    for p in primes:
        pi[p] = 1
    for x in range(1, CUTOFF):
        pi[x] += pi[x - 1]

    # Work backwards. Each new suffix minimum settles another group of ranks.
    thresholds = [0] * K
    minimum = K
    for x in range(CUTOFF - 1, 0, -1):
        count = pi[x] - pi[x // 2]
        if count < minimum:
            thresholds[count:minimum] = [x + 1] * (minimum - count)
            minimum = count

    blocks = []
    for j in (FIRST_BLOCK, FIRST_BLOCK + 1):
        root_bound = 2 ** ((j + 3) // 2)
        blocks.append([j, root_bound, 2 ** (j + 1), 3 * (j + 2) * (root_bound + K)])

    return {
        'grid': grid_certificate(grid),
        'samples': [[n, comb(2 * n, n), comb(2 * n + 1, n), prod(grid[:pi[n]]), pi[n]]
                    for n in SAMPLES],
        'envelope': {'first': 2, 'last_checked': PRIME_LIMIT,
                     'lower': [1, 8], 'upper': [6, 1]},
        'ramanujan': {'primes': thresholds, 'dyadic_bases': blocks, 'tail_from': CUTOFF,
                      'bertrand_intervals': CUTOFF // 2 - 1},
    }


def verify_intervals(record, primes):
    """Scan forwards by changes at p and 2p, retaining each last failure."""
    bases = []
    for j in (FIRST_BLOCK, FIRST_BLOCK + 1):
        root = isqrt((1 << (j + 2)) - 1) + 1
        # Use a power of two so the bound doubles on moving two blocks ahead.
        bound = 1 << (root - 1).bit_length()
        lhs = 2 << j
        rhs = 3 * (j + 2) * (bound + K)
        require(lhs > rhs and 2 * (j + 4) < 4 * (j + 2), 'dyadic induction')
        bases.append([j, bound, lhs, rhs])

    last_failure = [0] * K
    count = 0
    for x in range(1, CUTOFF):
        count += int(x in primes) - int(x % 2 == 0 and x // 2 in primes)
        if x % 2 == 0:
            require(count > 0, 'Bertrand interval')
        for rank in range(count, K):
            last_failure[rank] = x
    thresholds = [x + 1 for x in last_failure]
    require(all(x in primes for x in thresholds), 'threshold primality')
    require(record == {'primes': thresholds, 'dyadic_bases': bases, 'tail_from': CUTOFF,
                       'bertrand_intervals': (CUTOFF - 1) // 2}, 'Ramanujan certificate')


def verify_bounds(samples, envelope, primes):
    require(envelope == {'first': 2, 'last_checked': PRIME_LIMIT,
                         'lower': [1, 8], 'upper': [6, 1]}, 'Chebyshev constants')
    central = primorial = 1
    count = 0
    rows = []
    for n in range(1, PRIME_LIMIT + 1):
        if n in primes:
            count += 1
            primorial *= n
        central, rem = divmod(central * (4 * n - 2), n)
        require(rem == 0, 'central recurrence')
        odd, rem = divmod(central * (2 * n + 1), n + 1)
        power = 1 << (2 * n)
        require(central < power <= (2 * n + 1) * central, 'central bounds')
        require(rem == 0 and odd < power and primorial < power, 'primorial induction')
        if n >= 2:
            t = n ** count
            require(t ** 4 > 1 << n and t < 1 << (6 * n), 'Chebyshev powers')
        if n in SAMPLES:
            rows.append([n, central, odd, primorial, count])
    require(rows == samples, 'binomial sample')
    require(2 ** (3 * 5 - 4) > 6 ** 4 and 7 ** 4 < 8 * 6 ** 4, 'lower induction')


def verify_grid(record, primes):
    digest = sha256()
    factorial = 1
    upper = middle = 0
    for n in range(GRID + 1):
        if n:
            factorial *= n
        factorial_product = central_product = 1
        for p in primes:
            v, rem = divmod(n - digits(n, p), p - 1)
            require(rem == 0 and v == legendre(n, p), 'Legendre identity')
            e = carries(n, p)
            require(e == legendre(2 * n, p) - 2 * v, 'Kummer identity')
            digest.update(f'{v},{e}\n'.encode('ascii'))
            factorial_product *= p ** v
            central_product *= p ** e
            if n < p <= 2 * n:
                require(e == 1, 'upper exponent')
                upper += 1
            if 2 * n < 3 * p <= 3 * n:
                if (n, p) == (2, 2):
                    require(e == 1, 'exception at 2')
                else:
                    require(e == 0, 'middle exponent')
                    middle += 1
        require(factorial_product == factorial, 'factorial reconstruction')
        require(central_product == comb(2 * n, n), 'central reconstruction')
    require(record == {
        'max_n': GRID, 'max_prime_argument': PRIME_LIMIT,
        'pairs': len(primes) * (GRID + 1), 'valuations_sha256': digest.hexdigest(),
        'upper_ones': upper, 'middle_zeros': middle, 'middle_exceptions': [[2, 2, 1]],
    }, 'valuation grid')


def verify(data):
    require(set(data) == {'grid', 'samples', 'envelope', 'ramanujan'}, 'binomial sections')
    primes = {x for x in range(2, CUTOFF) if all(x % d for d in range(2, isqrt(x) + 1))}
    verify_intervals(data['ramanujan'], primes)
    verify_bounds(data['samples'], data['envelope'], primes)
    verify_grid(data['grid'], sorted(p for p in primes if p <= PRIME_LIMIT))


def mutations(data):
    for name, path, value in (
        ('valuation digest', ('grid', 'valuations_sha256'), '0' * 64),
        ('middle exception omitted', ('grid', 'middle_exceptions'), []),
        ('upper exponent count', ('grid', 'upper_ones'), 0),
        ('central coefficient', ('samples', -1, 1), 1),
        ('odd coefficient', ('samples', 2, 2), 0),
        ('primorial', ('samples', 4, 3), 1),
        ('Chebyshev constant', ('envelope', 'lower'), [1, 1]),
        ('Bertrand initial interval', ('ramanujan', 'primes', 0), 3),
        ('Ramanujan threshold', ('ramanujan', 'primes', -1), 2),
        ('Ramanujan tail bound', ('ramanujan', 'dyadic_bases', 1, 3), 0),
    ):
        bad = deepcopy(data)
        field = bad
        for key in path[:-1]:
            field = field[key]
        field[path[-1]] = value
        yield name, bad
