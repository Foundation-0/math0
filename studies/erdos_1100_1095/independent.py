"""Second checks from integer products, binomial coefficients and distributions."""

from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial, gcd, isqrt, prod


def require(test, message):
    if not test:
        raise ValueError(message)


def primes_through(k):
    remaining = set(range(2, k + 1))
    while remaining:
        p = min(remaining)
        yield p
        remaining.difference_update(range(p, k + 1, p))


def minimum(k, end):
    # Build a short period by literal repetition and intersection. Read
    # divisibility from binomial coefficients on a complete shifted period.
    period, offsets, rest = 1, [0], []
    for p in primes_through(k):
        q = p
        while q <= k:
            q *= p
        ok = bytes(comb(k + (v - k) % q, k) % p != 0 for v in range(q))
        if period > end or len(offsets) * q > 100000:
            rest.append((q, ok))
            continue
        offsets = [x + t for t in range(0, min(period*q, end + 1), period)
                   for x in offsets if x + t <= end and ok[(x + t) % q]]
        period *= q
    for t in range(0, end + 1, period):
        for x in offsets:
            n = t + x
            if k + 1 < n <= end and all(ok[n % q] for q, ok in rest):
                return n
    raise ValueError("no admissible binomial coefficient in range")


def convolution(probs):
    distribution = [Fraction(1)]
    for u in probs:
        distribution = [a*(1-u) + b*u for a, b in
                        zip(distribution+[0], [0]+distribution)]
    return distribution


def transitions(minima):
    def valuation(z, p):
        e = 0
        while z % p == 0:
            z //= p
            e += 1
        return e

    checks = 0
    for k, x in enumerate(minima, 1):
        for e in (0, 1):
            if x+e <= k+2:
                continue
            term = comb(x+e, k+1)
            v = x+1 if e else x-k
            for p in primes_through(k+1):
                if p == k+1:
                    require((term % p != 0) == ((x+e)//p % p != 0), "new prime")
                else:
                    require(valuation(term, p) == valuation(v, p) - valuation(k+1, p),
                            "step valuation")
                checks += 1
    return checks


def check_carry(c):
    for k, n in enumerate(c["minima"], 1):
        require(gcd(comb(n, k), factorial(k)) == 1, "bad prime factor")
        require(minimum(k, n) == n, "earlier witness")
    for k, (m, diff, quotient) in enumerate(c["jumps"], 1):
        require(diff == c["minima"][k] - c["minima"][k-1], "difference")
        require(m == next(w for w in (k+2, k+3)
                          if any(w % j == 0 for j in range(2, w))), "modulus")
        value = diff*(diff-1)
        if m == k+3:
            value *= (diff+1)*(diff-2)
        require(value == m*quotient, "divisor")
    for k, d, size, num, den in c["sieves"]:
        probs = []
        for p in primes_through(k):
            if p*p <= 2*k:
                continue
            # For a retained prime the upper index already ends in p-1.
            step = 1 if 2*(k % p) < p else p
            bad = sum(comb(n, k) % p == 0
                      for n in range(p*p+step-1, 2*p*p, step))
            probs.append(Fraction(bad*step, p*p))
        require(len(probs) == size, "number of local tests")
        boundary = sum(u*(1-u)*convolution(probs[:i]+probs[i+1:])[d]
                       for i, u in enumerate(probs))
        law = convolution(probs)
        require(law[0]*(sum(law[:d+1])-boundary) == Fraction(num, den), "moment")
    # Alternating lower bound via a different series for the logarithm.
    bound = 0
    for j in range(1, 129):
        x = Fraction(1, 2*j)
        bound += 2*sum((-x)**i / i for i in range(2, 16))
    require(bound > Fraction(1, 3), "saving")
    return 2*64 + 3*63 + 2*12 + 1 + transitions(c["minima"])


def check_divisors(ch):
    for factors, n, count in ch["examples"]:
        require(prod(factors) == n, "product")
        require(set(factors) <= set(primes_through(max(factors))), "primality")
        ds = sorted(prod(a) for j in range(len(factors)+1)
                    for a in combinations(factors, j))
        require(len(set(ds)) == 2**len(factors), "squarefree")
        require(sum(gcd(x, y) == 1 for x, y in zip(ds, ds[1:])) == count, "gcd count")
    # Multiply out each side on unrelated prime labels. Unique factorisation
    # checks every coordinate of the common trade simultaneously.
    labels = list(primes_through(19))
    products = [prod(p for i, p in enumerate(labels) if mask >> i & 1)
                for mask in range(256)]
    for line in ch["orders"]:
        half = bytes.fromhex(line)
        require(prod(products[half[i]] for i in ch["cuts"]) ==
                prod(products[half[i+1]] for i in ch["cuts"]), "trade")
        require(len(half) == len(set(half)) == 128, "prefix")
        require(sum(gcd(products[x], products[y]) == 1
                    for x, y in zip(half, half[1:])) == 62, "prefix score")
    return 4*len(ch["examples"]) + 3*len(ch["orders"])


def check_family(family):
    for m, expected in enumerate(family["counts"], 2):
        s = 1 if m % 2 == 0 else -1
        r = (2**m-s)//3
        columns = []
        for bits in product((0, 1), repeat=5):
            offset = sum(x*(64*r*u+s*v)
                         for x, u, v in zip(bits, (2, 2, 1, 4, 4), (18, 5, 10, 16, 12)))
            part = sum(x << i for i, x in enumerate(bits))
            columns.extend((offset+64*t, 32*t+part) for t in range(2**m))
        columns.sort()
        require(all(x < y for (x, _), (y, _) in zip(columns, columns[1:])), "tie")
        require(sum(u & v == 0 for (_, u), (_, v) in zip(columns, columns[1:]))
                == expected, "family")
    return 2*len(family["counts"])


def check(data):
    return (check_carry(data["carry"]) + check_divisors(data["chambers"])
            + check_family(data["family"]))
