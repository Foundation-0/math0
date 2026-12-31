"""Exact finite checks for the two proofs. All failures survive optimisation."""

from fractions import Fraction
from math import isqrt, prod


def require(test, message):
    if not test:
        raise ValueError(message)


def radical(n):
    """Product of distinct prime divisors by trial division, for positive n."""
    require(n > 0, "radical outside the test domain")
    r = 1
    p = 2
    while p * p <= n:
        if n % p == 0:
            r *= p
            while n % p == 0:
                n //= p
        p += 1 if p == 2 else 2
    return r * n


def powerful_sieve(limit):
    # Strike out precisely the numbers with a prime of multiplicity one.
    prime = bytearray([1]) * (limit + 1)
    keep = bytearray([1]) * (limit + 1)
    for p in range(2, limit + 1):
        if prime[p]:
            for m in range(p, limit + 1, p):
                if m > p:
                    prime[m] = 0
                if m % (p * p):
                    keep[m] = 0
    return {m for m in range(limit + 1) if keep[m]}


def check_spacing():
    limit = 100_000
    numbers = powerful_sieve(limit)
    # Independently generate the same set by splitting exponents into 2s and 3s.
    generated = {0}
    b = 1
    while b**3 <= limit:
        generated.update(a*a*b**3 for a in range(1, isqrt(limit // b**3) + 1))
        b += 1
    require(numbers == generated and len(numbers) == 620, "powerful number census")
    require({0, 1, 8, 36, 72} <= numbers, "initial indices or mixed powers")
    require(numbers.isdisjoint({2, 3, 6, 12, 18}), "single prime factors")
    require(2*3*6 in numbers, "product can be powerful without powerful entries")
    terms = sorted(numbers)
    for n, m, last in zip(terms, terms[1:], terms[2:]):
        if n:
            r = radical(n) * radical(m) * radical(last)
            require(n*m*last % (r*r) == 0, "square of the product of radicals")
        # A finite benchmark exponent only. The theorem chooses its own c.
        require((last-n)**8 > n, "finite span benchmark")
    require({121, 125, 128} <= numbers and (128-121)**2 < 121,
            "the square root exponent should fail")
    trials = 0
    for n in range(1, 101):
        for b in range(2, 16):
            for a in range(1, b):
                x, y = Fraction(n, a), Fraction(b, a)
                u, v, w = 1/x, 1/(x+1), 1/(x+y)
                den = (y-1)*u - y*v + w
                require(den > 0 and (-y*v + y*y*w) / den == x*x, "recovery")
                require((-y*v + y*w) / den != x*x, "altered matrix entry")
                total = n*(n+a)*(n+b)
                support = radical(total)*a*b
                for t in (x, y, x+1, x+y):
                    require(support % radical(t.numerator*t.denominator) == 0,
                            "prime outside the proposed support")
                if n >= 2:
                    require(total <= n**3*b**2, "size of the triple product")
                trials += 1
    x, y = Fraction(7, 3), Fraction(1)
    require((y-1)/x - y/(x+1) + 1/(x+y) == 0, "coincident shifts")
    print(f"364 passed for {len(terms)} entries including zero and {trials} rational pairs")


def differences(n):
    return {n//a - a for a in range(1, isqrt(n)+1) if n % a == 0}


def factors(n, d):
    root = isqrt(d*d + 4*n)
    if root*root != d*d + 4*n or (root-d) % 2:
        return None
    return (root-d)//2, (root+d)//2


def check_pair(n, d):
    pair = factors(n, d)
    require(pair is not None and prod(pair) == n and pair[1]-pair[0] == d,
            "factor witness")


def check_differences():
    for n in range(1, 601):
        require(differences(n) == {d for d in range(n+1) if factors(n, d)},
                "divisor and square tests disagree")
    require(differences(12) & differences(42) == {1, 11}, "two rows")
    rows = (79200, 227205, 1258560)
    columns = {36, 468, 692, 1028}
    require(set.intersection(*map(differences, rows)) == columns, "three by four")
    for d in columns:
        sextic = prod(d*d + 4*n for n in rows)
        require(isqrt(sextic)**2 == sextic, "common difference sextic")
        require(any(factors(n, d+1) is None for n in rows), "perturbed difference")
    for first in columns:
        roots = set()
        for n in rows:
            x = isqrt(first**2 + 4*n)
            roots.add(x)
            shifts = {d*d-first**2 for d in columns if d != first}
            require(len(shifts) == 3 and 0 not in shifts, "repeated root")
            value = prod(x*x+c for c in shifts)
            require(isqrt(value)**2 == value, "distinguished root sextic")
        require(len(roots) == len(rows), "coordinate collision")
    require(factors(12, 0) is None and factors(36, 0) == (6, 6), "zero difference")
    # Bremner's order-four example, also checked by direct enumeration.
    four = (65984625, 508032000, 1578963456, 2505664000)
    shared = set.intersection(*map(differences, four))
    require({5040, 27720, 68880, 164976} <= shared, "order four")
    print("885 passed for 600 divisor sets and the three by four and four by four examples")


def check_sharpness():
    q, legs = 4680, {18711}
    for size in range(1, 7):
        require(q > 0 and q % 2 == 0 and len(legs) == size, "scale or cardinality")
        odd = [x for x in legs if x % 2]
        require(len(odd) == 1, "parity separation")
        for x in legs:
            for row in ((5*q)**2, (9*q)**2):
                check_pair(row, 2*x)
            for d in (0, 10*q, 18*q):
                check_pair(x*x, d)
        if size == 6:
            break
        x = odd[0]
        y, z = (isqrt(x*x + (j*q)**2) for j in (5, 9))
        scale = 2*x*y*z
        leg = abs(x**4 - (5*q * 9*q)**2)
        q *= scale
        legs = {scale*t for t in legs} | {leg}
        require(factors((5*q)**2, 2*leg+2) is None, "perturbed new leg")
    print("885 sharpness passed for six successive scales")


if __name__ == "__main__":
    check_spacing()
    check_differences()
    check_sharpness()
