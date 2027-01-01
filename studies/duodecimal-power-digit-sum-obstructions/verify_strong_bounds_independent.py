"""Independent certificates for the enlarged square and power bounds."""

from itertools import permutations, product
from math import gcd, isqrt


def certify(condition, context):
    if not condition:
        raise ValueError(context)


def digit_sum(n):
    s = 0
    while n:
        s += n % 12
        n //= 12
    return s


def prefixes():
    # Partition the root into chunks of three digits, including leading zeros.
    chunk = 12**3
    weights = [digit_sum(n) for n in range(chunk)]
    for exponent, maximum_gap, expected_size, minimum, exceptions in (
        (360, 40, 14022, 421, {(360, 358)}),
        (361, 362, 66066, 810, {(361, 360), (361, 361)}),
    ):
        count = 0
        low = 12 * exponent
        exact = set()
        summands = [0] + [12**j for j in range(exponent + 1)]
        for gap in range(maximum_gap + 1):
            v = exponent - gap
            head = summands[-1] + summands[v + 1]
            for index in range(v + 2):
                count += 1
                target = head + summands[index]
                r = isqrt(target)
                if r**2 == target:
                    exact.add((v, index - 1))
                else:
                    score = 0
                    while r:
                        score += weights[r % chunk]
                        r //= chunk
                    low = min(low, score)
        certify(count == expected_size and exact == exceptions and low == minimum,
                (count, low, sorted(exact)))
        print("top", exponent, "blocks", count, "minimum", low, "exact", sorted(exact))
    certify(1 + 11 * (41 - 3) > 418, "gap bound")


def quartic_filter():
    # Retain all ordered lifts. The primes and periods are numerical inputs.
    rows = [(0,) * 4]
    modulus = 1
    for period, moduli in (
        (16, [5, 13, 17, 29, 89, 97, 233, 260753]),
        (48, [157, 20593]),
        (144, [37, 80749]),
        (432, [109, 39097, 306829]),
        (2160, [61, 661, 9781, 19141, 22621]),
    ):
        certify(period % modulus == 0, period)
        rows = [tuple(a + inc for a, inc in zip(row, offsets))
                for row in rows
                for offsets in product(range(0, period, modulus), repeat=4)]
        modulus = period
        for p in moduli:
            certify(p > 3 and all(p % f for f in range(2, isqrt(p) + 1)), p)
            certify(pow(12, period, p) == 1, p)
            residues = {pow(x, 4, p) for x in range(p)}
            radix = [pow(12, i, p) for i in range(period)]
            rows = [row for row in rows if (1 + sum(map(radix.__getitem__, row))) % p in residues]
        certify(len(rows) == 4 and set(rows) == set(permutations((0, 0, 0, 1))), period)
    # For positive exponents a single actual exponent 1 forces residue 13.
    certify(13 not in {x**4 % 16 for x in range(16)}, "first place")
    print("ordered quartic rows", len(rows), "minimum positive position", modulus)
    return modulus


def crt_bounds(c):
    b = 3**c
    for k, target, lower in ((4, 8934, 2159), (8, 3565, 2158)):
        a = 4**c // k
        mod = a * b
        certify(gcd(a, b) == 1 and mod * k == 12**c, k)
        roots = []
        for i, j in product((-1, 1), repeat=2):
            # Start with j modulo the odd factor and solve for its lift.
            value = j + b * (((i - j) * pow(b, -1, a)) % a)
            value %= mod
            certify(value % a == i % a and value % b == j % b, k)
            if value <= 1:
                value += mod
            certify(pow(value, k, 12**c) == 1, k)
            roots.append(value)
        certify(len(set(roots)) == 4, k)
        scaled = min(roots) * 100000 // (12**c)
        certify(scaled == target and min(roots) > 12**lower, k)
        print("power", k, "scaled minimum", scaled, "strictly above 12^", lower)


def local_examples():
    # Exponents are multiples of a common period, with offsets 0 or 1.
    # The period is obtained from Euler's totient of the part prime to 12.
    for modulus in range(2, 513):
        m = modulus
        while gcd(m, 12) > 1:
            m //= gcd(m, 12)
        phi = sum(gcd(a, m) == 1 for a in range(1, m + 1))
        e = phi * modulus.bit_length()
        for k, terms in ((3, 2), (4, 1), (8, 1)):
            total = 1 + (4 - terms) * pow(12, e, modulus) + terms * pow(12, e + 1, modulus)
            certify(total % m == (27 if k == 3 else 16) % m, (modulus, k))
            certify(total % (modulus // m) == 1 % (modulus // m), (modulus, k))
            certify(total % modulus in {pow(x, k, modulus) for x in range(modulus)},
                    (modulus, k))
    print("local solutions for powers 3, 4, 8 at all moduli 2 through 512")


def root_search():
    limit = 250000
    for k, expected in ((3, [3]), (4, [2]), (8, [])):
        hits = []
        for x in range(1, limit + 1):
            if x % 12 == 0:
                continue
            n = x**k
            remaining = 5
            while n and remaining >= 0:
                remaining -= n % 12
                n //= 12
            if remaining == 0:
                hits.append(x)
        certify(hits == expected, (k, hits))
        print("power", k, "primitive roots through", limit, "of sum five", hits)


if __name__ == "__main__":
    prefixes()
    crt_bounds(quartic_filter())
    local_examples()
    root_search()
    print("PASS")
