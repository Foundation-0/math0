"""Small exhaustive controls and false rules distinguished by those controls."""

from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, lcm


def matched(kernels, distortion, moment_oracle, lower, pool, group, expected_row):
    checks = 0
    killed = []

    def check(condition, name):
        nonlocal checks
        if not condition:
            raise AssertionError(name)
        checks += 1

    def reject(label, candidate, observed):
        check(candidate != observed, "surviving mutation " + label)
        killed.append(label)

    # Remove the second generator. Count the entire pool for each period.
    null = {}
    for d, expected in ((24, F(5, 6)), (60, F(23, 20))):
        primes = [p for p, _ in kernels.factors((1 << d) - 1) if p > 3]
        orders = [next(j for j in range(1, d+1) if pow(2, j, p) == 1) for p in primes]
        mass = sum(F(1, n) for n in orders)
        check(mass == expected, "one generator")
        null[str(d)] = str(mass)
    old = (3, 5, 7, 13, 19, 37, 73)
    for k in range(36):
        check(any((78557 * 2**k + 1) % p == 0 for p in old), "one-dimensional cover")
    term = 78557 * 2 * 9 + 1
    check(all(term % p for p in old), "second direction")
    reject("carry a one-dimensional cover into the plane", True, any(term % p == 0 for p in old))

    # Check Smith indices, the mod-four restriction and triangular bases
    # against direct counts, including nonprimitive restrictions.
    forms = [(d, a, b) for d in (2, 3, 4, 5, 6, 8, 9)
             for a, b in product(range(d), repeat=2)
             if (a == 1 or (b == 1 and gcd(a, d) > 1))]
    for (m, a, b), (n, c, f) in combinations(forms, 2):
        period = lcm(4, m, n)
        counts = [0] * 4
        for x in range(period):
            for y in range(period):
                if (a*x + b*y) % m == (c*x + f*y) % n == 0:
                    counts[(x-y) % 4] += 1
        idx = period**2 // sum(counts)
        observed = all(counts)
        first = 4*m // gcd(4, m, a+b)
        second = 4*n // gcd(4, n, c+f)
        check(idx == m*n // gcd(m, n, a*f-b*c), "pair index")
        check(observed == (lcm(idx, first, second) == 4*idx), "conditional index")
        basis = moment_oracle._basis(a, b, m)
        check(moment_oracle._join(basis, c, f, n) == (idx, observed), "basis join")

    # Matched lines have identical individual masses.
    for q in (5, 7, 11, 13):
        points = list(product(range(q), repeat=2))
        a, b = distortion.prices(q, q+1)
        for pencil, price in ((False, a), (True, b)):
            hit = set()
            tight = False
            for j in range(q+1):
                for x, y in points:
                    present = (x == 0 if j == q else (y-j*x) % q == 0) if pencil else x == j % q
                    if present:
                        hit.add((x, y))
                n = j+1
                cost = F(max(0, 5*len(hit)-2*q*q), 3)
                check(cost <= price*n*(n-1), "pair charge")
                tight |= cost == price*n*(n-1) and cost > 0
            check(tight, "missing equality witness")

    def density(d, *rows):
        return F(sum(all((a*x + b*y - c) % m == 0 for m, a, b, c in rows)
                     for x, y in product(range(d), repeat=2)), d*d)

    check(kernels.index(7) == 6 and kernels.index(13) == 12, "indices")
    reject("order of two alone", 3, kernels.index(7))
    reject("multiply orders", 12 * 3, kernels.index(13))
    reject("ambient group in place of image", 72, kernels.index(73))
    reject("sum in place of determinant", F(gcd(5, 1*1+1*1), 25),
           density(5, (5, 1, 1, 0), (5, 1, 1, 0)))
    reject("multiply parallel densities", F(1, 25),
           density(5, (5, 1, 0, 0), (5, 1, 0, 1)))
    reject("discard prime-power depth", F(1, 8),
           density(8, (8, 1, 0, 0), (8, 1, 4, 0)))
    reject("replace pair index by lcm", F(1, 4),
           density(4, (4, 1, 0, 0), (4, 0, 1, 0)))
    reject("delete a quarter on every prefix", F(3, 4),
           1 - 4*density(4, (4, 1, -1, 0), (4, 1, -1, 1)))
    reject("treat two separate surjections as joint independence", F(1, 64),
           density(4, (4, 1, 0, 0), (4, 0, 1, 0), (4, 1, -1, 0)))
    reject("erase the lift index", F(1, 5), density(25, (25, 1, 1, 0)))
    reject("invert the CRT sign", pow(6, -1, 7), next(m for m in range(7) if (6*m+1)%7 == 0))
    reject("omit inverse in CRT", -2 % 5, next(m for m in range(5) if (2*m+1)%5 == 0))
    reject("treat a prime equal to the term as composite", (4+1) % 5 == 0, 1 < 5 < 4+1)
    reject("ignore the factor at three", gcd(9, 2) == 1, gcd(9, 6) == 1)
    reject("apply transverse price to parallel lines", distortion.prices(5, 6)[1], F(25, 18))
    reject("replace the pencil with disjoint lines", 5*5, len({
        (x, j*x % 5) for j in range(5) for x in range(5)}))
    reject("charge only unordered pairs", 10 * F(25, 18) >= 25, True)
    reject("round the pair charge down", 10**16 // 3, -((-10**16) // 3))
    # Run altered arithmetic through the actual charge computation.
    for label, alter in (
        ("drop the prefix", lambda k,d,a,b,r,h: (1,d,a,b,r,h)),
        ("treat each layer as squarefree", lambda k,d,a,b,r,h: (k,7*k,a,b,r,h)),
        ("collapse the second generator", lambda k,d,a,b,r,h: (k,d,a,0,r,h)),
        ("forget earlier inflation", lambda k,d,a,b,r,h: (k,d,a,b,0,h)),
        ("force unrestricted fourths", lambda k,d,a,b,r,h: (k,d,a,b,r,4*k)),
        ("drop the determinant depth", lambda k,d,a,b,r,h: (k,d,a%7,b%7,r,h)),
    ):
        mutated = distortion.charge(7, [alter(*row) for row in group])
        reject(label, mutated[-1], expected_row[-1])

    primes = [p for p, d, _, _ in pool if 5040 % d == 0]
    for label, values, m in (
        ("repeat a prime", primes + [5], lower.M),
        ("substitute a composite", [25] + primes[1:], lower.M),
        ("accept an even multiplier", primes, lower.M + 1),
        ("ignore a strict improvement", primes,
         3824607876305858434493504730271355453365687690404785415252731607169),
    ):
        try:
            lower.verify(values, m)
        except AssertionError:
            killed.append(label)
            check(True, label)
        else:
            raise AssertionError("surviving mutation " + label)
    return null, checks, killed
