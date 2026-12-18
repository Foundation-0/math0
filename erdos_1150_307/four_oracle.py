"""Independent integer and rational checks for the four-prime case of Problem 307."""

from bisect import bisect_left
from fractions import Fraction
from itertools import accumulate
from json import dumps
from math import isqrt, prod


CAP = 10**12
TOL = Fraction(1, 10**20)
SPLIT = 10**5


def require(ok, failure):
    if not ok:
        raise AssertionError(failure)


def primes_through(limit):
    composite = bytearray(limit + 1)
    for p in range(2, isqrt(limit) + 1):
        if not composite[p]:
            for multiple in range(p * p, limit + 1, p):
                composite[multiple] = 1
    return [p for p in range(2, limit + 1) if not composite[p]]


def partial_sums(values):
    return list(accumulate(values, initial=0))


def mass(primes):
    return sum((Fraction(1, x) for x in primes), Fraction(0))


def possible_triples():
    primes = primes_through(3000)
    s = partial_sums(Fraction(1, x) for x in primes[:69])
    # AB contains at least the mass of two units. Each product is
    # less than three times the other, since A' = B and B' = A.
    require(s[58] < 2 and s[69] < 3, "initial mass bounds")
    require(prod(primes[:59]) > 3 * 10**110, "product bound")
    require(CAP**4 < 10**55, "largest prime bound")

    # The union excluding g has at most 68 elements. When d is odd,
    # the function x + 1/x decreases throughout the possible range of x.
    x = mass([3, 5, 7]) + Fraction(1, CAP)
    require(x < 1 and x + 1 / x > s[68] + Fraction(1, CAP), "odd d")
    # d = 2pr. Avoid 2 and p in B. For p >= 7 the exclusion of 2 suffices.
    odd_max = s[65] - s[1]
    require((s[1] + Fraction(2, 60) + Fraction(1, CAP)) * odd_max < 1,
            "p exceeds 60")
    tail = Fraction(1, 3000) + Fraction(1, CAP)
    require((s[1] + Fraction(1, 7) + tail) * odd_max < 1,
            "r exceeds 3000 and p is at least 7")
    p5 = s[1] + Fraction(1, 5)
    require((p5 + tail) * (s[66] - p5) < 1, "r exceeds 3000 and p is 5")
    require((s[2] + tail) * (s[66] - s[2]) < 1,
            "r exceeds 3000 and p is 3")
    require((2 * 60 * 3000)**2 < TOL * 10**55, "uniform error bound")

    # Cache masses by allowed prefix. B = ug + d is coprime to du.
    masses = {}
    for p in primes[1:]:
        if p > 60:
            break
        for r in primes:
            if r <= p:
                continue
            d, u = 2 * p * r, 2 * (p + r) + p * r
            prefix = tuple(x for x in primes[:96] if d * u % x)[:64]
            require(len(prefix) == 64, ("allowed prefix", p, r))
            if prefix not in masses:
                masses[prefix] = mass(prefix)
            if masses[prefix] >= Fraction(d, u) - TOL:
                require(p == 3, ("unexpected smaller prime", p, r))
                yield r, d, u


def check_penultimate(d, u, first_61):
    """Exclude all 62-term sums in [d/u - 3/CAP, d/u]."""
    threshold = Fraction(d, u)
    gap = threshold - Fraction(3, CAP) - first_61
    require(gap > 0 and TOL < Fraction(1, CAP), ("penultimate gap", d))
    # The 62nd prime cannot exceed 1/gap. Negative floors give a
    # sorted integer list. Each rounded summand loses less than one.
    scale = 10**20
    costs = [-(scale // x) for x in primes_through(1 // gap) if d * u % x]
    sums = partial_sums(costs)
    lower = -(threshold * scale // 1)
    upper = -((threshold - Fraction(3, CAP)) * scale // 1) + 62

    def search(i, left, total):
        if left == 1:
            j = bisect_left(costs, lower - total, i)
            require(j == len(costs) or total + costs[j] > upper,
                    ("62-term interval", d, total, j))
            return
        # Beyond the first failed test even the cheapest completion
        # is too expensive, since the list is increasing.
        while i + left <= len(costs) and total + sums[i + left] - sums[i] <= upper:
            search(i + 1, left - 1, total + costs[i])
            i += 1

    search(0, 62, 0)


def cf_constant(a, b):
    """Two plus the largest Euclidean quotient. Reduction is unnecessary."""
    require(a > 0 and b > 0, "nonpositive continued fraction")
    largest = 0
    while b:
        quotient, rem = divmod(a, b)
        if quotient > largest:
            largest = quotient
        a, b = b, rem
    return largest + 2


def omissions(core, modulus, size, budget):
    """Enumerate omitted products and reciprocal sums in units of 1/modulus."""
    descending = core[::-1]
    charges = [modulus // x for x in descending]
    prefix = partial_sums(charges)

    def visit(i, left, used, removed):
        if left == 0:
            yield removed, used
            return
        while i + left <= len(core) and used + prefix[i + left] - prefix[i] <= budget:
            yield from visit(i + 1, left - 1, used + charges[i], removed * descending[i])
            i += 1

    if budget >= 0:
        yield from visit(0, size, 0, 1)


def check_case(r, d, u, k, n, allowed, sums):
    core = allowed[:n]
    modulus = prod(core)
    units = sum(modulus // x for x in core)
    threshold = Fraction(d, u) - TOL
    constant = cf_constant(units, modulus)
    largest = -1
    for h in range(n + 1):
        e = k - n + h
        retained = sums[n - h]
        if retained + sums[n + e] - sums[n] < threshold:
            continue
        largest = h
        bounds = []
        for i in range(e):
            need = threshold - retained - (sums[n + i] - sums[n])
            bound = (e - i) // need if need > 0 else None
            if n == 62 and k == 64 and i < e - 1:
                bound = min(CAP, bound) if bound is not None else CAP
            bounds.append(bound)

        # Every extra at most SPLIT, including the case of no extras.
        H = prod(core[n - h:])
        Y = prod(min(b, SPLIT) if b is not None else SPLIT for b in bounds)
        require(modulus > constant * d**2 * u * H**3 * Y,
                ("short final prime", r, k, h))
        if not e:
            continue

        # For q > SPLIT, even replacing the other e-1 extras by their
        # smallest possible values must leave enough mass for the target.
        limit = sums[n + e - 1] + Fraction(1, SPLIT) - threshold
        budget = limit * modulus // 1
        require(None not in bounds[:-1], ("unbounded earlier prime", r, k, h))
        X = prod(bounds[:-1])
        for removed, used in omissions(core, modulus, h, budget):
            numerator = d * modulus - u * (units - used)
            if numerator <= 0:
                # The retained core alone reaches d/u, strictly above B's mass.
                continue
            D = modulus // removed
            require(u * D >= d**2, ("residual too large", r, k, h, removed))
            C = cf_constant(numerator, u * modulus)
            require(u * D > 2 * C**2 * d**2 * X**3,
                    ("long final prime", r, k, h, removed, C, X))
    require(largest >= 0, ("missing case", r, k, n))
    return [r, k, n, largest]


def main():
    cases = []
    primes = primes_through(1000)
    for r, d, u in possible_triples():
        allowed = [x for x in primes if d * u % x]
        require(len(allowed) >= 128, "insufficient extra primes")
        sums = partial_sums(Fraction(1, x) for x in allowed)
        n = bisect_left(sums, Fraction(d, u) - TOL)
        require(62 <= n <= 64 and sums[n] > Fraction(d, u), ("crossing", r, n))
        if n == 62:
            check_penultimate(d, u, sums[61])
        # A is even, B is odd. Since A = B', the number of B-primes is even.
        for k in range(n + n % 2, 65, 2):
            cases.append(check_case(r, d, u, k, n, allowed, sums))
    require(len(cases) == 16, "unexpected number of cases")
    print(dumps({"cases": cases, "cap": CAP, "minimum": 70}, sort_keys=True))


if __name__ == "__main__":
    main()
