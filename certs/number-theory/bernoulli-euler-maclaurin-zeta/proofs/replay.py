"""Check the arithmetic independently of the certificate producer."""

from fractions import Fraction
from itertools import combinations
from math import comb, factorial, prod


def require(ok, message):
    if not ok:
        raise ValueError(message)


def triangle():
    """The first entry after each in-place sweep gives B_m with positive B_1."""
    work = []
    for m in range(61):
        work.append(Fraction(1, m + 1))
        for j in range(m, 0, -1):
            work[j - 1] = j * (work[j - 1] - work[j])
        yield -work[0] if m == 1 else work[0]


def bernoulli(rows):
    b = list(triangle())
    require(rows == list(map(str, b)), "Akiyama–Tanigawa mismatch")
    require(b[0] == 1 and b[1] == Fraction(-1, 2), "Bernoulli convention")
    for m in range(1, 61):
        total = sum(comb(m + 1, j) * b[j] for j in range(m + 1))
        require(total == 0, f"binomial identity at {m}")
        if m % 2 == 0:
            require((-1)**(m//2 + 1) * b[m] > 0, f"even sign at {m}")
        elif m > 1:
            require(b[m] == 0, f"odd zero at {m}")
    return b


def sieve():
    available = set(range(2, 62))
    while available:
        p = min(available)
        available.difference_update(range(p, 62, p))
        yield p


def clausen(rows, b):
    require(len(rows) == 30, "Clausen coverage")
    for m, row in zip(range(2, 61, 2), rows):
        primes = [p for p in sieve() if m % (p - 1) == 0]
        denominator = b[m].denominator
        require(set(row) == {"m", "primes", "denominator", "lifted"}, "Clausen fields")
        require(row["m"] == m and row["primes"] == primes, f"prime set at {m}")
        require(denominator == row["denominator"] == prod(primes)
                and denominator % 6 == 0
                and all(denominator % (p*p) for p in primes), f"denominator at {m}")
        # Clear denominators, including for the negative lifts.
        numerator = b[m].numerator + sum(denominator // p for p in primes)
        require(numerator == row["lifted"] * denominator, f"integer lift at {m}")


def kummer(rows, b):
    odd_primes = list(sieve())[1:]
    require([r["prime"] for r in rows] == odd_primes, "Kummer prime coverage")
    counts = [0, 0]
    for row in rows:
        p = row["prime"]
        require(set(row) == {"prime", "irregular", "pairs"}, "Kummer fields")
        require(type(row["pairs"]) is list, f"Kummer pair list at {p}")
        witnesses = []
        for j in range(2, p - 1, 2):
            quotient, remainder = divmod(b[j].numerator, p)
            if remainder == 0:
                witnesses.append([j, quotient])
        require(row["irregular"] == witnesses, f"regularity at {p}")
        if p == 37:
            require(witnesses == [[32, -208360028141]]
                    and b[32].numerator == -7709321041217, "irregular pair (37,32)")
        indices = [(i, j) for i, j in combinations(range(2, 61, 2), 2)
                   if i % (p - 1) == j % (p - 1) != 0]
        require([(i, j) for i, j, _ in row["pairs"]] == indices, f"pair coverage at {p}")
        counts[bool(witnesses)] += len(indices)
        for m, n, r in row["pairs"]:
            left, right = b[m] / m, b[n] / n
            require(0 <= r < p and (left - right).numerator % p == 0,
                    f"Kummer congruence at {p}, {m}, {n}")
            for x in (left, right):
                require(x.denominator % p and (x.numerator - r*x.denominator) % p == 0,
                        f"residue at {p}, {m}, {n}")
    require(counts == [464, 13], "Kummer totals")


def faulhaber(data, b):
    points = [*range(101), 257, 1024]
    require(set(data) == {"points", "polynomials"} and data["points"] == points,
            "Faulhaber sample points")
    require(len(data["polynomials"]) == 21, "Faulhaber coverage")
    for p, row in enumerate(data["polynomials"]):
        require(set(row) == {"p", "coefficients", "sums"} and row["p"] == p,
                "Faulhaber degree")
        # Ascending powers of x. Recover B^+ from the signed convention.
        a = [Fraction(0)]
        for j in range(1, p + 2):
            k = p + 1 - j
            a.append((-1)**k * comb(p, k) * b[k] / j)
        require(row["coefficients"] == [str(c) for c in reversed(a)],
                f"polynomial at {p}")
        # F(x+1)-F(x) = (x+1)^p coefficient by coefficient, so all n follow.
        for k in range(p + 1):
            difference = sum(comb(j, k) * a[j] for j in range(k + 1, p + 2))
            require(difference == comb(p, k), f"difference at {p}, {k}")
        expected = [sum(i**p for i in range(1, n + 1)) for n in points]
        require(row["sums"] == expected, f"direct power sums at {p}")


def eta_continuation(n):
    """Euler's transformed eta series at -n terminates after n differences."""
    column = [j**n for j in range(1, n + 2)]
    total = 0
    while column:
        total = 2 * total + column[0]
        column = [x - y for x, y in zip(column, column[1:])]
    scale = 2**(n + 1)
    return Fraction(total, scale * (1 - scale))


def zeta(data, b):
    require(set(data) == {"even", "nonpositive"} and len(data["even"]) == 30
            and len(data["nonpositive"]) == 60, "zeta coverage")
    # Euler's convolution from the differential equation for x cot(x).
    ratios = [Fraction(0), Fraction(1, 6)]
    for k in range(2, 31):
        convolution = sum(ratios[i] * ratios[k - i] for i in range(1, k))
        ratios.append(2 * convolution / (2*k + 1))
    for k, value in enumerate(ratios[1:], 1):
        require(data["even"][k - 1] == str(value) and value > 0
                and value * factorial(2*k) == 2**(2*k - 1) * abs(b[2*k]),
                f"even zeta ratio at {2*k}")
    for n, entry in enumerate(data["nonpositive"]):
        value = eta_continuation(n)
        require(entry == str(value) and value == (-1)**n * b[n + 1] / (n + 1),
                f"zeta at {-n}")
        if n > 0 and n % 2 == 0:
            require(value == 0, f"trivial zero at {-n}")
    require(data["nonpositive"][:4] == ["-1/2", "-1/12", "0", "1/120"],
            "initial zeta values")
