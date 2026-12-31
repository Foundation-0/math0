"""Independent integer checks for the equality cases of Erdős 700(a)."""

from collections import Counter
from itertools import combinations, product
from math import comb, gcd, isqrt, prod
from pathlib import Path
import re


def require(condition, *detail):
    if not condition:
        raise ArithmeticError(detail)


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def valuation(x, p):
    require(x > 0 and p >= 2, x, p)
    v = 0
    while x % p == 0:
        v += 1
        x //= p
    return v


def factors(n):
    require(n > 0, n)
    out = {}
    d = 2
    while d * d <= n:
        if n % d == 0:
            out[d] = valuation(n, d)
            n //= d ** out[d]
        d += 1
    if n > 1:
        out[n] = 1
    return out


def digits(n, b):
    row = []
    while n:
        n, v = divmod(n, b)
        row.append(v)
    return row


def row_gcds(n):
    # Exact Pascal row by adjacent ratios, keeping only the gcds.
    x = 1
    result = [1]
    for j in range(1, n + 1):
        x, remainder = divmod(x * (n - j + 1), j)
        require(remainder == 0, n, j)
        result.append(gcd(n, x))
    require(result == result[::-1] and x == 1, n)
    require(result[n // 2] == gcd(n, comb(n, n // 2)), n)
    return result


def coin_mask(n, p, budget):
    # Bit i records an attainable total. Add a power of p by shifting.
    cut = (1 << (n + 1)) - 1
    shifts = []
    w = 1
    while w <= n:
        shifts.append(w)
        w *= p
    rows = [1]
    for _ in range(budget):
        u = rows[-1]
        for w in shifts:
            u |= rows[-1] << w
        rows.append(u & cut)
    result = 0
    for left, right in zip(rows, reversed(rows)):
        reflected = int(format(right, "0%db" % (n + 1))[::-1], 2)
        result |= left & reflected
    return result & ((1 << n) - 2)


def check_classes():
    for n in (0, 1, 2, 3):
        require(min(row_gcds(n)[2:n // 2 + 1], default=0) == 0, "empty range", n)
    count = Counter()
    saved = {}
    for n in [*range(4, 701), 2310, 4830]:
        row = row_gcds(n)
        best = min(row[2:n // 2 + 1])
        fac = factors(n)
        largest = max(fac)
        powers = {p ** j for p, v in fac.items() for j in range(1, v + 1)}
        ds = {d for d in range(2, n + 1) if n % d == 0}
        hits = {}
        cache = {}
        for d in ds:
            key = (1 << n) - 2
            for p in factors(d):
                cap = sum(digits(n, p)) + (p - 1) * valuation(n // d, p)
                if (p, cap) not in cache:
                    cache[p, cap] = coin_mask(n, p, cap)
                key &= cache[p, cap]
            literal = sum(1 << j for j in range(1, n) if (n // d) % row[j] == 0)
            require(key == literal, "partition", n, d)
            require(all(j % d == 0 for j in range(1, n) if key >> j & 1), n, d)
            hits[d] = bool(key)
            count["divisors"] += 1
        for bound in powers:
            rim = [d for d in ds if bound < d < n and
                   all(d // p <= bound for p in factors(d))]
            answer = bound < n and not any(hits[d] for d in rim)
            require(answer == (best == n // bound), "threshold", n, bound)
            if bound >= largest:
                require(all(d <= bound * largest for d in rim), "size", n, bound)
            count["thresholds"] += 1
        if not prime(n):
            saved[n] = (best, best == n // largest, best == n // max(powers))
            count["composites"] += 1
    for n, expected in {
        4: (2, True, False), 8: (2, False, False), 12: (3, False, True),
        30: (6, True, True), 45: (3, False, False), 60: (4, False, False),
        78: (2, False, False), 700: (14, False, False),
        2310: (154, False, False), 4830: (105, False, False),
    }.items():
        require(saved[n] == expected, n, saved[n])
    # For d = 15 at 45 one extra ternary carry is essential.
    require(coin_mask(45, 3, 3) & coin_mask(45, 5, 5) == 0, "missing carry")
    require(coin_mask(45, 3, 5) & coin_mask(45, 5, 5) == (1 << 15) + (1 << 30),
            "restored carry")
    # Dropping the midpoint would lose the unique split for d = 15 at 60.
    require(coin_mask(60, 3, 4) & coin_mask(60, 5, 4) == 1 << 30, "midpoint")
    print("Classes", *(f"{key}={count[key]}" for key in sorted(count)))


def check_examples():
    # Evaluate the binomial coefficients as integers, including the largest one.
    cases = [
        (2310, 30, 154), (4830, 598, 105), (21318, 68, 627),
        (34510, 68, 1015), (73370, 115, 638), (86710, 460, 754),
        (206074, 114, 5423), (71677177, 305509, 84227), (34207446, 86, 397761),
    ]
    for n, j, g in cases:
        fs = factors(n)
        require(prod(fs) == n and all(prime(p) for p in fs), n, fs)
        require(1 < j <= n // 2 and gcd(n, comb(n, j)) == g < n // max(fs), n, j, g)
        require(len(factors(n // g)) == 2, n)
    require(gcd(2310, comb(2310, 29)) >= 210, "perturbed index")
    print("Direct strict inequalities", len(cases))


def block_data(m, p):
    base = p
    while base <= 2 * m * m:
        base *= p
    c = base // m + 1
    require(c < base <= m * c and (m - 1) * (c + 1) <= base, m, p)
    return base, c


def test_blocks(m, r):
    for p, a in factors(m).items():
        b, c = block_data(m, p)
        if digits(r, b).count(c) < a:
            return False
    return True


def check_cofactors():
    pairs = failures = measures = 0
    common = []
    for r in filter(prime, range(2, 151)):
        all_good = r > 12
        for m in range(2, min(r, 19)):
            n = m * r
            fs = factors(n)
            require(max(fs) == max(p ** v for p, v in fs.items()) == r, n)
            best = min(row_gcds(n)[2:n // 2 + 1])
            checks = [comb(n, t * r) for t in range(1, m)]
            require((best == m) == all(x % m == 0 for x in checks), n)
            require(all(x % r for x in checks), "large factor", n)
            if best != m:
                failures += 1
                require(not test_blocks(m, r), "exceptional cover", n)
                if m <= 12:
                    all_good = False
            pairs += 1
        if all_good:
            common.append(r)
    for m, r in [(2, 41), (3, 37), (4, 17489), (5, 151), (6, 19211), (7, 3137)]:
        require(prime(r) and test_blocks(m, r), m, r)
        for t in range(1, m):
            value = comb(m * r, t * r)
            require(value % m == 0, m, r, t)
            for p in factors(m):
                b, c = block_data(m, p)
                require(valuation(value, p) >= digits(r, b).count(c), m, p, r, t)
                measures += 1
    require(failures > 0 and common, failures, common)
    require(not test_blocks(6, 13) and comb(78, 39) % 6 != 0, "negative extension")
    require(not test_blocks(6, 7) and min(row_gcds(42)[2:22]) == 6, "one direction only")
    require(common == [23, 71, 79, 89, 103, 107, 113, 139], "common primes", common)
    print("Prime extensions", pairs, "exceptions", failures, "carry tests", measures)
    print("Simultaneous cofactors 2 through 12", *common)


def check_counts():
    samples = 0
    for b in range(2, 9):
        for length in range(5):
            hist = [Counter() for _ in range(b)]
            for word in product(range(b), repeat=length):
                for c in range(b):
                    hist[c][word.count(c)] += 1
            for c in range(b):
                for z in (1, 2, 3, 7):
                    mass = sum(v * z ** (length - k) for k, v in hist[c].items())
                    require(mass == (1 + (b - 1) * z) ** length, "mass", b, c)
                    for a in range(length + 3):
                        small = sum(v for k, v in hist[c].items() if k < a)
                        require(small * z ** length <= z ** max(a - 1, 0) * mass, b, c, a)
                        samples += 1
    for m in range(2, 16):
        for p, a in factors(m).items():
            b, c = block_data(m, p)
            for x in (0, 1, b - 1, b, b + 1, 4096):
                length = max(1, len(digits(x, b)))
                small = sum(digits(r, b).count(c) < a for r in range(x))
                require(small * 2 ** length <= 2 ** (a - 1) * (2 * b - 1) ** length, x)
    for x in range(10, 513):
        pi = sum(map(prime, range(x)))
        for b in (2, 3, 8, 27, 125):
            require(x <= 3 * b * len(digits(x, b)) * pi, x, b)
    for d in range(1, 8):
        for scale in range(6):
            edge = 4 * scale * d * d
            for k in (edge, edge + 1, edge * 2):
                require(scale * k * d ** k <= (d + 1) ** k, "growth", d, k)
    require(10 * 1 * 3 ** 1 > 4 ** 1, "small exponent")
    print("Digit mass and tail checks", samples)


def lucas_support(n, p):
    # The nonzero coefficients of (1 + X)^n modulo p form a product
    # of digit intervals. Concatenate equal copies by doubling.
    u = 1
    step = 1
    for digit in digits(n, p):
        copies = 1
        while copies < digit + 1:
            u |= u << (step * min(copies, digit + 1 - copies))
            copies *= 2
        step *= p
    require(u.bit_length() == n + 1, "degree", n, p)
    return u


def squarefree_minimum(fs):
    n = prod(fs)
    # Keep the intersection for every subset of the primes.
    # Bits 0, 1, n-1 and n are outside the permitted symmetric interval.
    intersections = {1: (1 << (n - 1)) - 4}
    for p in fs:
        mask = lucas_support(n, p)
        intersections.update({d * p: bits & mask for d, bits in intersections.items()})
    return n // max(d for d, bits in intersections.items() if bits)


def factorial_exponent(n, p):
    count = 0
    while n:
        n //= p
        count += n
    return count


def triple_minimum(p, q, r):
    n = p * q * r
    # For gcd below pq, two primes must be absent, so their product
    # divides the index. Evaluate every such index by factorial valuation.
    best = p * q
    for a, b, c in ((q, r, p), (p, r, q), (p, q, r)):
        for k in range(a * b, n // 2 + 1, a * b):
            if all(factorial_exponent(n, s) == factorial_exponent(k, s)
                   + factorial_exponent(n - k, s) for s in (a, b)):
                best = min(best, c)
    return best


def predicted(p, q, r):
    d, h, e = q - p, r - q, r - p
    if h <= d or r <= h * (2 * h - 1):
        return p
    return q if p <= e * (e + d - 1) else p * q


def check_triples():
    ps = [i for i in range(2, 1001) if prime(i)]
    counts = Counter()
    for p, q, r in combinations(ps, 3):
        if (r - p) ** 2 >= p:
            continue
        got = triple_minimum(p, q, r)
        require(got == predicted(p, q, r), "gap test", p, q, r, got)
        branch = "pq" if got == p * q else "q" if got == q else "p"
        counts[branch] += 1
        if got == p:
            j = q // (r - q) + 1 if r - q <= q - p else r - q - (q - p) - 1
            k = j * q * r
        elif got == q:
            k = (p // (r - p) + 1) * p * r
        else:
            k = r
        n = p * q * r
        k = min(k, n - k)
        require(1 < k <= n // 2, "symmetry", p, q, r, k)
        exact = prod(s for s in (p, q, r) if factorial_exponent(n, s)
                     > factorial_exponent(k, s) + factorial_exponent(n - k, s))
        require(exact == got, "attainment", n, k, exact)
        if n <= 150000:
            require(squarefree_minimum((p, q, r)) == got, "entire support", n)
    require(counts == {"p": 286, "q": 53, "pq": 157}, "coverage", counts)
    for p, q, r, value in ((37, 41, 43, 37), (41, 43, 47, 43), (101, 103, 107, 10403),
                           (197, 199, 211, 197), (11969, 11971, 12049, 11969)):
        require(all(map(prime, (p, q, r))) and (r - p) ** 2 < p, "hypotheses")
        require(triple_minimum(p, q, r) == predicted(p, q, r) == value, p, q, r)
        if p * q * r <= 10000000:
            require(squarefree_minimum((p, q, r)) == value, "full support", p, q, r)
    require(predicted(101, 103, 113) == 101
            and triple_minimum(101, 103, 113) == squarefree_minimum((101, 103, 113)) == 103,
            "gap hypothesis matters")
    print("Close triples", sum(counts.values()), *(f"{k}={counts[k]}" for k in sorted(counts)))


def check_five():
    ps = [i for i in range(2, 104) if prime(i)]
    require(2 * 3 * 5 * 7 * 104 > 21630, "largest prime cutoff")
    rows = [fs for fs in combinations(ps, 5) if fs[-1] <= 37 or prod(fs) <= 21630]
    require(len(rows) == 820 and sum(fs[-1] <= 37 for fs in rows) == 792
            and sum(prod(fs) <= 21630 for fs in rows) == 90, "domain")
    require(sum(fs[-1] <= 29 for fs in rows) == 252, "five primes up to 29")
    require(sum(fs[-1] <= 37 and prod(fs) <= 21630 for fs in rows) == 62, "overlap")
    require(len(set(map(prod, rows))) == len(rows), "duplicates")
    equal = {}
    for fs in rows:
        n = prod(fs)
        value = squarefree_minimum(fs)
        require(value <= n // fs[-1], n)
        if value == n // fs[-1]:
            equal[n] = value
        if n <= 8192 or n in (21630, 48174):
            require(min(row_gcds(n)[2:n // 2 + 1]) == value, "entire row", n)
    require(equal == {21630: 210, 48174: 1302}, "extrema", equal)
    require(max(factors(min(equal))) == 103 and min(max(factors(n)) for n in equal) == 37,
            "extrema differ")
    for n in (21630, 48174):
        p = max(factors(n))
        require(gcd(n, comb(n, p)) == equal[n], "attainment", n)
    # Independently audit the numerical witness data. Read no proof code.
    text = Path(__file__).with_name("Five.lean").read_text(encoding="utf-8")
    data = text.split("private def data :", 1)[1].split("| _ => []", 1)[0]
    triples = [tuple(map(int, t)) for t in re.findall(r"\((\d+),(\d+),(\d+)\)", data)]
    rejected = sorted((fs for fs in rows if prod(fs) not in equal), key=lambda fs: fs[::-1])
    require(len(triples) == len(rejected) == 818, "witness count")
    for fs, (k, p, q) in zip(rejected, triples):
        n = prod(fs)
        require(1 < k <= n // 2 and p in fs and q in fs and p != q and p * q > fs[-1],
                "certificate", n, k, p, q)
        for u in (p, q):
            require(factorial_exponent(n, u) == factorial_exponent(k, u)
                    + factorial_exponent(n - k, u), "valuation", n, k, u)
    print("Five primes", len(rows), "products", len(triples), "exclusions",
          "equalities", sorted(equal.items()))


if __name__ == "__main__":
    check_triples()
    check_five()
    check_classes()
    check_cofactors()
    check_counts()
    check_examples()
