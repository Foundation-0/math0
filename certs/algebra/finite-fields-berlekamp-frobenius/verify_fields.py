"""Independent finite-field checks. All polynomial tuples start at degree zero."""

from functools import lru_cache
from itertools import zip_longest
from math import gcd


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def digits(code, p, size):
    return tuple(code // p**i % p for i in range(size))


def pack(coeffs, p):
    return sum(c * p**i for i, c in enumerate(coeffs))


def trim(a):
    while a and not a[-1]:
        a.pop()
    return tuple(a)


def multiply(a, b, p):
    if not a or not b:
        return ()
    # Kronecker substitution. Each unreduced coefficient is bounded by
    # min(len(a),len(b)) * (p-1)^2, so no carry crosses a slot.
    width = (min(len(a), len(b)) * (p - 1)**2).bit_length()

    def slots(poly):
        return sum(x << (i * width) for i, x in enumerate(poly))

    result = slots(a) * slots(b)
    mask = (1 << width) - 1
    return trim([((result >> (i * width)) & mask) % p for i in range(len(a) + len(b) - 1)])


def remainder(a, b, p):
    work = list(a)
    unit = pow(b[-1], -1, p)
    for offset in reversed(range(len(a) - len(b) + 1)):
        scale = work.pop() * unit % p
        if scale:
            for j, y in enumerate(b[:-1], offset):
                work[j] = (work[j] - scale * y) % p
    return trim(work)


def coprime(a, b, p):
    while b:
        a, b = b, remainder(a, b, p)
    return len(a) == 1


def prime_divisors(m):
    factors = []
    for k in range(2, m + 1):
        if m % k == 0:
            factors.append(k)
            while m % k == 0:
                m //= k
        if m == 1:
            break
    return factors


def mobius(m):
    if m == 1:
        return 1
    return -sum(mobius(d) for d in range(1, m) if m % d == 0)


def irreducible(f, x, p, n, checkpoints):
    """Rabin's test. Substitution T -> T^p raises a polynomial to power p."""
    y = x
    for k in range(1, n + 1):
        if y:
            expanded = [0] * ((len(y) - 1) * p + 1)
            expanded[::p] = y
            y = remainder(expanded, f, p)
        if k in checkpoints:
            diff = trim([(a - b) % p for a, b in zip_longest(y, x, fillvalue=0)])
            if not coprime(f, diff, p):
                return False
    return y == x


def power(base, exponent, product, one=1):
    y = one
    while exponent:
        if exponent & 1:
            y = product(y, base)
        exponent //= 2
        if exponent:
            base = product(base, base)
    return y


def classify(p, n):
    q = p**n
    checkpoints = {n // s for s in prime_divisors(n)}
    tests = [(q - 1) // s for s in prime_divisors(q - 1)]
    polys = []
    primitive = []
    for code in range(q, 2 * q):
        f = digits(code, p, n + 1)
        x = remainder((0, 1), f, p)
        if not irreducible(f, x, p, n, checkpoints):
            continue
        polys.append(code)

        def product(a, b):
            return remainder(multiply(a, b, p), f, p)

        if x and all(power(x, e, product, (1,)) != (1,) for e in tests):
            primitive.append(code)
    return polys, primitive


def product_identity(p, n, catalog):
    q = p**n
    product = (1,)
    for d, codes in catalog.items():
        if n % d == 0:
            for code in codes:
                product = multiply(digits(code, p, d + 1), product, p)
    require(product == (0, p - 1) + (0,) * (q - 2) + (1,), "product coefficients")


def field_tables(p, n, f):
    """Extend addition one digit at a time, then multiply by distributivity."""
    plus = [[0]]
    for k in range(n):
        expanded = []
        for a in range(p):
            for row in plus:
                new = []
                for b in range(p):
                    high = ((a + b) % p) * p**k
                    new.extend(high + c for c in row)
                expanded.append(new)
        plus = expanded

    times_x = [pack(remainder((0,) + digits(a, p, n), f, p), p) for a in range(p**n)]
    times = []
    for a in range(p**n):
        row = [0]
        step = a
        for _ in range(n):
            # Append the next coefficient's translates by step = a * x^k.
            block = row
            for _ in range(1, p):
                block = [plus[step][b] for b in block]
                row.extend(block)
            step = times_x[step]
        times.append(row)
    return plus, times


def homomorphism(plus, times, frob):
    for a, fa in enumerate(frob):
        sums, products = plus[a], times[a]
        fsums, fproducts = plus[fa], times[fa]
        for b, fb in enumerate(frob):
            if frob[sums[b]] != fsums[fb] or frob[products[b]] != fproducts[fb]:
                raise ValueError(f"Frobenius fails at {a}, {b}")


def automorphisms(f, g, plus, times, frob):
    # Any automorphism fixes constants and its value at g determines it.
    roots = set()
    for a in range(len(frob)):
        value = 0
        for c in reversed(f):
            value = plus[times[value][a]][c]
        if value == 0:
            roots.add(a)
    n = len(f) - 1
    powers = [list(range(len(frob)))]
    for _ in range(1, n):
        powers.append([frob[x] for x in powers[-1]])
    images = {sigma[g] for sigma in powers}
    require(len(images) == n and images == roots, "generator images")
    for i, sigma in enumerate(powers):
        for j, tau in enumerate(powers):
            require([sigma[x] for x in tau] == powers[(i + j) % n], "Galois composition")


@lru_cache(maxsize=23)
def reference(p, n):
    """Derive an expected row entirely from p,n. Cache only these small results."""
    polys, primitive = classify(p, n)
    require(primitive, "missing primitive polynomial")
    row = dict(p=p, n=n, irreducibles=polys, primitive=primitive, modulus=primitive[0])
    q = p**n
    f = digits(row["modulus"], p, n + 1)
    g = pack(remainder((0, 1), f, p), p)
    row["generator"] = g
    plus, times = field_tables(p, n, f)

    def product(a, b):
        return times[a][b]

    # Word 0 denotes zero. The all-(p-1) word denotes g^(q-1) = 1.
    words = [0] + [power(g, e, product) for e in range(1, q)]
    require(words[-1] == 1 and len(set(words)) == q, "cyclic generator")
    logs = [-1] * q
    for e in range(1, q):
        logs[words[e]] = e % (q - 1)

    frob = [power(a, p, product) for a in range(q)]
    require(len(set(frob)) == q, "Frobenius permutation")
    require([i for i in range(q) if frob[i] == i] == list(range(p)), "fixed field")
    row["elements"] = []
    for a in range(q):
        inv = power(a, q - 2, product) if a else 0
        require(not a or times[a][inv] == 1, "Fermat inverse")
        trace, norm, b = 0, 1, a
        for _ in range(n):
            trace = plus[trace][b]
            norm = times[norm][b]
            b = frob[b]
        require(b == a and trace < p and norm < p, "conjugates, trace or norm")
        row["elements"].append([logs[a], inv, frob[a], trace, norm])
    homomorphism(plus, times, frob)
    automorphisms(f, g, plus, times, frob)
    check_necklaces(p, n, row, words, frob, plus, times)
    return row


def check_necklaces(p, n, row, words, frob, plus, times):
    q = p**n
    visited = set()
    necklaces, polys, primitive = [], [], []
    for w, a in enumerate(words):
        if w in visited:
            continue
        orbit = []
        t = w
        while t not in visited:
            visited.add(t)
            orbit.append(words[t])
            leading, low = divmod(t, p**(n - 1))
            t = p * low + leading
            require(words[t] == frob[orbit[-1]], "rotation does not match Frobenius")
        require(t == w and n % len(orbit) == 0, "word period")
        if len(orbit) != n:
            continue
        necklaces.append(w)
        # Recover the minimal polynomial in the extension as a product of T - b.
        poly = [1]
        for b in orbit:
            minus_b = times[p - 1][b]
            lower = [times[minus_b][c] for c in poly] + [0]
            poly = [plus[u][v] for u, v in zip([0] + poly, lower)]
        require(max(poly) < p, "minimal polynomial coefficients")
        code = pack(poly, p)
        polys.append(code)
        if a and gcd(w, q - 1) == 1:
            primitive.append(code)
    row["necklaces"] = necklaces
    require(sorted(polys) == row["irreducibles"], "necklace correspondence")
    require(sorted(primitive) == row["primitive"], "primitive orbits")


def check_row(row, p, n):
    expected = reference(p, n)
    require(type(row) is dict and row.keys() == expected.keys(), "field schema")
    for name, value in expected.items():
        require(row[name] == value, f"field ({p}, {n}) disagrees on {name}")


def verify(rows):
    """Check the complete ordered field grid. Raise ValueError on disagreement."""
    bounds = [(2, 10), (3, 6), (5, 4), (7, 3)]
    require(len(rows) == sum(limit for _, limit in bounds), "field grid size")
    counts = dict(fields=0, monic=0, irreducibles=0, primitive=0, necklaces=0,
                  elements=0, nonzero=0, pairs=0, product_coefficients=0, automorphisms=0)
    for p, limit in bounds:
        catalog = {}
        for n in range(1, limit + 1):
            row = rows[counts["fields"]]
            check_row(row, p, n)
            q = p**n
            polys, primitive = row["irreducibles"], row["primitive"]
            catalog[n] = polys
            gauss = sum(mobius(n // d) * p**d for d in catalog if n % d == 0)
            phi = sum(gcd(k, q - 1) == 1 for k in range(1, q))
            require(n * len(polys) == gauss, "Möbius–Gauss formula")
            require(n * len(primitive) == phi, "primitive count")
            product_identity(p, n, catalog)
            counts["fields"] += 1
            counts["monic"] += q
            counts["irreducibles"] += len(polys)
            counts["primitive"] += len(primitive)
            counts["necklaces"] += len(row["necklaces"])
            counts["elements"] += q
            counts["nonzero"] += q - 1
            counts["pairs"] += q * q
            counts["product_coefficients"] += q + 1
            counts["automorphisms"] += n
    return counts
