"""Recursive prime proofs and exact quality bounds for a Frey curve."""

from math import gcd, prod

from .common import require

MAX = (1 << 55) - 1
RADIX = 10**18
# Keep the two orientations of the same even difference in the local tests.
EXAMPLES = {
    "reyssat": (2, 3**10 * 109),
    "nitaj": (11**2, 3**2 * 5**6 * 7**3),
    "de-weger": (1, 2 * 3**7),
    "large": (19 * 1307, 7 * 29**2 * 31**8),
    "power-seven": (3, 5**3),
    "one-eight": (1, 8),
    "four-a": (1, 3),
    "four-b": (3, 1),
    "eight-a": (1, 7),
    "eight-b": (7, 1),
    "sixteen": (1, 15),
    "unit": (1, 1),
    **{f"powers-of-two-{n}": (1, 2**(2 * 3**(n - 1)) - 1) for n in (2, 3, 4)},
    **{f"powers-of-three-{n}": (1, 3**(2**n) - 1) for n in (2, 3, 4, 5)},
}


def factor(n):
    """Construction only. Verification consumes complete factor witnesses."""
    require(1 <= n <= MAX)
    out = {}
    d = 2
    while d * d <= n:
        if n % d == 0:
            out[d] = 0
            while n % d == 0:
                n //= d
                out[d] += 1
        d = 3 if d == 2 else d + 2
    if n > 1:
        out[n] = 1
    return out


def prime_proofs(roots):
    nodes = {}

    def visit(p):
        if p in nodes:
            return
        children = factor(p - 1)
        for q in children:
            visit(q)
        g = next(g for g in range(1, p)
                 if all(pow(g, (p - 1) // q, p) != 1 for q in children))
        nodes[p] = [p, g, len(children)]
        for item in children.items():
            nodes[p].extend(item)

    for p in roots:
        visit(p)
    return nodes


def local(a, b, c):
    """Tate cases after translating the two colliding roots to 0 and L."""
    if not a % 2:
        L, H = a, b
    elif not b % 2:
        L, H = -b, -a
    else:
        L, H = c, -b
    k = (L & -L).bit_length() - 1
    scale = k >= 4 and H % 4 == 1
    if k == 1:
        f = 5
    elif H % 4 == 3:
        f = 4
    elif k <= 3:
        f = 3
    else:
        f = int(k > 4)
    v = 4 + 2 * k - 12 * scale
    components = v + 1 - f
    return k, f, v, components


def bracket(x, y, threshold=0):
    """Stern–Brocot neighbours for log_y(x). Compare only integer powers."""
    a, b = 0, 1
    c, d = 1, 0
    while b + d <= 1024:
        num, den = a + c, b + d
        left, right = x**den, y**num
        if left == right:
            return [num, den] * 2
        if left > right:
            a, b = num, den
        else:
            c, d = num, den
        if b * d >= 10000 and a * 10000 >= threshold * b:
            break
    require(d and a * 10000 >= threshold * b, "requested bound unavailable")
    return [a, b, c, d]


def certify(a, b):
    """Construct a record for two positive coprime summands."""
    require(type(a) is int and type(b) is int and 0 < a and 0 < b)
    c = a + b
    require(c <= MAX and gcd(a, b) == 1)
    factors = [factor(n) for n in (a, b, c)]
    roots = sorted(set().union(*factors))
    radical = prod(roots)
    require(radical < 1 << 120)
    k, f, v, m = local(a, b, c)
    conductor = radical // 2 << f
    delta = (a * b * c >> k)**2 << v
    values = [a, b, c, radical, k, f, v, m, conductor]
    values += [delta // RADIX**i % RADIX for i in range(6)]
    values += bracket(c, radical, 16299 if (a, b) == EXAMPLES["reyssat"] else 0)
    values += bracket(delta, conductor)
    proofs = prime_proofs(roots)
    values.append(len(proofs))
    for p in sorted(proofs):
        values.extend(proofs[p])
        values.extend(fs.get(p, 0) for fs in factors)
    verify(values)
    return values


def generate():
    for name, (a, b) in EXAMPLES.items():
        yield "abc-" + name, certify(a, b)


def _check_bounds(x, y, bounds):
    a, b, c, d = bounds
    require(1 <= a <= 16384 and 1 <= c <= 16384 and 1 <= b <= 10000 and 1 <= d <= 10000)
    require(max(a, c) * y.bit_length() <= 390000)
    require(max(b, d) * x.bit_length() <= 390000)
    gap = b*c - a*d
    require(0 <= gap * 1000 <= b*d, "wide or inverted interval")
    if gap == 0:
        require(x**b == y**a, "false equality")
    else:
        require(x**b > y**a and x**d < y**c, "false power bound")


def verify(values):
    require(type(values) is list and all(type(x) is int for x in values), "expected integers")
    require(len(values) >= 24)
    a, b, c, radical, k, f, v, m, conductor = values[:9]
    require(0 < a < c <= MAX and 0 < b and a + b == c and gcd(a, b) == 1)
    count = values[23]
    require(1 <= count <= 256 and 1 < radical < 1 << 120)
    pos = 24
    known, used = set(), set()
    products = [1, 1, 1]
    rad = 1
    last = 1
    for _ in range(count):
        require(pos + 6 <= len(values))
        p, g, size = values[pos:pos+3]
        pos += 3
        require(last < p <= MAX and 0 < g < p and 0 <= size <= 16)
        require(pos + 2*size + 3 <= len(values))
        children = {}
        for _ in range(size):
            q, e = values[pos:pos+2]
            pos += 2
            require(q in known and q > max(children, default=1) and 1 <= e <= 54)
            children[q] = e
        require(prod(q**e for q, e in children.items()) == p - 1)
        require(pow(g, p - 1, p) == 1)
        for q in children:
            require(gcd(pow(g, (p - 1)//q, p) - 1, p) == 1, "bad Lucas witness")
        known.add(p)
        used.update(children)
        last = p
        counts = values[pos:pos+3]
        pos += 3
        require(all(0 <= e <= 54 for e in counts))
        if any(counts):
            used.add(p)
            rad *= p
            for i, e in enumerate(counts):
                products[i] *= p**e
                require(products[i] <= MAX)
    require(pos == len(values) and used == known)
    require(products == [a, b, c] and rad == radical, "factor reconstruction")
    require(local(a, b, c) == (k, f, v, m), "local data")
    require(conductor == (radical // 2) << f)
    delta = (a * b * c >> k)**2 << v
    require(all(0 <= w < RADIX for w in values[9:15]))
    require(delta == sum(w * RADIX**i for i, w in enumerate(values[9:15])))
    _check_bounds(c, radical, values[15:19])
    _check_bounds(delta, conductor, values[19:23])


def mutations(values):
    for index, label in ((2, "sum"), (3, "radical"), (4, "valuation"),
                         (5, "wild conductor"), (6, "minimality"), (7, "components"),
                         (8, "conductor"), (9, "discriminant"), (27, "prime multiplicity")):
        bad = values.copy()
        bad[index] += 1
        yield label, bad
    if values[2] <= MAX // 2:
        bad = values.copy()
        bad[:3] = [2*n for n in values[:3]]
        yield "common divisor preserving sum", bad
    for start, name in ((15, "quality"), (19, "Szpiro")):
        bad = values.copy()
        # Shift both endpoints by one, preserving interval width and orientation.
        bad[start] += bad[start+1]
        bad[start+2] += bad[start+3]
        yield name + " power exponents", bad
    pos = 24
    while pos < len(values):
        p, _, t = values[pos:pos+3]
        if p > 2:
            bad = values.copy()
            bad[pos+1] = 1
            yield f"Lucas witness for {p}", bad
        pos += 6 + 2*t
    if values[:2] == [1, 3**16 - 1]:
        # Merge factors 5 and 17 into 85, without changing any power,
        # valuation of 2, full product, or the purported radical.
        counts = {2: (0, 6, 0), 3: (0, 0, 16), 41: (0, 1, 0),
                  85: (0, 1, 0), 193: (0, 1, 0)}
        tree = prime_proofs([2, 3, 7, 41, 193])
        tree[85] = [85, 4, 3, 2, 2, 3, 1, 7, 1]
        bad = values[:23] + [len(tree)]
        for p in sorted(tree):
            bad.extend(tree[p])
            bad.extend(counts.get(p, (0, 0, 0)))
        yield "Fermat pseudoprime with complete predecessor", bad
