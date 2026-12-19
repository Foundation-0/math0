"""Independent finite-field replay using pairs and repeated synthetic division."""

from fractions import Fraction
from itertools import product
from math import comb, isqrt


def _require(ok, reason):
    if not ok:
        raise ValueError(reason)


def _degree(coeffs, p):
    _require(coeffs and coeffs[-1] != 0, "expected a nonzero, trimmed polynomial")
    _require(all(type(c) is int and 0 <= c < p for c in coeffs), "invalid coefficient")
    return len(coeffs) - 1


def _gcd(a, b, p):
    a, b = list(a), list(b)
    while True:
        while b and not b[-1]:
            b.pop()
        if not b:
            return [x * pow(a[-1], -1, p) % p for x in a]
        while len(a) >= len(b):
            scale = a[-1] * pow(b[-1], -1, p)
            for i, value in enumerate(reversed(b), 1):
                a[-i] = (a[-i] - scale * value) % p
            a.pop()
        a, b = b, a


def _power(f, n, p):
    # Kronecker substitution. Each coefficient is at most sum(f)^n.
    bits = n * sum(f).bit_length()
    packed = sum(c << (bits * i) for i, c in enumerate(f)) ** n
    mask = (1 << bits) - 1
    result = []
    for i in range((len(f) - 1) * n + 1):
        value = (packed & mask) % p
        if value:
            result.append((i, value))
        packed >>= bits
    return result


def _check_budget(w, a, p, d):
    """Replay the translated Hasse Wronskian by elimination on binomial rows."""
    b, c, m = w["B"], w["C"], w["M"]
    g, e = d // 2, (p + 1) // 2
    _require(c in (b - g, b - g - 1) and c >= 0, "invalid degree caps")
    budget = a + max(p * b, p * c + d * (p // 2))
    _require(w["budget"] == budget, "incorrect degree budget")
    if b >= e or e + c >= p:
        _require(w["wronskian"] is None, "unsupported rank claim")
        return
    orders = [*range(b + 1), *range(e, e + c + 1)]
    n = len(orders)
    matrix = [[comb(i, j) % p for j in range(n)] for i in orders]
    det = 1
    for k, pivot in enumerate(matrix):
        _require(pivot[k], "zero leading minor")
        det = det * pivot[k] % p
        for row in matrix[k + 1:]:
            scale = row[k] * pow(pivot[k], -1, p)
            for j in range(k, n):
                row[j] = (row[j] - scale * pivot[j]) % p
    _require(det == w["wronskian"], "incorrect Hasse Wronskian")
    _require(m < n and 2 * budget - m * p >= 2 * a + p * g - d, "rank obstruction violated")


def _square_terms(w, p, f, half, full, collapsed=False):
    """Expand U(X,Z) f(X)^e + V(X,Z) f(Z)^e at Z=X+T, then check specialization."""
    terms, sign, m = w["terms"], w["target"], w["M"]
    _require(terms and sign in (-1, 1) and 1 <= m <= p, "invalid diagonal parameters")
    _require(len({tuple(t[:3]) for t in terms}) == len(terms), "duplicate monomial")
    degree = max(t[0] for t in terms)
    _require(w["deg_A"] == degree, "incorrect coefficient degree")
    if "B" in w:
        _check_budget(w, degree, p, len(f) - 1)
    jets, expansion = {}, {}
    for a, b, j, c in terms:
        _require(min(a, b) >= 0 and j in (0, 1) and 0 < c < p, "invalid sparse term")
        if "B" in w:
            _require(a < p and b <= (w["C"] if j else w["B"]), "degree cap exceeded")
        for i, value in full:
            k = b + i * j
            jet = jets.setdefault(a + b + i, [0] * m)
            for r in range(min(k + 1, m)):
                jet[r] += value * c * comb(k, r)
        for i, value in half if j else [(0, 1)]:
            u = a + p * b + i
            expansion[u] = (expansion.get(u, 0) + c * value * sign**j) % p
    _require(all(v % p == 0 for jet in jets.values() for v in jet), "nonzero diagonal jet")
    top = max((k for k, v in expansion.items() if v), default=-1)
    _require((top == -1) == collapsed, "incorrect collapse claim")
    if collapsed:
        return
    poly = [expansion.get(i, 0) for i in range(top + 1)]
    # Only the searched witnesses discard factors on the branch locus.
    if "B" in w:
        while len(divisor := _gcd(poly, f, p)) > 1:
            quotient = []
            while len(poly) >= len(divisor):
                c = poly.pop()
                quotient.append(c)
                for i, v in enumerate(reversed(divisor[:-1]), 1):
                    poly[-i] = (poly[-i] - v * c) % p
            _require(not any(poly), "inexact branch division")
            poly = quotient[::-1]
    _require(poly == w["coeffs"], "incorrect specialization")


def _enumerate(p, d, f, square):
    """Solve every fibre of every twist by trying every y in the field."""
    elements = list(product(range(p), range(1 if square else p)))

    def multiply(x, y):
        a, b = x
        c, e = y
        return (a * c + d * b * e) % p, (a * e + b * c) % p

    lhs = []
    for y in elements:
        if square:
            lhs.append(multiply(y, y))
        else:
            z = y
            for _ in range(p - 1):
                z = multiply(z, y)
            lhs.append(((z[0] - y[0]) % p, (z[1] - y[1]) % p))

    targets = (1, -1) if square else range(p)
    selected = {t: [] for t in targets}
    counts = {t: 1 for t in targets}  # the unique point at infinity
    branches = 0
    for x in elements:
        a, b = 0, 0
        for c in reversed(f):
            a, b = multiply((a, b), x)
            a = (a + c) % p
        for t in targets:
            if square:
                rhs = ((a if t == 1 else d * a) % p, 0)
            else:
                # Subtract a constant of trace t.
                rhs = ((a - t * ((p + 1) // 2)) % p, b)
            size = lhs.count(rhs)
            counts[t] += size
            if size == 1 and square:
                branches += int(t == 1)
            elif size:
                _require(size == (2 if square else p), "unexpected fibre size")
                selected[t].append(x)
    _require(sum(map(len, selected.values())) + branches == len(elements), "lost a fibre")
    return selected, counts, branches


def _order(coeffs, x, p, d):
    """The m-th remainder at x is the coefficient of T^m in P(x+T)."""
    # Each selected point is unramified. All points in its fibre share
    # the parameter X-x and the same jet, since the witness depends on X.
    a, b = x
    if b == 0:
        values = list(coeffs)
        for m in range(len(values)):
            for i in range(len(values) - 1, m, -1):
                values[i - 1] = (values[i - 1] + a * values[i]) % p
            if values[m]:
                return m
    work = [(c, 0) for c in coeffs]
    for m in range(len(work)):
        for i in range(len(work) - 1, m, -1):
            u, v = work[i]
            r, s = work[i - 1]
            work[i - 1] = ((r + a * u + d * b * v) % p, (s + a * v + b * u) % p)
        if work[m] != (0, 0):
            return m
    raise ValueError("zero polynomial has no finite order")


def verify(row, orders=None):
    """Return the projective count. Optionally record minimum orders per twist."""
    p, q, g, f = (row[key] for key in ("p", "q", "g", "f"))
    _require(type(p) is int and p > 2 and all(p % n for n in range(2, isqrt(p) + 1)),
             "expected an odd prime")
    _require(row["kind"] in ("square", "as"), "unknown curve family")
    square = row["kind"] == "square"
    degree = _degree(f, p)
    cover = 2 if square else p
    _require(type(q) is int and q == (p if square else p * p), "incorrect field size")
    _require(degree > 0 and degree % cover, "expected a unique point at infinity")
    _require(type(g) is int and 2 * g == (degree - 1) * (cover - 1), "incorrect genus")
    if square:
        derivative = [i * f[i] % p for i in range(1, len(f))]
        _require(_gcd(f, derivative, p) == [1], "singular square cover")
        half, full = (_power(f, n, p) for n in (p // 2, p // 2 + 1))
        for item in row["collapsed"]:
            _square_terms(item, p, f, half, full, collapsed=True)
    residues = {a * a % p for a in range(p)}
    d = next(a for a in range(p) if a not in residues)
    selected, counts, branches = _enumerate(p, d, f, square)
    _require(type(row["branches"]) is int and branches == row["branches"],
             "incorrect branch count")
    primary = 1 if square else 0
    groups = [("raw", "baseline"), ("plain", "unshifted"), ("best", "optimized")]
    if "kernel" in row:
        groups.append(("kernel", "before_split"))
    for group, label in groups:
        witnesses = row[group]
        _require([w["target"] for w in witnesses] == list(selected), "missing or wrong twist")
        bounds = {}
        minima = []
        for w in witnesses:
            t, m, coeffs = w["target"], w["M"], w["coeffs"]
            _require(type(t) is int and type(w["bound"]) is int, "nonintegral witness")
            deg = _degree(coeffs, p)
            _require(type(m) is int and m > 0, "invalid multiplicity")
            if square:
                _require(w["twist"] == ("terms" in w), "missing or spurious terms")
                if w["twist"]:
                    _require(group != "plain", "unexpected twist")
                    _square_terms(w, p, f, half, full)
                else:
                    _require(w == row["plain"][int(t < 0)] and group != "raw", "wrong basis")
            _require(w["bound"] == deg // m, "incorrect degree bound")
            _require(len(selected[t]) * m <= deg, "degree too small for all fibres")
            least = min((_order(coeffs, x, p, d) for x in selected[t]), default=None)
            _require(least is None or least >= m, f"nonzero Hasse coefficient at order {least}")
            minima.append(least)
            bounds[t] = 1 + branches + cover * w["bound"]
            _require(counts[t] <= bounds[t], "twist violates the bound")
        if orders is not None:
            orders[group] = minima

        # Each base coordinate accounts for exactly 'cover' points over
        # the full set of twists, even at a rational branch point.
        total = cover * q + len(bounds)
        upper = bounds.pop(primary)
        lower = max(1 + branches, total - sum(bounds.values()))
        _require(all(type(n) is int for n in row[label]), "nonintegral interval")
        _require(row[label] == [lower, upper], "incorrect projective interval")
        _require(lower <= counts[primary] <= upper, "projective count outside interval")
    return counts[primary]


def check_comparisons(row):
    """Check integer endpoints via defining inequalities, without rounding roots."""
    q, g, n = row["q"], row["g"], row["count"]
    center = q + 1
    width = row["optimized"][1] - row["optimized"][0]
    for key, scale, ratio in zip(("weil", "serre"), (1, g), row["width_ratios"], strict=True):
        lo, hi = row[key]
        r, rem = divmod(hi - center, scale)
        square = 4 * q * (g // scale) ** 2
        _require(not rem and 0 <= r and r * r <= square < (r + 1) ** 2, f"incorrect {key} radius")
        _require(lo + hi == 2 * center and lo <= n <= hi, f"incorrect {key} interval")
        _require(Fraction(ratio) * (hi - lo) == width, f"incorrect {key} width ratio")

    # Ihara uses N_2 >= N_1 and Cauchy on the g conjugate pairs.
    e = row["ihara"] - center
    limit = g * (q * q - q + 2 * g * q)
    _require(e >= 0 and e * (e + g) <= limit < (e + 1) * (e + g + 1) and n <= row["ihara"],
             "incorrect Ihara bound")
    _require(2 * g * g <= q * (q - 1) ** 2, "outside the first two Oesterlé regimes")
    first = q >= 2 * g and (q - 2 * g) ** 2 >= q
    _require(row["oesterle"] == (row["weil"][1] if first else row["ihara"]),
             "incorrect Oesterlé bound")
