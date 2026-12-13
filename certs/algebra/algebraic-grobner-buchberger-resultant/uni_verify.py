"""Verify integer certificates without importing the producer."""

from copy import deepcopy
from fractions import Fraction
from math import gcd, prod


def require(ok, why):
    if not ok:
        raise ValueError(why)


def degree_trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def primitive(a):
    content = gcd(*a)
    if a[-1] < 0:
        content = -content
    return [c // content for c in a]


def prs(a, b):
    """Return resultant and primitive gcd via a primitive pseudo-remainder sequence."""
    m = len(a) - 1
    n = len(b) - 1
    if n == 0:
        return b[0] ** m, [1]
    parity = -1 if m * n % 2 else 1
    if m < n:
        value, divisor = prs(b, a)
        return parity * value, divisor

    # After k cancellations, p = lc(b)^k a modulo b. No rational division.
    p = a[:]
    k = 0
    while len(p) >= len(b):
        k += 1
        offset = len(p) - len(b)
        head = p[-1]
        p = [b[-1] * x for x in p]
        for j in range(n + 1):
            p[offset + j] -= head * b[j]
        degree_trim(p)
    if not p:
        return 0, primitive(b)
    content = gcd(*p)
    value, divisor = prs(b, [c // content for c in p])
    numerator = parity * b[-1] ** (m + 1 - len(p)) * content ** n * value
    value, remainder = divmod(numerator, b[-1] ** (k * n))
    require(remainder == 0, "PRS scaling")
    return value, divisor


def resultant(f, g):
    """Return Res(f,g) for nonzero rational polynomials, constant term first."""
    a, b = list(f), list(g)
    require(all(type(c) in (int, Fraction) for c in a + b), "rational polynomials")
    require(degree_trim(a) and degree_trim(b), "zero polynomial")
    if all(type(c) is int for c in a + b):
        return prs(a, b)[0]
    return elimination(sylvester_matrix(a, b), integral=False)


def elimination(matrix, *, integral=True):
    """Rational row elimination of a square matrix."""
    rows = [list(map(Fraction, r)) for r in matrix]
    value = Fraction(1)
    while rows:
        for j, row in enumerate(rows):
            if row[0]:
                break
        else:
            return 0
        pivot = rows.pop(j)
        value *= (-1) ** j * pivot[0]
        reduced = []
        for row in rows:
            ratio = row[0] / pivot[0]
            reduced.append([a - ratio * b for a, b in zip(row[1:], pivot[1:])])
        rows = reduced
    if not integral:
        return value
    require(value.denominator == 1, "nonintegral matrix determinant")
    return value.numerator


def bezout_matrix(f, g):
    """Synthetic division in x with polynomial coefficients in y."""
    size = max(len(f), len(g)) - 1

    def numerator(i, j):
        plus = f[i] * g[j] if i < len(f) and j < len(g) else 0
        minus = g[i] * f[j] if i < len(g) and j < len(f) else 0
        return plus - minus

    carry = [0] * (size + 1)
    rows = []
    for i in range(size, -1, -1):
        coefficients = [numerator(i, j) + carry[j] for j in range(size + 1)]
        require(coefficients[-1] == 0, "Bezout y degree")
        if i:
            rows.insert(0, coefficients[:-1])
            carry = [0] + coefficients[:-1]
        else:
            require(not any(coefficients), "Bezout quotient remainder")
    return rows


def sylvester_matrix(f, g):
    size = len(f) + len(g) - 2

    def coefficient(poly, shift, j):
        power = size - 1 - j - shift
        return poly[power] if 0 <= power < len(poly) else 0

    rows = []
    for poly in (f, g):
        for shift in range(size - len(poly), -1, -1):
            rows.append([coefficient(poly, shift, j) for j in range(size)])
    return rows


def replay(matrix):
    """Recompute the floating determinant by rounding exact dyadic operations."""
    require(all(int(float(x)) == x for r in matrix for x in r), "input rounding")
    rows = [list(map(Fraction, r)) for r in matrix]
    total = Fraction(1)

    def rounded(value):
        return Fraction.from_float(float(value))

    while rows:
        largest = max(abs(row[0]) for row in rows)
        if not largest:
            return 0.0
        k = next(i for i, row in enumerate(rows) if abs(row[0]) == largest)
        pivot = rows[k]
        rows[k] = rows[0]
        total = rounded(total * pivot[0] * (-1 if k else 1))
        residual = []
        for r in rows[1:]:
            scale = rounded(r[0] / pivot[0])
            residual.append([rounded(x - rounded(scale * y))
                             for x, y in zip(r[1:], pivot[1:])])
        rows = residual
    return float(total)


def multiply(f, g):
    return [sum(f[i] * g[k - i] for i in range(len(f)) if 0 <= k - i < len(g))
            for k in range(len(f) + len(g) - 1)]


def polynomial(p, zero=False):
    require(type(p) is list and all(type(c) is int for c in p), "Z[x] encoding")
    require((not p and zero) or (p and p[-1] != 0), "canonical coefficients")


def check_cofactors(f, g, u, v, res):
    polynomial(u, zero=True)
    polynomial(v, zero=True)
    if res == 0:
        require(not u and not v, "singular cofactor convention")
        return
    require(len(u) < len(g) and len(v) < len(f), "cofactor degrees")
    residual = [-res] + [0] * (len(f) + len(g) - 3)
    for coeffs, poly in ((u, f), (v, g)):
        if coeffs:
            for i, c in enumerate(multiply(coeffs, poly)):
                residual[i] += c
    require(not any(residual), "cofactor residual")


def check_delta(row, matrix):
    f, g = row["f"], row["g"]
    m = len(f) - 1
    require(m >= 2 and g == [c * k for k, c in enumerate(f[1:], 1)], "derivative")
    d = row["delta"]
    sign = (1, 1, -1, -1)[m % 4]
    require(type(d) is int and d * f[-1] == sign * row["res"], "discriminant")
    require((d == 0) == (len(row["gcd"]) > 1), "squarefreeness")
    if m == 2:
        c, b, a = f
        require(d == b * b - 4 * a * c, "quadratic formula")
    if m == 3:
        e, c, b, a = f
        formula = b*b*c*c - 4*a*c**3 - 4*b**3*e - 27*a*a*e*e + 18*a*b*c*e
        require(d == formula, "cubic formula")
    if m == 4:
        e, d1, c, b, a = f
        inv2 = 12*a*e - 3*b*d1 + c*c
        inv3 = 72*a*c*e + 9*b*c*d1 - 27*a*d1*d1 - 27*b*b*e - 2*c**3
        require(27 * d == 4 * inv2**3 - inv3**2, "quartic invariants")
    if row["kind"] != "binary64":
        return

    observed = replay(matrix)
    require(observed.hex() == row["float_det_hex"], "binary64 replay")
    target = row["res"]
    if not observed and target:
        drift = "false-zero"
    elif observed and not target:
        drift = "false-nonzero"
    elif (observed < 0 < target) or (target < 0 < observed):
        drift = "wrong-sign"
    else:
        raise ValueError("no qualitative drift")
    require(drift == row["drift"], "drift category")
    if row["id"] == "wilkinson-16":
        require(m == 16 and f[-1] == 1, "Wilkinson degree")
        for j in range(1, 17):
            require(sum(c * j**k for k, c in enumerate(f)) == 0, "Wilkinson root")
        require(d == prod((j-i)**2 for j in range(1, 17) for i in range(1, j)),
                "Wilkinson discriminant")


def check(row):
    common = {"id", "kind", "f", "g", "gcd", "res", "swap", "bezout_det", "u", "v"}
    extras = {
        "multiplicative": {"factor", "factor_res", "product_res"},
        "discriminant": {"delta"},
        "binary64": {"delta", "drift", "float_det_hex"},
    }
    require(type(row) is dict and type(row.get("kind")) is str, "record")
    kind = row["kind"]
    require(kind in extras and row.keys() == common | extras[kind], "fields")
    require(type(row["id"]) is str and row["id"], "identifier")
    for key in ("f", "g", "gcd"):
        polynomial(row[key])
    for key in ("res", "swap", "bezout_det"):
        require(type(row[key]) is int, key)
    f, g = row["f"], row["g"]
    m, n = len(f) - 1, len(g) - 1
    require(m + n > 0, "two constants outside certificate domain")

    res, divisor = prs(f, g)
    require(row["res"] == res and row["gcd"] == divisor, "PRS")
    require((res == 0) == (len(divisor) > 1), "common factor")
    matrix = sylvester_matrix(f, g)
    require(elimination(matrix) == res, "Sylvester determinant")
    swapped = resultant(g, f)
    require(row["swap"] == swapped == (-1)**(m*n) * res, "antisymmetry")
    p = max(m, n)
    signed = (-1)**(p*(p-1)//2)
    scaled = (f[-1]**(m-n) * res if m >= n else (-1)**p * g[-1]**(n-m) * swapped)
    require(row["bezout_det"] == elimination(bezout_matrix(f, g)) == signed * scaled,
            "Bezout determinant")
    check_cofactors(f, g, row["u"], row["v"], res)
    if kind == "multiplicative":
        h = row["factor"]
        polynomial(h)
        require(type(row["factor_res"]) is int and type(row["product_res"]) is int,
                "multiplicative integer fields")
        factor_res = resultant(h, g)
        require(row["factor_res"] == factor_res, "factor resultant")
        require(row["product_res"] == resultant(multiply(f, h), g) == factor_res * res,
                "multiplicativity")
    else:
        check_delta(row, matrix)


def mutations(rows):
    records = {r["id"]: r for r in rows}
    for i, row in enumerate(records.values()):
        target = "product_res" if "product_res" in row else "delta"
        key = ("res", "swap", "bezout_det", target)[i % 4]
        yield f"uni-bit-{row['id']}-{key}", {**row, key: row[key] ^ 1}
    pair = records["mul-3-2-0"]
    for key in ("res", "swap", "bezout_det", "factor_res", "product_res"):
        yield "uni-" + key, {**pair, key: pair[key] + 1}
    for key in ("f", "g", "factor", "u", "v", "gcd"):
        bad = deepcopy(pair)
        bad[key][0] += 1
        yield "uni-" + key, bad
    yield "uni-noncanonical", {**pair, "f": pair["f"] + [0]}
    yield "uni-bool", {**pair, "gcd": [True]}
    yield "uni-extra-field", {**pair, "extra": 1}
    yield "uni-missing-field", {k: v for k, v in pair.items() if k != "v"}
    singular = records["double-root"]
    yield "uni-singular-u", {**singular, "u": [1]}
    yield "uni-singular-gcd", {**singular, "gcd": [1]}
    yield "uni-delta", {**singular, "delta": 1}
    yield "uni-derivative", {**{k: pair[k] for k in singular if k in pair},
                             "kind": "discriminant", "delta": 0}
    for name in ("near-quadratic", "near-cubic", "double-root"):
        row = records[name]
        yield "uni-drift-" + name, {**row, "drift": "none"}
        yield "uni-hex-" + name, {**row, "float_det_hex": 1.0.hex()}
