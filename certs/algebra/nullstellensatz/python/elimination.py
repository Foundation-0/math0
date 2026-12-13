"""Sylvester and plane-conic certificates over the rationals."""

from core import (Poly, check, const, exact_div, fmt, fraction_text, modulus,
                  nat, nvars, parse, rational, ring, var)


def bareiss(matrix):
    """Compute a determinant in the polynomial ring by exact division."""
    rows = [list(row) for row in matrix]
    size = len(rows)
    check(all(len(row) == size for row in rows), "nonsquare determinant")
    if not size:
        return const(1)
    previous, sign = const(1), 1
    for k in range(size - 1):
        pivot = next((i for i in range(k, size) if rows[i][k]), None)
        if pivot is None:
            return const(0)
        if k != pivot:
            rows[k], rows[pivot] = rows[pivot], rows[k]
            sign = -sign
        for i in range(k + 1, size):
            for j in range(k + 1, size):
                minor = rows[k][k] * rows[i][j] - rows[i][k] * rows[k][j]
                rows[i][j] = exact_div(minor, previous)
        previous = rows[k][k]
    return sign * rows[-1][-1]


def xdegree(f):
    return max((e[0] for e in f), default=-1)


def sylvester(f, g):
    """Rows of shifted f, then shifted g. Eliminate the first variable."""
    m, d = xdegree(f), xdegree(g)
    check(min(m, d) > 0, "need positive degrees")
    rows = []
    for h, degree, copies in ((f, m, d), (g, d, m)):
        coeffs = [Poly({(0, *e[1:]): c for e, c in h.items() if e[0] == j})
                  for j in range(degree, -1, -1)]
        for i in range(copies):
            rows.append([const(0)] * i + coeffs + [const(0)] * (copies - 1 - i))
    return rows


def adjugate_row(matrix, d):
    """The last row of adj(Syl) yields the coefficients of A and B."""
    row = []
    for i in range(len(matrix)):
        minor = [r[:-1] for j, r in enumerate(matrix) if i != j]
        row.append((-1) ** (i + len(matrix) - 1) * bareiss(minor))

    def horner(coeffs):
        h = const(0)
        for c in coeffs:
            h = h * var(0) + c
        return h

    return horner(row[:d]), horner(row[d:])


def derivative(f):
    return Poly({(e[0] - 1, *e[1:]): e[0] * c for e, c in f.items() if e[0]})


ARITIES = {"coprime": 1, "common_root": 1, "cubic": 3, "quartic": 4,
           "circle_hyperbola": 2, "tangent": 2, "cancel_zero": 1, "cancel_sign": 1}
CANCELLATION = {"cancel_zero": (67108865, 67108862, 0),
                "cancel_sign": (268435466, 268435467, 2)}
ROOTS = {"common_root": 1, "cancel_zero": CANCELLATION["cancel_zero"][0]}


def problem(name):
    x = var(0)
    if name == "coprime":
        return x**2 + 1, x**2 - 2*x + 2
    if name == "common_root":
        return x**2 - 1, x**2 - 3*x + 2
    if name in ("cubic", "quartic"):
        p, q = var(1), var(2)
        f = x**3 + p*x + q if name == "cubic" else x**4 + p*x**2 + q*x + var(3)
        return f, derivative(f)
    if name in CANCELLATION:
        a, b, delta = CANCELLATION[name]
        return (x-a)*(x-b) + delta, x-a
    y, x = var(0), var(1)
    if name == "circle_hyperbola":
        return x**2 + y**2 - 25, x*y - 12
    check(name == "tangent", "unknown resultant")
    return x**2 + y**2 - 1, y - 1


def discriminant(name):
    p, q = var(1), var(2)
    if name == "cubic":
        return -4*p**3 - 27*q**2
    r = var(3)
    return (256*r**3 - 128*p**2*r**2 + 144*p*q**2*r - 27*q**4
            + 16*p**4*r - 4*p**3*q**2)


def verify_resultant(name, reader):
    custom = name.startswith("custom_") and len(name) > 7
    check(custom or nvars() == ARITIES.get(name), "resultant arity or name")
    f, g = map(parse, reader.next("inputs", 2))
    if not custom:
        check((f, g) == problem(name), "resultant inputs")
    check(xdegree(f) + xdegree(g) <= 7, "Sylvester dimensions")
    result = parse(reader.next("result", 1)[0])
    matrix = sylvester(f, g)
    check(result == bareiss(matrix), "Sylvester determinant")
    a, b = map(parse, reader.next("bezout", 2))
    check(xdegree(a) < xdegree(g) and xdegree(b) < xdegree(f), "Bézout bounds")
    check(a*f + b*g == result, "Bézout identity")
    # For singular matrices the identity alone even admits A = B = 0.
    if not result:
        check((a, b) == adjugate_row(matrix, xdegree(g)), "singular adjugate")
    if custom:
        return
    if name in ("cubic", "quartic"):
        delta = parse(reader.next("disc", 1)[0])
        sign = (-1) ** (xdegree(f) * (xdegree(f) - 1) // 2)
        check(delta == sign * result and delta == discriminant(name), "discriminant")
    elif name in ROOTS:
        root = rational(reader.next("root", 1)[0])
        check(not result and root == ROOTS[name], "common root")
        for h in (f, g):
            check(sum(c * root**e[0] for e, c in h.items()) == 0, "root evaluation")
    elif name == "circle_hyperbola":
        x = var(1)
        check(result == (x**2 - 9)*(x**2 - 16), "circle eliminant")
    elif name == "tangent":
        check(result == var(1)**2, "double root")
    else:
        check(result == const(5 if name == "coprime" else 2), "nonzero resultant")


# Every projective record uses F = YZ - X^2. On the charts Z != 0 and
# Y != 0 the inverse of [S:T] -> [ST:S^2:T^2] is [X:Z] and [Y:X]
# respectively. Local multiplicity is therefore the pullback vanishing order.
POINTS = {
    "proj_secant": [(-2, 4, 1, 1), (-1, 1, 1, 1), (1, 1, 1, 1), (2, 4, 1, 1)],
    "proj_tangent": [(-1, 1, 1, 2), (1, 1, 1, 2)],
    "proj_infinity": [(0, 0, 1, 1), (1, 1, 1, 1), (0, 1, 0, 2)],
}


def affine(name):
    x, y = var(0), var(1)
    f = y - x**2
    if name == "proj_infinity":
        return f, y - 2*x**2 + x
    if name == "proj_tangent":
        return f, x**2 + y**2 - 3*y + 1
    return f, x**2 + y**2 - 6*y + 4


def homogenize(f):
    degree = f.degree()
    return Poly({(i, j, degree - i - j): c for (i, j, _), c in f.items()})


def pullback(f):
    s, t = var(0), var(1)
    return sum((c * (s*t)**i * (s**2)**j * (t**2)**k
                for (i, j, k), c in f.items()), const(0))


def verify_projective(name, reader):
    check(name in POINTS and nvars() == 3, "projective name or arity")
    f, g = map(parse, reader.next("affine", 2))
    check((f, g) == affine(name), "affine equations")
    first, second = map(parse, reader.next("homogeneous", 2))
    check((first, second) == (homogenize(f), homogenize(g)), "homogenization")
    h = parse(reader.next("pullback", 1)[0])
    check(not pullback(first) and h and h == pullback(second), "conic restriction")
    total = first.degree() * second.degree()
    count = nat(reader.next("points", 1)[0], total)
    factors = const(h[max(h)])
    previous, infinity = None, False
    s, t = var(0), var(1)
    for _ in range(count):
        point = reader.next("point", 4)
        x, y, z = map(rational, point[:3])
        m = nat(point[3], total)
        check(m >= 1 and not infinity, "point order or multiplicity")
        if z:
            check(z == 1 and y == x*x, "affine point on parabola")
            check(previous is None or x > previous, "duplicate or unsorted point")
            previous = x
            factors *= (s - x*t)**m
        else:
            check(x == 0 and y == 1, "point at infinity")
            infinity = True
            factors *= t**m
        total -= m
    check(total == 0 and factors == h, "intersection multiplicities")


def verify(kind, name, reader):
    check(modulus() == 0, "elimination requires rational coefficients")
    if kind == "res":
        verify_resultant(name, reader)
    else:
        check(kind == "projective", "unknown elimination kind")
        verify_projective(name, reader)


def resultant_certificate(f, g):
    """Body of a custom resultant record over Q in the active ring."""
    check(modulus() == 0 and xdegree(f) + xdegree(g) <= 7, "resultant domain")
    matrix = sylvester(f, g)
    a, b = adjugate_row(matrix, xdegree(g))
    return [f"inputs {fmt(f)} {fmt(g)}", f"result {fmt(bareiss(matrix))}",
            f"bezout {fmt(a)} {fmt(b)}"]


def generate():
    for name, size in ARITIES.items():
        ring(size)
        f, g = problem(name)
        lines = resultant_certificate(f, g)
        if name in ("cubic", "quartic"):
            lines.append("disc " + fmt(discriminant(name)))
        elif name in ROOTS:
            lines.append("root " + fraction_text(ROOTS[name]))
        yield "res", name, size, 0, lines
    for name, points in POINTS.items():
        ring(3)
        f, g = affine(name)
        first, second = homogenize(f), homogenize(g)
        lines = [f"affine {fmt(f)} {fmt(g)}", f"homogeneous {fmt(first)} {fmt(second)}",
                 f"pullback {fmt(pullback(second))}", f"points {len(points)}"]
        for x, y, z, m in points:
            lines.append(f"point {x}/1 {y}/1 {z}/1 {m}")
        yield "projective", name, 3, 0, lines
