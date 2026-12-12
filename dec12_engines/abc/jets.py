"""Exact bivariate order-two multiplicity probing and a small dual packet model."""

from fractions import Fraction as Q
from itertools import product
from subprocess import check_output

DEGREE = 4
SLOPES = (-2, -1, 0, 1, 2)
NODES = (-3, -2, -1, 1, 2, 3, 4)
METHODS = ("jets", "rs", "lagrange")


def probe(poly, x, y):
    """The three coefficients of total order < 2 in F(x+u,y+v)."""
    value = dx = dy = Q(0)
    for (a, b), coefficient in poly.items():
        if a < 0 or b < 0 or a + b > DEGREE:
            raise ValueError("the probe expects a bivariate polynomial of degree <= 4")
        coefficient = Q(coefficient)
        value += coefficient * x**a * y**b
        if a:
            dx += coefficient * a * x ** (a - 1) * y**b
        if b:
            dy += coefficient * b * x**a * y ** (b - 1)
    return value, dx, dy


def encode(poly):
    """Take packets along five lines through the origin, omitting the origin."""
    return {m: [probe(poly, t, m * t) for t in NODES] for m in SLOPES}


def solve(rows, n, scalar=Q):
    """Consistent rectangular system, exact by default. Set free variables to zero."""
    a = [list(map(scalar, row)) for row in rows]
    pivots = []
    for col in range(n):
        i = len(pivots)
        pivot = next((j for j in range(i, len(a)) if a[j][col]), None)
        if pivot is None:
            continue
        a[i], a[pivot] = a[pivot], a[i]
        leading = a[i][col]
        a[i][col:] = [v / leading for v in a[i][col:]]
        for row in a[i + 1 :]:
            factor = row[col]
            if factor:
                row[col:] = [v - factor * r for v, r in zip(row[col:], a[i][col:])]
        pivots.append(col)
    if any(row[n] for row in a[len(pivots) :]):
        return None
    result = [scalar(0)] * n
    for i in reversed(range(len(pivots))):
        j = pivots[i]
        result[j] = a[i][n] - sum(a[i][k] * result[k] for k in range(j + 1, n))
    return result


def line_decode(samples, method):
    """Confluent Welch–Berlekamp on projected (value, derivative) pairs."""
    if len(samples) != len(NODES) or method not in METHODS:
        raise ValueError("expected seven samples and one of jets, rs, lagrange")
    if method == "lagrange":
        return solve(
            [[t**j for j in range(DEGREE + 1)] + [value] for t, (value, _) in zip(NODES, samples)][
                : DEGREE + 1
            ],
            DEGREE + 1,
        )

    order = 2 if method == "jets" else 1
    errors = (len(samples) - (DEGREE // order + 1)) // 2
    k = errors * order
    # N=E*f, E monic of degree k with order-fold roots at the bad nodes.
    # N' = E'*f + E*f' supplies the second constraint in a jet packet.
    rows = []
    for t, (value, derivative) in zip(NODES, samples):
        powers = [t**i for i in range(DEGREE + k + 1)]
        rows.append(powers + [-value * x for x in powers[:k]] + [value * powers[k]])
        if order == 2:
            diffs = [0] + [i * powers[i - 1] for i in range(1, len(powers))]
            rhs = [derivative * powers[i] + value * diffs[i] for i in range(k + 1)]
            rows.append(diffs + [-x for x in rhs[:k]] + [rhs[k]])
    solution = solve(rows, DEGREE + 2 * k + 1)
    if solution is None:
        return None
    numerator = solution[:-k]
    locator = solution[-k:] + [Q(1)]
    quotient = [Q(0)] * (DEGREE + 1)
    for j in reversed(range(DEGREE + 1)):
        quotient[j] = numerator[j + k]
        for i, e in enumerate(locator):
            numerator[j + i] -= quotient[j] * e
    if any(numerator):
        return None
    # Reject spurious solutions, including packets outside the assumed radius.
    faults = 0
    for t, (value, derivative) in zip(NODES, samples):
        y = sum(a * t**j for j, a in enumerate(quotient))
        dy = sum(j * quotient[j] * t ** (j - 1) for j in range(1, DEGREE + 1))
        faults += y != value or (order == 2 and dy != derivative)
    return quotient if faults <= errors else None


def assemble(lines, tolerance=0):
    """[t^d] F(t,m*t) is a polynomial of degree <= d in the slope m."""
    if any(lines[m] is None for m in SLOPES):
        return None
    poly = {}
    for degree in range(DEGREE + 1):
        rows = [[m**j for j in range(degree + 1)] + [lines[m][degree]] for m in SLOPES]
        coefficients = solve(rows[: degree + 1], degree + 1, float if tolerance else Q)
        for m in SLOPES:
            error = sum(c * m**j for j, c in enumerate(coefficients)) - lines[m][degree]
            if not abs(error) <= tolerance:
                return None
        for j, c in enumerate(coefficients):
            poly[degree - j, j] = c
    return poly


def decode(channels, method="jets"):
    """Recover coefficients without a list of faulty positions."""
    lines = {}
    for m in SLOPES:
        samples = [(Q(value), Q(dx) + m * Q(dy)) for value, dx, dy in channels[m]]
        lines[m] = line_decode(samples, method)
    return assemble(lines)


def decode_binary(channels, executable):
    """Run all three C line decoders in one process, then assemble in binary64."""
    records = []
    for m in SLOPES:
        if len(channels[m]) != len(NODES) or any(len(p) != 3 for p in channels[m]):
            raise ValueError("each line needs seven value and gradient packets")
        values = [m] + [value for packet in channels[m] for value in packet]
        records.append(" ".join(str(float(value)) for value in values))
    rows = check_output([executable], input="\n".join(records), text=True).splitlines()
    if len(rows) != len(SLOPES) * len(METHODS):
        raise ValueError("unexpected decoder output")
    decoded = {}
    for j, method in enumerate(METHODS):
        lines = {}
        for m, row in zip(SLOPES, rows[j :: len(METHODS)]):
            lines[m] = None if row == "reject" else list(map(float, row.split()))
        decoded[method] = assemble(lines, tolerance=1e-8)
    return decoded


def section(g, value, linear):
    """F_g of two low moments in the dual of Q[T] through degree four."""
    return (value,) + tuple(
        value * g**i + (linear - g * value) * i * g ** (i - 1) for i in range(1, 5)
    )


def dual_decode(masks, vectors):
    """Compute <v,M F'> for all eight tests in a three-channel model."""
    if len(masks) != 3 or len(vectors) != 3 or any(len(v) != 5 for v in vectors):
        raise ValueError("expected three masks and three length-five moment vectors")
    # h(T)=1-3(T-m)^2+2(T-m)^3 has flat values 1,0 at m,m+1.
    weights = []
    for m, v in zip(masks, vectors):
        h = (1 - 3 * m * m - 2 * m**3, 6 * m + 6 * m * m, -3 - 6 * m, 2)
        weights.append([sum(c * v[i + j] for j, c in enumerate(h)) for i in (0, 1)])
    result = []
    for i, j, k in product(range(2), repeat=3):
        a, b, c = weights[0][i], weights[1][j], weights[2][k]
        x, y, z = vectors[0][i], vectors[1][j], vectors[2][k]
        # Substitute F'=h1*h2 + h1*h3 + h2*h3 - 2*h1*h2*h3.
        result.append(a * b * z + a * y * c + x * b * c - 2 * a * b * c)
    return tuple(result)
