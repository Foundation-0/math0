"""Exact quadrature from tridiagonal resolvents.

For a rule with node polynomial D, the proper fraction A(z)/D(z) encodes
sum_i w_i/(z - x_i). Its Laurent coefficients give the quadrature moments
without ever rounding algebraic numbers. Polynomial coefficients ascend.
"""

import re
from fractions import Fraction as Q
from math import comb, prod

RULES = ("gauss", "semicircle", "lobatto", "chebyshev", "hahn")
ORDERS = range(1, 11)
_LAST = 12
_POINTS = {
    ("gauss", 1): (("0", "1"),),
    ("semicircle", 1): (("0", "1"),),
    ("semicircle", 2): (("-1/2", "1/2"), ("1/2", "1/2")),
    ("lobatto", 1): (("-1", "1/2"), ("1", "1/2")),
    ("lobatto", 2): (("-1", "1/6"), ("0", "2/3"), ("1", "1/6")),
    ("chebyshev", 1): (("6", "1"),),
    ("chebyshev", 3): (("1", "7/25"), ("6", "11/25"), ("11", "7/25")),
    ("hahn", 1): (("24/5", "1"),),
}


def _jacobi(rule, k):
    """Diagonal and lower recurrence coefficient of the monic family."""
    if rule in ("gauss", "lobatto"):
        return Q(0), Q(k * k, 4 * k * k - 1)
    if rule == "semicircle":
        return Q(0), Q(int(k > 0), 4)
    a, b = (0, 0) if rule == "chebyshev" else (1, 2)
    s = a + b

    def forward(j):
        return Q((j + s + 1) * (j + a + 1) * (_LAST - j),
                 (2 * j + s + 1) * (2 * j + s + 2))

    if k == 0:
        return forward(0), Q(0)
    back = Q(k * (k + s + _LAST + 1) * (k + b),
             (2 * k + s) * (2 * k + s + 1))
    return forward(k) + back, forward(k - 1) * back


def _characteristic(diagonal, coupling):
    previous, current = [], [Q(1)]
    for b, c in zip(diagonal, coupling):
        following = [Q(0), *current]
        for j, value in enumerate(current):
            following[j] -= b * value
        for j, value in enumerate(previous):
            following[j] -= c * value
        previous, current = current, following
    return current


def _make(rule, n):
    # The first return walk from level zero that reaches level n takes
    # 2n steps. Its weight changes when the last coupling is altered.
    lobatto = rule == "lobatto"
    m = n + int(lobatto)
    pairs = [_jacobi(rule, k) for k in range(n + 1)]
    diagonal = [b for b, _ in pairs[:m]]
    coupling = [c for _, c in pairs[:m]]
    if lobatto:
        coupling[n] = Q(n, 2 * n - 1)  # P_n(1) / P_{n-1}(1) in monic scaling
    error = (pairs[n][1] - (coupling[n] if lobatto else 0)) * prod(coupling[1:n])

    nodes = _characteristic(diagonal, coupling)
    numerator = _characteristic(diagonal[1:], coupling[1:])
    # Row vector e_0^T J^k, with ones above the diagonal.
    vector = [Q(1)] + [Q(0)] * (m - 1)
    sums = [vector[0]]
    for _ in range(2 * n):
        vector = [
            diagonal[j] * v + (vector[j - 1] if j else 0)
            + (coupling[j + 1] * vector[j + 1] if j + 1 < m else 0)
            for j, v in enumerate(vector)
        ]
        sums.append(vector[0])

    # The Lobatto witness is D^2 / (1-x^2). Divide from the constant term.
    witness = [Q(0)] * (2 * n + 1)
    for i, x in enumerate(nodes):
        for j, y in enumerate(nodes[:len(witness) - i]):
            witness[i + j] += x * y
    if lobatto:
        for i in range(2, len(witness)):
            witness[i] += witness[i - 2]

    return {
        "kind": "quadrature", "id": f"{rule}-{n}", "rule": rule, "n": n,
        "node_poly": list(map(str, nodes)), "numerator": list(map(str, numerator)),
        "moments": list(map(str, sums)), "witness": list(map(str, witness)),
        "integral": str(abs(error)), "error": str(error),
        "points": [list(pair) for pair in _POINTS.get((rule, n), ())],
    }


def records():
    """Yield the five probability rules at orders 1 through 10."""
    for rule in RULES:
        for n in ORDERS:
            yield _make(rule, n)


def _moment(rule, k):
    """Integrate directly from the measure, independently of the matrix."""
    if rule in ("gauss", "lobatto"):
        return Q(0) if k % 2 else Q(1, k + 1)
    if rule == "semicircle":
        return Q(0) if k % 2 else Q(comb(k, k // 2), 2**k * (k // 2 + 1))
    grid = range(_LAST + 1)
    if rule == "chebyshev":
        return Q(sum(x**k for x in grid), len(grid))
    masses = [(x + 1) * comb(_LAST - x + 2, 2) for x in grid]
    return Q(sum(w * x**k for x, w in enumerate(masses)), sum(masses))


def _require(condition, message):
    if not condition:
        raise ValueError(message)


def _fraction(value):
    _require(type(value) is str and len(value) <= 200
             and re.fullmatch(r"-?[0-9]+(?:/[1-9][0-9]*)?", value),
             "invalid rational syntax")
    result = Q(value)
    _require(str(result) == value, "noncanonical rational")
    return result


def _vector(values, size):
    _require(type(values) is list and len(values) == size, "incorrect vector shape")
    return list(map(_fraction, values))


def _evaluate(poly, x):
    value = Q(0)
    for coefficient in reversed(poly):
        value = value * x + coefficient
    return value


def _remainder(dividend, divisor):
    work = list(dividend)
    while len(work) >= len(divisor):
        scale = work[-1] / divisor[-1]
        offset = len(work) - len(divisor)
        work.pop()
        for j in range(len(divisor) - 1):
            work[offset + j] -= scale * divisor[j]
    while work and not work[-1]:
        work.pop()
    return work


def _check_roots(nodes, numerator, rule):
    """Prove simple real poles and strictly positive residues.

    Each signed remainder has degree one less and positive leading term.
    Its signs at the two boundaries agree with its signs at infinity.
    At a root of any intermediate member its neighbors have opposite
    signs, so successive members strictly interlace by induction.
    Consequently A and D' have the same sign at each root of D.
    """
    left, right = (0, _LAST) if rule in ("chebyshev", "hahn") else (-1, 1)
    a, b = nodes, numerator
    if rule == "lobatto":
        _require(_evaluate(a, left) == _evaluate(a, right) == 0, "missing endpoints")
    else:
        _require(_evaluate(a, left) * (-1)**(len(a) - 1) > 0
                 and _evaluate(a, right) > 0, "pole outside support")
    while True:
        _require(len(b) == len(a) - 1 and b[-1] > 0, "invalid interlacing chain")
        _require(_evaluate(b, left) * (-1)**(len(b) - 1) > 0
                 and _evaluate(b, right) > 0, "invalid boundary signs")
        if len(b) == 1:
            break
        a, b = b, [-c for c in _remainder(a, b)]


def verify(record):
    """Check a complete certificate. Raise ValueError on any discrepancy."""
    fields = {"kind", "id", "n", "rule", "node_poly", "numerator", "moments",
              "witness", "integral", "error", "points"}
    _require(type(record) is dict and set(record) == fields, "quadrature fields")
    rule, n = record["rule"], record["n"]
    _require(type(rule) is str and rule in RULES
             and type(n) is int and n in ORDERS, "unknown rule or order")
    _require(record["kind"] == "quadrature" and record["id"] == f"{rule}-{n}",
             "incorrect quadrature identity")
    lobatto = rule == "lobatto"
    m = n + int(lobatto)
    nodes = _vector(record["node_poly"], m + 1)
    numerator = _vector(record["numerator"], m)
    moments = _vector(record["moments"], 2 * n + 1)
    witness = _vector(record["witness"], 2 * n + 1)
    integral, error = _fraction(record["integral"]), _fraction(record["error"])
    _require(nodes[-1] == numerator[-1] == 1, "expected monic polynomials")

    # Coefficient of z^(m-1-k) in D(z) * sum_j moments[j] / z^(j+1).
    actual = [_moment(rule, k) for k in range(2 * n + 1)]
    for k in range(2 * n + 1):
        coefficient = sum(nodes[m - i] * moments[k - i] for i in range(min(k, m) + 1))
        _require(coefficient == (numerator[m - 1 - k] if k < m else 0),
                 "inconsistent quadrature moment")
    _require(actual[:-1] == moments[:-1], "failure before degree 2n")
    _require(actual[-1] - moments[-1] == error != 0, "degree-2n error mismatch")

    _check_roots(nodes, numerator, rule)

    # Vanishing at all nodes and the signed leading coefficient identify
    # the degree-2n obstruction. Check its full factorization as well.
    _require(not _remainder(witness, nodes), "witness fails to vanish")
    product = witness + [Q(0), Q(0)] if lobatto else witness
    if lobatto:
        for k, value in enumerate(witness):
            product[k + 2] -= value
    for k, coefficient in enumerate(product):
        square = sum(nodes[i] * nodes[k - i] for i in range(max(0, k - m), min(k, m) + 1))
        _require(coefficient == square, "incorrect witness factorization")
    _require(sum(c * x for c, x in zip(witness, moments)) == 0, "nonzero rule sum")
    _require(sum(c * x for c, x in zip(witness, actual)) == integral == abs(error) > 0,
             "witness integral mismatch")

    points = record["points"]
    _require(type(points) is list and len(points) == (m if (rule, n) in _POINTS else 0),
             "incorrect rational point count")
    derivative = [j * nodes[j] for j in range(1, m + 1)]
    previous = None
    for pair in points:
        x, weight = _vector(pair, 2)
        _require(previous is None or x > previous, "unordered points")
        _require(_evaluate(nodes, x) == 0 and weight > 0
                 and weight * _evaluate(derivative, x) == _evaluate(numerator, x),
                 "false rational point or weight")
        previous = x


def quadrature_sum(record, coefficients):
    """Evaluate the certified rule on an ascending int or Fraction series."""
    verify(record)
    values = list(coefficients)
    if any(type(c) not in (int, Q) for c in values):
        raise TypeError("expected integer or rational coefficients")
    remainder = _remainder(values, list(map(Q, record["node_poly"])))
    return sum((c * Q(x) for c, x in zip(remainder, record["moments"])), Q(0))
