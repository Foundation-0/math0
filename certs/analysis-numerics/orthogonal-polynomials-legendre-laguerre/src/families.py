"""Exact polynomial certificates. Each coefficient vector starts at x^0."""

from fractions import Fraction as Q
from itertools import zip_longest
from math import comb, factorial, prod


# The two construction paths deliberately share no polynomial operations.
def _recurrence(family, top):
    first = {"P": (0, 1), "H": (0, 2), "He": (0, 1), "L": (1, -1)}
    polynomials = [(1,), first[family]]
    for n in range(1, top):
        u = polynomials[-1] + (0,)
        v = polynomials[-2] + (0, 0)
        xu = (0,) + polynomials[-1]
        if family == "P":
            row = tuple(Q((2*n+1)*x - n*y, n+1) for x, y in zip(xu, v))
        elif family == "H":
            row = tuple(2*x - 2*n*y for x, y in zip(xu, v))
        elif family == "He":
            row = tuple(x - n*y for x, y in zip(xu, v))
        else:
            row = tuple(Q((2*n+1)*z - x - n*y, n+1) for z, x, y in zip(u, xu, v))
        polynomials.append(row)
    return polynomials


def _rodrigues(family, n):
    if family == "P":
        # Choose j factors x^2, then differentiate x^(2j) exactly n times.
        result = [0] * (n+1)
        for j in range((n+1)//2, n+1):
            power = 2*j - n
            a = (-1)**(n-j) * comb(n, j) * factorial(2*j)
            result[power] = Q(a, 2**n * factorial(n) * factorial(power))
        return tuple(result)
    if family == "L":
        return tuple(Q((-1)**k * comb(n, k), factorial(k)) for k in range(n+1))

    # Conjugating -d/dx by the Gaussian density gives scale*x - d/dx.
    scale = {"H": 2, "He": 1}[family]
    terms = {0: 1}
    for _ in range(n):
        out = {}
        for k, a in terms.items():
            out[k+1] = out.get(k+1, 0) + scale*a
            if k:
                out[k-1] = out.get(k-1, 0) - k*a
        terms = out
    return tuple(terms.get(k, 0) for k in range(n+1))


class Residual(ArithmeticError):
    """A failed algebraic identity or sign test."""


def _require(condition, label):
    if not condition:
        raise Residual(label)


def _value(p, x):
    total = 0
    for c in reversed(p):
        total = total*x + c
    return total


def _derivative(p):
    return tuple(i*p[i] for i in range(1, len(p)))


def _product(p, q):
    result = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                if b:
                    result[i+j] += a*b
    return tuple(result)


def _combine(p, q, scale=1):
    return tuple(a + scale*b for a, b in zip_longest(p, q, fillvalue=0))


def _scaled(p, scale):
    return tuple(scale*a for a in p)


def _polynomial(family, n, p, reference):
    _require(len(p) == n+1 and p[-1] != 0 and p == reference, "coefficients")
    if family in ("H", "He"):
        _require(all(type(a) is int for a in p + reference), "integrality")
    if family == "P":
        _require((_value(p, 1), _value(p, -1), _value(_derivative(p), 1))
                 == (1, (-1)**n, Q(n*(n+1), 2)), "endpoints")

    # Collect each power in the differential equation.
    a = p + (0, 0)
    for k in range(n+1):
        if family == "L":
            residual = (k+1)**2*a[k+1] + (n-k)*a[k]
        else:
            eigen = {"P": n*(n+1)-k*(k+1), "H": 2*(n-k), "He": n-k}[family]
            residual = (k+2)*(k+1)*a[k+2] + eigen*a[k]
        _require(residual == 0, "differential equation")
    return {"family": family, "n": n, "coefficients": list(map(str, p))}


def _moment(family, k):
    if family == "P":
        return Q(1 + (-1)**k, k+1)
    if family == "L":
        return factorial(k)
    if k % 2:
        return 0
    odd_product = prod(range(1, k, 2))
    return Q(odd_product, 2**(k//2)) if family == "H" else odd_product


def _gram(family, basis, moments):
    rows = []
    for n, p in enumerate(basis):
        norm = {"P": Q(2, 2*n+1), "H": 2**n * factorial(n),
                "He": factorial(n), "L": 1}[family]
        row = []
        for m, q in enumerate(basis):
            value = sum(c*moments[k] for k, c in enumerate(_product(p, q)) if c)
            _require(value == (norm if m == n else 0), "Gram matrix")
            row.append(str(value))
        rows.append({"family": family, "n": n, "inner_products": row})
    return rows


_GRID = tuple(Q(j, 8) for j in range(-10, 11))


def _cd(n, p, q, kernel):
    # p=P_n, q=P_{n+1}. Pad with zeros to check the full border too.
    scale = Q(n+1, 2)
    u = p + (0,)
    diagonal = [0] * (2*n+1)
    for i in range(n+2):
        for j in range(n+2):
            xk = kernel[i-1][j] if i and j <= n else 0
            yk = kernel[i][j-1] if j and i <= n else 0
            _require(xk - yk == scale*(q[i]*u[j] - u[i]*q[j]), "kernel")
            if i <= n and j <= n:
                diagonal[i+j] += kernel[i][j]
    return diagonal


def _confluent(n, p, q, diagonal):
    wronskian = _combine(_product(_derivative(q), p), _product(_derivative(p), q), -1)
    _require(tuple(diagonal) == _scaled(wronskian, Q(n+1, 2)), "confluent kernel")


def _grid_step(n, u, v, diagonal, grid):
    for i, x in enumerate(_GRID):
        for j, y in enumerate(_GRID):
            grid[i][j] += Q(2*n+1, 2)*u[i]*u[j]
            _require(2*(x-y)*grid[i][j] == (n+1)*(v[i]*u[j] - u[i]*v[j]),
                     "kernel grid")
        _require(grid[i][i] == _value(diagonal, x) >= Q(1, 2), "diagonal grid")


def _kernels(basis):
    # Independently accumulate coefficients and values at each rational pair.
    rows = []
    values = [[_value(p, x) for x in _GRID] for p in basis]
    grid = [[0 for _ in _GRID] for _ in _GRID]
    kernel = []
    _require(basis[0] == (1,), "positive constant summand")
    for n, (p, q) in enumerate(zip(basis, basis[1:])):
        weight = Q(2*n+1, 2)
        for row in kernel:
            row.append(0)
        kernel.append([0] * (n+1))
        for i, a in enumerate(p):
            for j, b in enumerate(p):
                kernel[i][j] += weight*a*b
        diagonal = _cd(n, p, q, kernel)
        _confluent(n, p, q, diagonal)
        _grid_step(n, values[n], values[n+1], diagonal, grid)
        rows.append({"n": n, "kernel": [list(map(str, row)) for row in kernel],
                     "diagonal": list(map(str, diagonal))})
    return rows


def _weights(n):
    # Summation by parts on a_k [(P'_k)^2 - (P'_{k-1})^2].
    a = [Q(1, k*(4*k*k-1)) for k in range(1, n+1)] + [0]
    return [u-v for u, v in zip(a, a[1:])]


def _turan(basis, n, weights):
    prev, p, nxt = basis[n-1:n+2]
    delta = _combine(_product(p, p), _product(prev, nxt), -1)
    factor = (1, 0, -1)
    # The two first-derivative identities underlying the telescoping proof.
    lhs = _product(factor, _derivative(p))
    rhs = _scaled(_combine(prev, (0,) + p, -1), n)
    _require(lhs == rhs, "derivative")
    lhs = _product(factor, _derivative(prev))
    rhs = _scaled(_combine((0,) + prev, p, -1), n)
    _require(lhs == rhs, "preceding derivative")

    # The cofactor is positive everywhere since P'_1 = 1.
    _require(len(weights) == n and min(weights) > 0 and _derivative(basis[1]) == (1,),
             "square weights")
    squares = ()
    for k, weight in enumerate(weights, 1):
        d = _derivative(basis[k])
        squares = _combine(squares, _product(d, d), weight)
    _require(_scaled(delta, Q(n*(n+1), 2*n+1)) == _product(factor, squares),
             "Turan decomposition")
    witnesses = {}
    for x in _GRID:
        value = _value(p, x)**2 - _value(prev, x)*_value(nxt, x)
        _require(value == _value(delta, x), "Turan grid")
        _require(value == 0 if abs(x) == 1 else value*(1-x*x) > 0, "Turan sign")
        witnesses[str(x)] = str(value)
    return {"n": n, "delta": list(map(str, delta)), "square_weights": list(map(str, weights)),
            "values": witnesses}


def certificates():
    """Rebuild and verify every entry before returning JSON-compatible records."""
    families, gram = [], []
    for family, top in (("P", 25), ("H", 18), ("He", 18), ("L", 18)):
        basis = _recurrence(family, top)
        for n, p in enumerate(basis):
            families.append(_polynomial(family, n, p, _rodrigues(family, n)))
        if family == "P":
            kernels = _kernels(basis)
            turan = [_turan(basis, n, _weights(n)) for n in range(1, top)]
            basis = basis[:-1]  # P_25 is the look-ahead for n=24.
        moments = [_moment(family, k) for k in range(2*len(basis)-1)]
        gram.extend(_gram(family, basis, moments))
    return {"families": families, "gram": gram, "kernels": kernels, "turan": turan}


def mutations():
    """Require each injected error to trip its intended production check."""
    killed = 0

    def reject(label, check, *args):
        nonlocal killed
        try:
            check(*args)
        except Residual as error:
            if str(error) != label:
                raise
            killed += 1
            return
        raise RuntimeError(f"undetected corruption in {label}")

    for family, top in (("P", 25), ("H", 18), ("He", 18), ("L", 18)):
        basis = _recurrence(family, top)
        for n, p in enumerate(basis):
            q = _rodrigues(family, n)
            for i in range(n + 1):
                # Perturb every coefficient on each side, including exact zeros.
                left = p[:i] + (p[i] + 1,) + p[i+1:]
                right = q[:i] + (q[i] - 1,) + q[i+1:]
                reject("coefficients", _polynomial, family, n, left, q)
                reject("coefficients", _polynomial, family, n, p, right)
        basis = basis[:7]
        p = basis[6]
        # Shared errors pass the comparison but fail the differential equation.
        bad = _combine(p, (1, 0, -2, 0, 1))
        reject("differential equation", _polynomial, family, 6, bad, bad)
        for k in (9, 12):
            moments = [_moment(family, j) for j in range(13)]
            moments[k] += 1
            reject("Gram matrix", _gram, family, basis, moments)

    basis = _recurrence("P", 7)
    bad = _scaled(basis[6], 2)
    reject("endpoints", _polynomial, "P", 6, bad, bad)
    reject("kernel", _cd, 1, basis[1], basis[2], [[Q(1, 2), 1], [0, Q(3, 2)]])
    diagonal = (Q(1, 2), 0, Q(3, 2))
    reject("confluent kernel", _confluent, 1, basis[1], basis[2], diagonal[::-1])
    for j, label in ((0, "diagonal grid"), (1, "kernel grid")):
        grid = [[Q(1, 2) for _ in _GRID] for _ in _GRID]
        grid[0][j] += 1
        reject(label, _grid_step, 1, _GRID, [_value(basis[2], x) for x in _GRID],
               diagonal, grid)
    reject("Turan decomposition", _turan, basis, 6, _weights(6)[::-1])
    reject("square weights", _turan, basis, 6, _weights(5) + [-1])
    basis[5] = _combine(basis[5], (1,))
    reject("derivative", _turan, basis, 6, _weights(6))
    return killed
