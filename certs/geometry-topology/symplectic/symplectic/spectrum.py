"""Williamson spectra via rational determinants and open-interval Sturm counts.

Polynomials are tuples in descending degree, including all zero coefficients.
"""

from fractions import Fraction as Q

from .matrix import J, _q, add, bareiss, diag, eye, matrix, mul, scale, symplectic, transpose


def _symmetric(v):
    v = matrix(v)
    if v != transpose(v):
        raise ValueError("expected a real symmetric matrix")
    return v


def ldl(v):
    """Return unit lower L and diagonal entries D, requiring strict positivity."""
    v = _symmetric(v)
    n = len(v)
    lower = [list(row) for row in eye(n)]
    d = []
    for j in range(n):
        pivot = v[j][j] - sum(lower[j][k] ** 2 * d[k] for k in range(j))
        if pivot <= 0:
            raise ValueError("covariance or stiffness is not positive definite")
        d.append(pivot)
        for i in range(j + 1, n):
            prior = sum(lower[i][k] * lower[j][k] * d[k] for k in range(j))
            lower[i][j] = (v[i][j] - prior) / pivot
    return matrix(lower), tuple(d)


def _interpolate(nodes, values):
    """Newton interpolation, converting the divided differences to powers."""
    c = list(values)
    for order in range(1, len(c)):
        for i in range(len(c) - 1, order - 1, -1):
            c[i] = (c[i] - c[i - 1]) / (nodes[i] - nodes[i - order])
    p = [c[-1]]
    for i in range(len(c) - 2, -1, -1):
        # p <- (x - nodes[i]) * p + c[i].
        p = [a - nodes[i] * b for a, b in zip(p + [Q(0)], [Q(0)] + p)]
        p[-1] += c[i]
    return tuple(p)


def characteristic(v):
    """Compute det(x I - i J V) by interpolating real Bareiss determinants.

    For H = JV, check det(t I - H) = q(t²) at 2n+1 distinct points.
    This suffices by degree. The desired polynomial equals (-1)^n q(-x²).
    """
    v = _symmetric(v)
    if len(v) % 2:
        raise ValueError("expected an even dimension")
    n = len(v) // 2
    unit, minus_h = eye(2 * n), scale(-1, mul(J(n), v))
    values = [bareiss(minus_h)]
    for t in range(1, n + 1):
        value = bareiss(add(scale(t, unit), minus_h))
        if value != bareiss(add(scale(-t, unit), minus_h)):
            raise ArithmeticError("the characteristic polynomial is not even")
        values.append(value)
    q = _interpolate([t * t for t in range(n + 1)], values)
    if q[0] != 1:
        raise ArithmeticError("the characteristic polynomial is not monic")
    p = [Q(0)] * (2 * n + 1)
    p[::2] = [(-1) ** i * x for i, x in enumerate(q)]
    return tuple(p)


def _trim(p):
    i = 0
    while i < len(p) and p[i] == 0:
        i += 1
    return tuple(p[i:])


def _eval(p, x):
    value = Q(0)
    for coeff in p:
        value = value * x + coeff
    return value


def evaluate(p, x):
    """Horner evaluation of a rational polynomial."""
    return _eval(tuple(map(_q, p)), _q(x))


def _derivative(p):
    return tuple(c * (len(p) - 1 - i) for i, c in enumerate(p[:-1]))


def _sturm(p):
    p = _trim(tuple(map(_q, p)))
    if not p:
        raise ValueError("the zero polynomial has no finite root count")
    chain = [p]
    divisor = _derivative(p)
    while divisor:
        chain.append(divisor)
        while len(p) >= len(divisor):
            c = p[0] / divisor[0]
            p = _trim([a - c * b for a, b in zip(p, divisor)] + list(p[len(divisor):]))
        p, divisor = divisor, tuple(-x for x in p)
    return chain


def _variations(chain, x, direction):
    # The sign at x ± epsilon comes from the first nonzero Taylor term.
    # This works when all chain members vanish at a repeated endpoint.
    previous = changes = 0
    for p in chain:
        value = _eval(p, x)
        orientation = 1
        while value == 0:
            p = _derivative(p)
            orientation *= direction
            value = _eval(p, x)
        sign = orientation if value > 0 else -orientation
        changes += int(previous * sign < 0)
        previous = sign
    return changes


def sturm_count(p, a, b):
    """Count distinct real roots in the open interval (a,b), ignoring endpoints."""
    a, b = _q(a), _q(b)
    if a >= b:
        raise ValueError("expected increasing endpoints")
    chain = _sturm(p)
    return _variations(chain, a, 1) - _variations(chain, b, -1)


def isolate(p, bits=16):
    """Bracket every distinct positive root with open, disjoint dyadic intervals.

    Each interval has width at most 2**(-bits). Move an exact split root
    into the interior so every bracket can be checked by the same open count.
    """
    if type(bits) is not int or bits < 0:
        raise ValueError("bits must be a nonnegative integer")
    chain = _sturm(p)
    p = chain[0]
    if len(p) == 1:
        return ()
    # A strict integer upper bound from Cauchy's root bound.
    upper = Q(2 + max(abs(x / p[0]) for x in p[1:]) // 1)
    width = Q(1, 1 << bits)
    pending = [(Q(0), upper, _variations(chain, Q(0), 1), _variations(chain, upper, -1))]
    brackets = []
    while pending:
        lo, hi, left, right = pending.pop()
        count = left - right
        if count == 0:
            continue
        if count == 1 and hi - lo <= width and _eval(p, lo):
            brackets.append((lo, hi))
            continue
        mid = (lo + hi) / 2
        while _eval(p, mid) == 0:
            mid = (lo + mid) / 2
        center = _variations(chain, mid, 1)
        pending.append((mid, hi, center, right))
        pending.append((lo, mid, left, center))
    return tuple(brackets)


def williamson(v, s, nu):
    """Verify a supplied rational congruence and all positive diagonal entries."""
    v, s, nu = matrix(v), matrix(s), tuple(map(_q, nu))
    if len(v) != 2 * len(nu) or len(s) != len(v) or any(x <= 0 for x in nu):
        return False
    try:
        ldl(v)
        return symplectic(s) and mul(transpose(s), mul(v, s)) == diag(nu + nu)
    except ValueError:
        return False


def physical(v):
    """Spectral physicality for hbar = 1, including a root at exactly 1/2."""
    v = matrix(v)
    if len(v) % 2:
        return False
    try:
        ldl(v)
    except ValueError:
        return False
    return sturm_count(characteristic(v), 0, Q(1, 2)) == 0
