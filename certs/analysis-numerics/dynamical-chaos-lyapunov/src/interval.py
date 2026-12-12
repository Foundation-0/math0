"""Exact interval-map certificates. Polynomial coefficients run from low to high."""

from fractions import Fraction
from itertools import zip_longest
from math import isqrt


def _require(condition, message):
    if not condition:
        raise ValueError(message)


def _unit(x):
    _require(type(x) in (int, Fraction) and 0 <= x <= 1, "expected rational in [0,1]")


def logistic(r, x):
    _unit(x)
    _require(type(r) in (int, Fraction) and 0 <= r <= 4, "expected rational in [0,4]")
    return r * x * (1 - x)


def tent(x):
    _unit(x)
    return min(2 * x, 2 - 2 * x)


def doubling(x):
    _unit(x)
    _require(x < 1, "expected half-open doubling domain")
    return (2 * x) % 1


def _rational(p, q):
    _require(q > 0, "nonpositive denominator")
    x = Fraction(p, q)
    _require(x.denominator == q, "unreduced fraction")
    return x


def _verify_logistic(a, b, k, p, s, q, m, d):
    _require(1 <= a <= 160 and 1 <= b <= 160 and a <= 4 * b, "bad parameter")
    _require(0 <= p <= s <= q <= 160, "bad cycle points")
    _require(abs(m) <= 10000 and 1 <= d <= 10000, "bad multiplier bounds")
    r, x, y, mu = (_rational(a, b), _rational(p, q), _rational(s, q), _rational(m, d))
    _require(logistic(r, x) == y and logistic(r, y) == x, "orbit does not close")
    derivative = r * (1 - 2 * x)
    if k == 1:
        _require(x == y and x in (0, 1 - 1 / r), "false fixed point")
        _require(mu == derivative, "false fixed point multiplier")
    else:
        _require(k == 2 and x < y and r > 3, "false primitive two-cycle")
        _require(x + y == (r + 1) / r and x * y == (r + 1) / r**2, "false roots")
        _require(mu == derivative * r * (1 - 2 * y) == 4 + 2 * r - r**2,
                 "false two-cycle multiplier")


def _sub(p, q):
    return tuple(a - b for a, b in zip_longest(p, q, fillvalue=0))


def _scale(c, p):
    return tuple(c * a for a in p)


def _mul(p, q):
    product = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            product[i + j] += a * b
    return tuple(product)


def _logistic_poly(r, p):
    return _scale(r, _mul(p, _sub((1,), p)))


def _check_cycle_identity():
    """Check the factorization for all r by interpolation in the parameter.

    Every coefficient in x on either side has degree at most three in r.
    Equality at four distinct parameters proves the polynomial identity.
    """
    x = (0, 1)
    for r in range(1, 5):
        f = _logistic_poly(r, x)
        quadratic = (r + 1, -r * (r + 1), r**2)
        _require(_sub(_logistic_poly(r, f), x) == _mul(_sub(f, x), quadratic),
                 "period-two factorization failed")
        c, b, a = quadratic
        # Cancel the common r² from the discriminant.
        _require((b // r)**2 - 4 * c == (r + 1) * (r - 3), "bad discriminant")
        # Vieta's formulas give the derivative product for the two roots.
        _require(a + 2 * b + 4 * c == 4 + 2 * r - r**2, "bad cycle multiplier")


def _verify_threshold(j, lo, hi, den):
    _require(j in (1, 2, 3) and den == 10**6 and 0 < lo < hi < 4 * den,
             "bad threshold domain")
    _require(hi - lo == (1 if j == 3 else 2), "bracket too wide or too narrow")
    left, right = Fraction(lo, den), Fraction(hi, den)
    _check_cycle_identity()
    if j == 1:
        # At r = 1 the fixed points coincide. Below 1 the nonzero one is negative.
        _require(left < 1 < right and 2 - left > 1 > 2 - right, "bad exchange")
        m_left, m_right = left, right
    elif j == 2:
        _require(left < 3 < right, "bad first flip")
        m_left, m_right = 2 - left, 2 - right
    else:
        _require(3 < left and (left - 1)**2 < 6 < (right - 1)**2, "bad second flip")
        m_left, m_right = 4 + 2 * left - left**2, 4 + 2 * right - right**2
    _require(abs(m_left) < 1 < abs(m_right), "no loss of stability")


def _verify_orbit(kind, p, q, k, m):
    _require(0 <= p < q <= 65535 and 1 <= k <= 16, "bad orbit bounds")
    start = _rational(p, q)
    x, product = start, 1
    for step in range(1, k + 1):
        if kind == "tent":
            _require(2 * x != 1, "tent slope undefined at the peak")
            product *= 2 if 2 * x < 1 else -2
            x = tent(x)
        else:
            product *= 2
            x = doubling(x)
        if step < k and k % step == 0:
            _require(x != start, "return at a proper divisor")
    _require(x == start, "orbit does not close")
    _require(m == product, "wrong signed multiplier")


def _verify_critical(a, b, c, d, e, f):
    x, y, z = _rational(a, b), _rational(c, d), _rational(e, f)
    _require(2 * x == 1 and tent(x) == y and tent(y) == z == tent(z),
             "false tent critical orbit")


def _chebyshev(n):
    """Compute T_n(1 - 2x) by the three-term recurrence."""
    previous, current = (1,), (1, -2)
    for _ in range(1, n):
        previous, current = current, _sub(_mul((2, -4), current), previous)
    return current


def _verify_chebyshev(n, *coefficients):
    _require(n in (1, 2, 4, 8, 16) and len(coefficients) == n + 1, "bad degree")
    p = (0, 1)
    for _ in range(n.bit_length() - 1):
        p = _logistic_poly(4, p)
    _require(coefficients == _chebyshev(n) == _sub((1,), _scale(2, p)),
             "Chebyshev and logistic coefficients disagree")


def _verify_fold(j, slope, intercept):
    """Prove g(D(u)) = T(g(u)) on a dyadic quarter for g(u) = T(u)."""
    _require(0 <= j < 4, "invalid fold branch")
    # Both compositions are affine inside each quarter. The left endpoint
    # also checks branch assignment at the discontinuity of the doubling map.
    for u in (Fraction(j, 4), Fraction(2*j + 1, 8)):
        _require(tent(doubling(u)) == slope * u + intercept == tent(tent(u)),
                 "wrong folded shift")


_LENGTHS = {"logistic": 8, "threshold": 4, "tent": 4, "doubling": 4, "critical": 6,
            "fold": 3}
KINDS = frozenset(_LENGTHS) | {"chebyshev"}


def verify(row):
    """Validate a single certificate, raising ValueError on any false claim."""
    _require(isinstance(row, tuple) and len(row) >= 2, "bad row")
    kind, *values = row
    _require(type(kind) is str and kind in KINDS, "unknown interval map record")
    _require(all(type(v) is int for v in values), "noninteger field")
    if kind == "chebyshev":
        _verify_chebyshev(*values)
        return
    _require(len(values) == _LENGTHS[kind], "wrong field count")
    if kind == "logistic":
        _verify_logistic(*values)
    elif kind == "threshold":
        _verify_threshold(*values)
    elif kind == "fold":
        _verify_fold(*values)
    elif kind == "critical":
        _verify_critical(*values)
    else:
        _verify_orbit(kind, *values)


def records():
    """Generate the finite collection of exact interval certificates."""
    for a, b in ((1, 2), (1, 1), (3, 2), (2, 1), (5, 2), (3, 1), (7, 2), (4, 1)):
        yield ("logistic", a, b, 1, 0, 0, 1, a, b)
        if a > b:
            yield ("logistic", a, b, 1, a - b, a - b, a, 2 * b - a, b)
    # r = 1 + t + 1/t makes the discriminant a square for rational t = u/v.
    for u, v in ((4, 3), (3, 2), (5, 3), (2, 1), (9, 4), (5, 2)):
        q = u**2 + u * v + v**2
        r = Fraction(q, u * v)
        m = 4 + 2 * r - r**2
        yield ("logistic", q, u * v, 2, v * (u + v), u * (u + v), q,
               m.numerator, m.denominator)
    den = 10**6
    for j, root in ((1, den), (2, 3 * den)):
        yield ("threshold", j, root - 1, root + 1, den)
    lower = den + isqrt(6 * den**2)
    yield ("threshold", 3, lower, lower + 1, den)
    for k in range(1, 9):
        if k >= 3:
            yield ("tent", 2, 2**k - 1, k, 2**k)
        yield ("tent", 2, 2**k + 1, k, -(2**k))
    for k in range(1, 17):
        yield ("doubling", int(k > 1), 2**k - 1, k, 2**k)
    for q, k in ((5, 4), (9, 6), (11, 10), (13, 12)):
        yield ("doubling", 1, q, k, 2**k)
    yield ("critical", 1, 2, 1, 1, 0, 1)
    for n in (1, 2, 4, 8, 16):
        yield ("chebyshev", n, *_chebyshev(n))
    for j, (slope, intercept) in enumerate(((4, 0), (-4, 2), (4, -2), (-4, 4))):
        yield ("fold", j, slope, intercept)
