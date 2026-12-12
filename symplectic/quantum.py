"""Uncertainty and partial transpose with Gaussian rationals (real, imaginary).

This oracle builds the commutator term directly from the mode indices. Its
only arithmetic dependency is the standard rational number type.
"""

from fractions import Fraction as Q


_ZERO = (Q(0), Q(0))
_ONE = (Q(1), Q(0))


def _real(x):
    if type(x) is int or isinstance(x, Q):
        return Q(x)
    raise TypeError("expected an integer or Fraction")


def _pair(entry):
    x, y = entry
    return _real(x), _real(y)


def _mul(a, b):
    x, y = a
    u, v = b
    return x * u - y * v, x * v + y * u


def _conj(a):
    return a[0], -a[1]


def _covariance(v):
    v = tuple(tuple(map(_real, row)) for row in v)
    size = len(v)
    if not size or size % 2 or any(len(row) != size for row in v):
        raise ValueError("expected a square matrix of positive even dimension")
    for i in range(size):
        for j in range(i):
            if v[i][j] != v[j][i]:
                raise ValueError("expected a symmetric covariance")
    return v


def tmsv(a, b):
    """Two-mode squeezed vacuum parameterized by tanh(r) = b/a, |b| < a."""
    a, b = _real(a), _real(b)
    if abs(b) >= a:
        raise ValueError("expected a > |b|")
    d = 2 * (a * a - b * b)
    c, s = (a * a + b * b) / d, 2 * a * b / d
    z = Q(0)
    return ((c, s, z, z), (s, c, z, z), (z, z, c, -s), (z, z, -s, c))


def partial_transpose(v):
    """Reflect p_2 for a two-mode covariance in (q_1,q_2,p_1,p_2) order."""
    v = _covariance(v)
    if len(v) != 4:
        raise ValueError("expected two modes")
    return tuple(tuple(-x if (i == 3) != (j == 3) else x for j, x in enumerate(row))
                 for i, row in enumerate(v))


def uncertainty(v):
    """Return V + i Omega / 2 in units with hbar = 1."""
    v = _covariance(v)
    n = len(v) // 2
    return tuple(tuple((x, Q(1 if j - i == n else -1 if i - j == n else 0, 2))
                       for j, x in enumerate(row)) for i, row in enumerate(v))


def hermitian_ldl(h):
    """Return unit lower L and real D for H = L diag(D) L* if H is PSD.

    A zero diagonal in a PSD Schur complement forces its entire column
    to vanish, by nonnegativity of the two-by-two principal minors.
    """
    a = [list(map(_pair, row)) for row in h]
    size = len(a)
    if not size or any(len(row) != size for row in a):
        raise ValueError("expected a nonempty square matrix")
    for i in range(size):
        for j in range(i + 1):
            if a[i][j] != _conj(a[j][i]):
                raise ValueError("expected a Hermitian matrix")

    lower = [[_ZERO] * size for _ in range(size)]
    diagonal = []
    for k in range(size):
        lower[k][k] = _ONE
        d, imaginary = a[k][k]
        if imaginary:
            raise ArithmeticError("nonreal Hermitian pivot")
        if d < 0:
            raise ValueError("negative Hermitian pivot")
        diagonal.append(d)
        if d == 0:
            if any(a[i][k] != _ZERO for i in range(k + 1, size)):
                raise ValueError("nonzero column at a zero pivot")
            continue

        for i in range(k + 1, size):
            x, y = a[i][k]
            lower[i][k] = x / d, y / d
            # Only the lower triangle of the Schur complement is needed.
            for j in range(k + 1, i + 1):
                re, im = _mul(lower[i][k], _conj(a[j][k]))
                u, v = a[i][j]
                a[i][j] = u - re, v - im
    return tuple(map(tuple, lower)), tuple(diagonal)


def physical(v):
    """Decide the Hermitian PSD condition without spectral data."""
    try:
        hermitian_ldl(uncertainty(v))
    except ValueError:
        return False
    return True


def witness(v, w):
    """Evaluate w* (V + i Omega / 2) w exactly for a Gaussian rational vector."""
    h = uncertainty(v)
    w = tuple(map(_pair, w))
    if len(w) != len(h):
        raise ValueError("witness dimension does not match covariance")
    re = im = Q(0)
    for left, row in zip(w, h):
        for hij, right in zip(row, w):
            x, y = _mul(_conj(left), _mul(hij, right))
            re += x
            im += y
    if im:
        raise ArithmeticError("nonreal Hermitian quadratic form")
    return re


def negative_witness(v):
    """Find a rational negative direction or raise ValueError if PSD.

    Realify H and lift a negative direction through each Schur complement.
    At a zero pivot a nonzero off-diagonal suffices for a two-entry witness.
    """
    h = uncertainty(v)
    n = len(h)
    real = [tuple(x for x, _ in row) for row in h]
    imag = [tuple(y for _, y in row) for row in h]
    form = [x + tuple(-t for t in y) for x, y in zip(real, imag)]
    form += [y + x for x, y in zip(real, imag)]

    def find(a):
        if not a:
            raise ValueError("positive semidefinite")
        size, pivot, u = len(a), a[0][0], a[0][1:]
        if pivot < 0:
            return [Q(1)] + [Q(0)] * (size-1)
        if pivot == 0:
            for j, b in enumerate(u, 1):
                if b:
                    x = [Q(0)] * size
                    x[0], x[j] = -(abs(a[j][j])+1)/(2*b), Q(1)
                    return x
            return [Q(0)] + find([row[1:] for row in a[1:]])
        reduced = [[vij - c*d/pivot for vij, d in zip(row[1:], u)]
                   for row, c in zip(a[1:], u)]
        x = find(reduced)
        return [-sum(c*d for c, d in zip(u, x))/pivot] + x

    direction = find(form)
    w = tuple(zip(direction[:n], direction[n:]))
    if witness(v, w) >= 0:
        raise ArithmeticError("failed to lift a negative direction")
    return w
