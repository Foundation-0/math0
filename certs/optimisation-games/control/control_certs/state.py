"""Exact state-space tests and verification of rational feedback witnesses.

Matrices are nonempty rectangular sequences of rows of ints or Fractions.
Vectors, spectra and polynomials are flat sequences. Polynomials start at
the constant term. All gains use u = -Kx. Invalid witnesses raise ValueError.
"""

from collections.abc import Sequence
from fractions import Fraction
from typing import Protocol

Scalar = int | Fraction
Vector = Sequence[Scalar]
Rows = Sequence[Vector]
Matrix = tuple[tuple[Fraction, ...], ...]
_ZERO = Fraction(0)
_ONE = Fraction(1)


def _require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def _q(x: Scalar) -> Fraction:
    _require(type(x) in (int, Fraction), "expected an integer or exact fraction")
    return Fraction(x)


def _vector(v: Vector, length: int) -> tuple[Fraction, ...]:
    _require(len(v) == length, "incorrect vector length")
    return tuple(_q(x) for x in v)


def _matrix(rows: Rows) -> Matrix:
    _require(len(rows) > 0 and len(rows[0]) > 0, "empty matrix")
    return tuple(_vector(row, len(rows[0])) for row in rows)


def _square(rows: Rows) -> Matrix:
    a = _matrix(rows)
    _require(len(a) == len(a[0]), "expected a square matrix")
    return a


def _plant(A: Rows, B: Rows) -> tuple[Matrix, Matrix]:
    a, b = _square(A), _matrix(B)
    _require(len(a) == len(b), "B needs one row per state")
    return a, b


def _output(C: Rows, n: int) -> Matrix:
    c = _matrix(C)
    _require(len(c[0]) == n, "C needs one column per state")
    return c


def _eye(n: int) -> Matrix:
    return tuple(tuple(_ONE if i == j else _ZERO for j in range(n)) for i in range(n))


def _transpose(a: Matrix) -> Matrix:
    return tuple(zip(*a, strict=True))


def _add(a: Matrix, b: Matrix) -> Matrix:
    return tuple(tuple(x + y for x, y in zip(row, other, strict=True))
                 for row, other in zip(a, b, strict=True))


def _scale(k: Fraction, a: Matrix) -> Matrix:
    return tuple(tuple(k * x for x in row) for row in a)


def _sub(a: Matrix, b: Matrix) -> Matrix:
    return _add(a, _scale(-_ONE, b))


def _mul(a: Matrix, b: Matrix) -> Matrix:
    cols = _transpose(b)
    return tuple(tuple(sum((x * y for x, y in zip(row, col, strict=True)), _ZERO)
                       for col in cols) for row in a)


def _join(a: Matrix, b: Matrix) -> Matrix:
    return tuple(x + y for x, y in zip(a, b, strict=True))


def _eliminate(a: Matrix, columns: int) -> tuple[int, Matrix]:
    """Gauss-Jordan elimination with pivot search confined to the left block."""
    rows = list(a)
    r = 0
    for j in range(columns):
        if r == len(rows):
            break
        pivot = next((i for i in range(r, len(rows)) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[r], rows[pivot] = rows[pivot], rows[r]
        rows[r] = tuple(t / rows[r][j] for t in rows[r])
        for i, row in enumerate(rows):
            if i != r and row[j]:
                rows[i] = tuple(t - row[j] * u for t, u in zip(row, rows[r], strict=True))
        r += 1
    return r, tuple(rows)


def _solve(a: Matrix, b: Matrix) -> Matrix:
    n = len(a)
    rank, reduced = _eliminate(_join(a, b), n)
    _require(rank == n, "singular system")
    return tuple(row[n:] for row in reduced)


def _charpoly(a: Matrix) -> tuple[Fraction, ...]:
    """Faddeev-LeVerrier trace recurrence for det(x I - A)."""
    n = len(a)
    eye = _eye(n)
    aux = eye
    coeffs = [_ONE]
    for k in range(1, n + 1):
        product = _mul(a, aux)
        ck = -sum(product[i][i] for i in range(n)) / k
        coeffs.append(ck)
        aux = _add(product, _scale(ck, eye))
    return tuple(reversed(coeffs))


def _controllability(a: Matrix, b: Matrix) -> Matrix:
    block = result = b
    for _ in range(1, len(a)):
        block = _mul(a, block)
        result = _join(result, block)
    return result


def kalman(A: Rows, B: Rows, C: Rows) -> tuple[int, int]:
    """Return the controllability and observability ranks by elimination."""
    a, b = _plant(A, B)
    c = _output(C, len(a))
    control = _controllability(a, b)
    observe = _controllability(_transpose(a), _transpose(c))
    return _eliminate(control, len(control[0]))[0], _eliminate(observe, len(observe[0]))[0]


def _gram_rank(a: Matrix) -> int:
    # Over the reals ker(M M^T) = ker(M^T). A symmetric Gram matrix is
    # diagonalizable, so the order of vanishing at zero is its nullity.
    poly = _charpoly(_mul(a, _transpose(a)))
    return len(a) - next(k for k, ck in enumerate(poly) if ck)


def pbh(A: Rows, B: Rows, C: Rows, spectrum: Vector) -> tuple[tuple[int, int], ...]:
    """Compute both PBH ranks per eigenvalue, requiring a complete rational split.

    Include every eigenvalue with its algebraic multiplicity. The proof of
    completeness is equality of monic polynomials, including repeated roots.
    """
    a, b = _plant(A, B)
    n = len(a)
    ct = _transpose(_output(C, n))
    roots = _vector(spectrum, n)
    coeffs = (_ONE,)
    for root in roots:
        coeffs = tuple(x - root * y for x, y in zip(
            (_ZERO,) + coeffs, coeffs + (_ZERO,), strict=True))
    _require(coeffs == _charpoly(a), "spectrum does not factor the characteristic polynomial")
    ranks = []
    for root in roots:
        pencil = _sub(_scale(root, _eye(n)), a)
        ranks.append((_gram_rank(_join(pencil, b)), _gram_rank(_join(_transpose(pencil), ct))))
    return tuple(ranks)


def obstruction(A: Rows, B: Rows, lam: Scalar, v: Vector) -> None:
    """Prove that a real mode with lambda >= 0 survives all state feedback."""
    a, b = _plant(A, B)
    root = _q(lam)
    row = (_vector(v, len(a)),)
    _require(root >= 0 and any(row[0]), "need a nonzero witness at a nonnegative mode")
    _require(_mul(row, a) == _scale(root, row), "left eigenvector identity failed")
    _require(not any(_mul(row, b)[0]), "left eigenvector sees the input")


def ackermann(A: Rows, B: Rows, target: Vector) -> tuple[Fraction, ...]:
    """Return the SISO gain and verify det(x I - (A - BK)) equals target."""
    a, b = _plant(A, B)
    n = len(a)
    _require(len(b[0]) == 1, "Ackermann placement requires a single input")
    coeffs = _vector(target, n + 1)
    _require(coeffs[-1] == 1, "target must be monic")
    eye = _eye(n)
    # Solve for the last row of the inverse controllability matrix.
    row = _transpose(_solve(_transpose(_controllability(a, b)), _transpose((eye[-1],))))
    value = eye
    for ck in reversed(coeffs[:-1]):
        value = _add(_mul(a, value), _scale(ck, eye))
    gain = _mul(row, value)
    _require(_charpoly(_sub(a, _mul(b, gain))) == coeffs, "pole placement failed")
    return gain[0]


def ldl_pivots(M: Rows) -> tuple[Fraction, ...]:
    """Prove strict positive definiteness and return D from unit-lower LDL^T."""
    a = _square(M)
    _require(a == _transpose(a), "matrix must be symmetric")
    pivots = []
    while a:
        d = a[0][0]
        _require(d > 0, "nonpositive LDL pivot")
        pivots.append(d)
        # Remove the first row and column by symmetric Schur complementation.
        a = tuple(tuple(x - (row[0] / d) * y for x, y in zip(row[1:], a[0][1:], strict=True))
                  for row in a[1:])
    return tuple(pivots)


def _positive(M: Rows, n: int) -> Matrix:
    _require(len(M) == n, "wrong dimension for a positive definite matrix")
    a = _square(M)
    ldl_pivots(a)
    return a


def _lqr(A: Rows, B: Rows, Q: Rows, R: Rows, P: Rows, discrete: bool) -> Matrix:
    a, b = _plant(A, B)
    n, m = len(a), len(b[0])
    q, r, p = _positive(Q, n), _positive(R, m), _positive(P, n)
    bt_p = _mul(_transpose(b), p)
    if discrete:
        gain = _solve(_add(r, _mul(bt_p, b)), _mul(bt_p, a))
    else:
        gain = _solve(r, bt_p)
    # With this gain the Riccati equation is precisely a closed-loop
    # Lyapunov identity. Its strictly positive cost proves stability too.
    closed = _sub(a, _mul(b, gain))
    cost = _add(q, _mul(_transpose(gain), _mul(r, gain)))
    ldl_pivots(cost)
    pc = _mul(p, closed)
    if discrete:
        decrease = _sub(p, _mul(_transpose(closed), pc))
    else:
        decrease = _scale(-_ONE, _add(_transpose(pc), pc))
    _require(decrease == cost, "Riccati equation failed")
    return gain


def care(A: Rows, B: Rows, Q: Rows, R: Rows, P: Rows) -> Matrix:
    """Verify a continuous-time LQR solution with Q,R,P positive definite."""
    return _lqr(A, B, Q, R, P, False)


def dare(A: Rows, B: Rows, Q: Rows, R: Rows, P: Rows) -> Matrix:
    """Verify a discrete-time LQR solution with Q,R,P positive definite."""
    return _lqr(A, B, Q, R, P, True)


def brl(A: Rows, B: Rows, C: Rows, P: Rows, gamma: Scalar) -> tuple[Fraction, ...]:
    """Verify the strict continuous bounded-real inequality for D = 0.

    Return the LDL pivots of -(A^T P + P A + C^T C + P B B^T P / gamma^2).
    """
    a, b = _plant(A, B)
    n = len(a)
    c, p = _output(C, n), _positive(P, n)
    g = _q(gamma)
    _require(g > 0, "gamma must be positive")
    pa, pb = _mul(p, a), _mul(p, b)
    residual = _add(_add(pa, _transpose(pa)), _mul(_transpose(c), c))
    residual = _add(residual, _scale(_ONE / (g * g), _mul(pb, _transpose(pb))))
    return ldl_pivots(_scale(-_ONE, residual))


class _Reader(Protocol):
    def q(self) -> Fraction: ...
    def integer(self, lo: int, hi: int) -> int: ...


def verify_state(tag: str, reader: _Reader) -> bool:
    """Verify a state record. Return False only for a tag outside this module."""
    if tag not in ("SYS", "OBSTRUCT", "PLACE", "CARE", "DARE", "BRL"):
        return False

    def vector(k: int) -> tuple[Fraction, ...]:
        return tuple(reader.q() for _ in range(k))

    def matrix(rows: int, cols: int) -> Matrix:
        return tuple(vector(cols) for _ in range(rows))

    n = reader.integer(1, 5)
    m = 1 if tag == "PLACE" else reader.integer(1, 5)
    outputs = reader.integer(1, 5) if tag in ("SYS", "BRL") else 0
    a, b = matrix(n, n), matrix(n, m)
    if tag == "SYS":
        c, roots = matrix(outputs, n), vector(n)
        ranks = kalman(a, b, c)
        _require(ranks == (reader.integer(0, n), reader.integer(0, n)), "Kalman ranks disagree")
        pairs = pbh(a, b, c, roots)
        for pair in pairs:
            _require(pair == (reader.integer(0, n), reader.integer(0, n)), "PBH ranks disagree")
        for j in (0, 1):
            _require((ranks[j] == n) == all(pair[j] == n for pair in pairs),
                     "PBH and Kalman tests disagree")
    elif tag == "OBSTRUCT":
        obstruction(a, b, reader.q(), vector(n))
    elif tag == "PLACE":
        _require(ackermann(a, b, vector(n + 1)) == vector(n), "Ackermann gain disagrees")
    elif tag in ("CARE", "DARE"):
        q, r, p = matrix(n, n), matrix(m, m), matrix(n, n)
        solve = care if tag == "CARE" else dare
        _require(solve(a, b, q, r, p) == matrix(m, n), "LQR gain disagrees")
        _require(ldl_pivots(p) == vector(n), "P pivots disagree")
    else:
        c, gamma, p = matrix(outputs, n), reader.q(), matrix(n, n)
        residual = brl(a, b, c, p, gamma)
        _require(ldl_pivots(p) == vector(n), "P pivots disagree")
        _require(residual == vector(n), "bounded-real residual pivots disagree")
    return True
