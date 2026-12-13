"""Exact families with known proofs from changes of coordinates.

All formulas are independent of the verifiers. Coordinates x = T z use the
unit upper bidiagonal matrix T, so T^T T has unit LDL pivots in every size.
"""

from fractions import Fraction
from math import comb


def _line(tag, *values):
    return " ".join((tag, *map(str, values)))


def _flat(a):
    return (entry for row in a for entry in row)


def _product(a, b):
    columns = tuple(zip(*b, strict=True))
    return [[sum(x * y for x, y in zip(row, col, strict=True))
             for col in columns] for row in a]


def _scale(c, a):
    return [[c * x for x in row] for row in a]


def plants():
    """Yield 65 certificates covering every state dimension from 1 to 5."""
    for n in range(1, 6):
        indices = range(n)

        def matrix(entry):
            return [[entry(i, j) for j in indices] for i in indices]

        t = matrix(lambda i, j: int(j == i or j == i + 1))
        inv = matrix(lambda i, j: (-1) ** (j - i) if j >= i else 0)
        identity = matrix(lambda i, j: int(i == j))
        p = _product(tuple(zip(*t)), t)

        def similarity(a):
            return _product(inv, _product(a, t))

        # In x coordinates the spectrum is simple and both the input and
        # output are all ones. Each Kalman matrix is Vandermonde up to transpose.
        diagonal = similarity(matrix(lambda i, j: i * int(i == j)))
        b = [sum(row) for row in inv]
        c = [sum(col) for col in zip(*t)]
        yield _line("SYS", n, 1, 1, *_flat(diagonal), *b, *c, *indices,
                    n, n, *([n, n] * n))

        # Delete input component j before changing coordinates. The j-th
        # row of T is now a left eigenvector annihilating the input.
        for j in indices:
            blocked = [b[i] - inv[i][j] for i in indices]
            yield _line("OBSTRUCT", n, 1, *_flat(diagonal), *blocked, j, *t[j])

        # A repeated eigenvalue with full input and output rank. Then a
        # single Jordan block where the first state reaches only itself,
        # and measuring the last state observes only that state.
        yield _line("SYS", n, n, n, *_flat(_scale(2, identity)), *_flat(inv), *_flat(t),
                    *([2] * n), n, n, *([n, n] * n))
        jordan_rank = n - 1 if n > 1 else 1
        yield _line("SYS", n, 1, 1, *_flat(t), *identity[0], *identity[-1],
                    *([1] * n), 1, 1, *([jordan_rank] * (2 * n)))

        # For A = vI + N with N the upper shift and B = e_n, the closed
        # characteristic polynomial is (s-v)^n + sum_i K_i (s-v)^i.
        # Thus K is obtained directly by expanding the target at v.
        target = [*range(-n, 0), 1]
        for v in (0, 1, -2, Fraction(3, 5)):
            jordan = matrix(lambda i, j: v * int(i == j) + int(j == i + 1))
            gain = [sum(target[j] * comb(j, i) * v ** (j - i)
                        for j in range(i, n + 1)) for i in indices]
            yield _line("PLACE", n, *_flat(jordan), *identity[-1], *target, *gain)

        # Start with P = I and B = I in x coordinates. Scale the control
        # by D = diag(1,...,n), so B becomes T^-1 D, R becomes D^2,
        # and K becomes D^-1 K T. The state change sends P to T^T T.
        scaled_b = matrix(lambda i, j: (j + 1) * inv[i][j])
        r = matrix(lambda i, j: (i + 1) ** 2 * int(i == j))
        dinv_t = matrix(lambda i, j: Fraction(t[i][j], i + 1))
        pivots = [1] * n

        # A = I/3 + S with S skew gives A^T + A = 2I/3.
        # In the original coordinates K = I and Q = I/3.
        def drift(alpha):
            return similarity(matrix(
                lambda i, j: alpha * int(i == j) + int(i + 1 == j) - int(j + 1 == i)
            ))

        third = Fraction(1, 3)
        yield _line("CARE", n, n, *_flat(drift(third)), *_flat(scaled_b),
                    *_flat(_scale(third, p)), *_flat(r), *_flat(p),
                    *_flat(dinv_t), *pivots)

        # A = 5U/4 with U the cyclic shift, hence A^T A = 25I/16.
        # The discrete solution has K = 5U/8 and Q = I - A^T A/2.
        shift = matrix(lambda i, j: int((i + 1) % n == j))
        discrete = _scale(Fraction(5, 4), similarity(shift))
        k = matrix(lambda i, j: Fraction(5 * t[(i + 1) % n][j], 8 * (i + 1)))
        yield _line("DARE", n, n, *_flat(discrete), *_flat(scaled_b),
                    *_flat(_scale(Fraction(7, 32), p)), *_flat(r), *_flat(p),
                    *_flat(k), *pivots)

        # With A = -I + S, B = C = I and gamma = 2 the strict residual
        # is -3I/4. Congruence by T preserves the known pivot factors.
        yield _line("BRL", n, n, n, *_flat(drift(-1)), *_flat(inv),
                    *_flat(t), 2, *_flat(p), *pivots, *([Fraction(3, 4)] * n))
