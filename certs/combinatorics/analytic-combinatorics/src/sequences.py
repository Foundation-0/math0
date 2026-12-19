"""Exact coefficient and matrix identities for paths, set partitions and tilings."""

from fractions import Fraction
from math import comb, factorial

PATH_LIMIT = 40
TRIANGLE_LIMIT = 25
HANKEL_LIMIT = 12
MAX_POWER = 8


def _equal(actual, expected, label):
    if actual != expected:
        raise ValueError(f"{label} gave {actual}, expected {expected}")


def _divide(numerator, denominator):
    quotient, remainder = divmod(numerator, denominator)
    if remainder:
        raise ArithmeticError(f"inexact division of {numerator} by {denominator}")
    return quotient


def catalan(n):
    if type(n) is not int or n < 0:
        raise ValueError("expected a nonnegative integer index")
    return _divide(comb(2 * n, n), n + 1)


def bareiss(matrix):
    """Compute an integer determinant with row pivoting and exact divisions."""
    a = [list(row) for row in matrix]
    size = len(a)
    if any(len(row) != size or any(type(v) is not int for v in row) for row in a):
        raise ValueError("expected a square integer matrix")
    if not size:
        return 1
    sign = previous = 1
    for k in range(size - 1):
        if not a[k][k]:
            pivot_row = next((i for i in range(k + 1, size) if a[i][k]), None)
            if pivot_row is None:
                return 0
            a[pivot_row], a[k] = a[k], a[pivot_row]
            sign = -sign
        pivot = a[k][k]
        for i in range(k + 1, size):
            for j in range(k + 1, size):
                minor = pivot * a[i][j] - a[i][k] * a[k][j]
                a[i][j] = _divide(minor, previous)
            a[i][k] = 0
        previous = pivot
    return sign * a[-1][-1]


def _hankel_records():
    for k in range(HANKEL_LIMIT + 1):
        determinants = []
        indices = range(k + 1)
        for shift in (0, 1):
            matrix = [[catalan(i + j + shift) for j in indices] for i in indices]
            det = bareiss(matrix)
            _equal(det, 1, f"Hankel k={k}, shift={shift}")
            determinants.append(det)
        yield "hankel", k, {"determinants": determinants}


def _product(a, b, n):
    """Coefficient of degree n, with zero for a negative degree."""
    return sum(a[j] * b[n - j] for j in range(n + 1))


def check_lagrange(coefficients, power):
    """Check a candidate series for [x^n] C(x)^power, including its constant."""
    if type(power) is not int or power <= 0 or not coefficients:
        raise ValueError("expected a positive integer power and nonempty series")
    for n, coefficient in enumerate(coefficients):
        if type(coefficient) is not int:
            raise ValueError("expected integer coefficients")
        expected = Fraction(power, 2 * n + power) * comb(2 * n + power, n)
        _equal(coefficient, expected, f"Lagrange n={n}, r={power}")


def _lagrange_records():
    base = [catalan(n) for n in range(PATH_LIMIT + 1)]
    series = [1] + [0] * PATH_LIMIT
    powers = []
    for r in range(1, MAX_POWER + 1):
        series = [_product(base, series, n) for n in range(PATH_LIMIT + 1)]
        check_lagrange(series, r)
        powers.append(series)
    for n, row in enumerate(zip(*powers)):
        yield "lagrange", n, {"coefficients": list(row)}


def _narayana_next(rows):
    # A Dyck path U A D B gains a peak at U D exactly when A is empty.
    n = len(rows)
    row = [0] + rows[-1]
    for length in range(1, n):
        for i, left in enumerate(rows[length]):
            for j, right in enumerate(rows[n - 1 - length]):
                row[i + j] += left * right
    return row


def _path_records():
    c = [catalan(n) for n in range(PATH_LIMIT + 2)]
    motzkin = [1]
    schroeder = [1]
    narayana = [[1]]
    for n in range(PATH_LIMIT + 1):
        _equal(_product(c, c, n), c[n + 1], f"Catalan n={n}")
        even = [comb(n, 2 * k) * c[k] for k in range(n // 2 + 1)]
        touchard = sum(term << (n - 2 * k) for k, term in enumerate(even))
        _equal(touchard, c[n + 1], f"Touchard n={n}")

        if n:
            motzkin.append(motzkin[-1] + _product(motzkin, motzkin, n - 2))
            schroeder.append(schroeder[-1] + _product(schroeder, schroeder, n - 1))
            narayana.append(_narayana_next(narayana))
            closed = [0] + [
                _divide(comb(n, k) * comb(n, k - 1), n) for k in range(1, n + 1)
            ]
            _equal(narayana[n], closed, f"Narayana n={n}")

        _equal(motzkin[n], sum(even), f"Motzkin n={n}")
        _equal(sum(narayana[n]), c[n], f"peak count n={n}")
        weighted = sum(v << k for k, v in enumerate(narayana[n]))
        _equal(schroeder[n], weighted, f"large Schröder n={n}")
        yield "paths", n, {
            "catalan": c[n],
            "touchard": touchard,
            "motzkin": motzkin[n],
            "narayana": narayana[n],
            "schroeder": schroeder[n],
        }


def stirling_tables(limit):
    """Signed first-kind and unsigned second-kind triangles, indexed from zero."""
    if type(limit) is not int or limit < 0:
        raise ValueError("expected a nonnegative integer limit")
    first, second = [[1]], [[1]]
    for n in range(1, limit + 1):
        a, b = first[-1] + [0], second[-1] + [0]
        first.append([0] + [a[k - 1] - (n - 1) * a[k] for k in range(1, n + 1)])
        second.append([0] + [b[k - 1] + k * b[k] for k in range(1, n + 1)])
    return first, second


def check_inverse(left, right):
    """Check every entry of a product of packed lower triangular matrices."""
    if not left or len(left) != len(right):
        raise ValueError("expected triangles of equal positive size")
    for triangle in (left, right):
        for n, row in enumerate(triangle):
            if len(row) != n + 1 or any(type(v) is not int for v in row):
                raise ValueError("malformed integer triangle")
    for n, row in enumerate(left):
        for k in range(n + 1):
            value = sum(row[j] * right[j][k] for j in range(k, n + 1))
            _equal(value, int(k == n), f"matrix product ({n}, {k})")


def _bell_records(second):
    # Dobiński in formal series. Since the polynomials in m have degree at
    # most n, n+1 points establish m^n = sum_k S(n,k) (m)_k identically.
    # Summing (m)_k x^m/m! gives x^k exp(x), so exp(-x) cancels exactly.
    bell = [1]
    bound = len(second) + 1
    exp_minus = [Fraction((-1) ** j, factorial(j)) for j in range(bound + 1)]
    for n, row in enumerate(second):
        for m in range(n + 1):
            expanded = sum(row[k] * comb(m, k) * factorial(k) for k in range(m + 1))
            _equal(expanded, m**n, f"falling factorial n={n}, m={m}")

        # Independently multiply the two series through two degrees past
        # the largest Touchard polynomial. This includes zero tail terms.
        moments = [Fraction(m**n, factorial(m)) for m in range(bound + 1)]
        for k in range(bound + 1):
            coefficient = _product(exp_minus, moments, k)
            _equal(coefficient, row[k] if k <= n else 0, f"Dobiński n={n}, k={k}")

        if n:
            # T_n(x) = x sum_j binom(n-1,j) T_j(x).
            touchard = [0] + [
                sum(comb(n - 1, j) * second[j][k] for j in range(k, n))
                for k in range(n)
            ]
            _equal(row, touchard, f"Touchard polynomial n={n}")
            bell.append(sum(comb(n - 1, j) * v for j, v in enumerate(bell)))
        _equal(sum(row), bell[n], f"Bell recurrence n={n}")
        egf = Fraction(bell[n], factorial(n))
        yield "bell", n, {"bell": bell[n], "egf": [egf.numerator, egf.denominator]}


def _triangle_records():
    first, second = stirling_tables(TRIANGLE_LIMIT)
    check_inverse(first, second)
    check_inverse(second, first)
    for n, row in enumerate(first):
        yield "stirling", n, {"first": row, "second": second[n]}
    yield from _bell_records(second)

    # Unsigned Lah numbers count partitions into nonempty ordered lists.
    lah = [[1]]
    for n in range(1, TRIANGLE_LIMIT + 1):
        prev = lah[-1] + [0]
        row = [0] + [prev[k - 1] + (n + k - 1) * prev[k] for k in range(1, n + 1)]
        closed = [0] + [
            comb(n - 1, k - 1) * _divide(factorial(n), factorial(k))
            for k in range(1, n + 1)
        ]
        _equal(row, closed, f"Lah n={n}")
        lah.append(row)
    signed = [[(-1) ** n * v for v in row] for n, row in enumerate(lah)]
    check_inverse(signed, signed)
    for n, row in enumerate(signed):
        _equal(row[n], (-1) ** n, f"signed Lah diagonal n={n}")
        yield "lah", n, {"signed": row}

    derangements = [1, 0]
    partial = Fraction()
    for n in range(TRIANGLE_LIMIT + 1):
        if n >= 2:
            derangements.append((n - 1) * (derangements[-1] + derangements[-2]))
        partial += Fraction((-1) ** n, factorial(n))
        _equal(derangements[n], factorial(n) * partial, f"derangement n={n}")
        total = sum(comb(n, j) * derangements[j] for j in range(n + 1))
        _equal(total, factorial(n), f"fixed point decomposition n={n}")
        yield "derangements", n, {"count": derangements[n]}


def _transitions(height):
    """Enumerate all one-column fillings from each incoming occupancy mask."""
    width = 1 << height

    def fill(occupied, outgoing):
        if occupied == width - 1:
            yield outgoing
            return
        bit = (occupied + 1) & ~occupied
        yield from fill(occupied | bit, outgoing | bit)
        below = bit << 1
        if below < width and not occupied & below:
            yield from fill(occupied | bit | below, outgoing)

    return [list(fill(mask, 0)) for mask in range(width)]


def _strip(height, stride, numerator, denominator):
    """Check the rational generating function for the complete profile vector."""
    transitions = _transitions(height)
    profile = [1] + [0] * (len(transitions) - 1)
    profiles = []
    for n in range(PATH_LIMIT + 1):
        profiles.append(profile)
        # The degree-two relation at n=2 propagates by linearity of the
        # transfer map. Check all later profiles as well as the empty mask.
        residual = [
            sum(d * profiles[n - j][mask] for j, d in enumerate(denominator) if j <= n)
            for mask in range(len(profile))
        ]
        expected = numerator[n] if n < len(numerator) else 0
        _equal(residual[0], expected, f"strip {height}, n={n}")
        if n >= 2:
            _equal(residual, [0] * len(profile), f"transfer {height}, n={n}")
        for _ in range(stride):
            following = [0] * len(profile)
            for mask, ways in enumerate(profile):
                for outgoing in transitions[mask]:
                    following[outgoing] += ways
            profile = following
    return [row[0] for row in profiles]


def _domino_records():
    two = _strip(2, 1, [1], [1, -1, -1])
    three = _strip(3, 2, [1, -1], [1, -4, 1])
    for n in range(PATH_LIMIT + 1):
        yield "domino", n, {"two_by_n": two[n], "three_by_2n": three[n]}


def records():
    """Yield checked integer records in a fixed family and index order."""
    yield from _hankel_records()
    yield from _path_records()
    yield from _lagrange_records()
    yield from _triangle_records()
    yield from _domino_records()
