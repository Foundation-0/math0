"""Hankel determinants, recovery from consecutive minors and binary64 witnesses."""

from fractions import Fraction
from math import isfinite, prod
from sys import float_info


def _bareiss(matrix):
    """Integer determinant with exact division by the preceding pivot."""
    if not matrix:
        return 1
    a = [row.copy() for row in matrix]
    n = len(a)
    sign = previous = 1
    for k in range(n - 1):
        if a[k][k] == 0:
            swap = next((r for r in range(k + 1, n) if a[r][k]), None)
            if swap is None:
                return 0
            a[k], a[swap] = a[swap], a[k]
            sign = -sign
        pivot = a[k][k]
        for r in range(k + 1, n):
            for j in range(k + 1, n):
                num = a[r][j] * pivot - a[r][k] * a[k][j]
                a[r][j], rem = divmod(num, previous)
                if rem:
                    raise ArithmeticError("inexact Bareiss division")
            a[r][k] = 0
        previous = pivot
    return sign * a[-1][-1]


def _ldlt(matrix):
    """Solve the triangular equations row by row over the rationals."""
    lower = [[Fraction(i == j) for j in range(len(matrix))]
             for i in range(len(matrix))]
    diag = []
    for i, row in enumerate(matrix):
        for j in range(i + 1):
            residual = Fraction(row[j])
            for k in range(j):
                residual -= lower[i][k] * lower[j][k] * diag[k]
            if i == j:
                if residual <= 0:
                    raise ValueError("nonpositive diagonal in positive definite family")
                diag.append(residual)
            else:
                lower[i][j] = residual / diag[j]
    return lower, diag


def _reconstruct(matrix, lower, diag):
    n = len(matrix)
    if len(lower) != n or len(diag) != n or any(len(row) != n for row in lower):
        raise ValueError("incomplete LDL transpose factorization")
    for i, row in enumerate(lower):
        if row[i] != 1 or any(row[i + 1:]):
            raise ValueError("factor must be unit lower triangular")
        scaled = [entry * d for entry, d in zip(row, diag)]
        for j, other in enumerate(lower):
            if sum(a * b for a, b in zip(scaled, other)) != matrix[i][j]:
                raise ValueError(f"LDL transpose mismatch at ({i}, {j})")


def _certify(matrix, expected):
    if any(type(x) is not int for row in matrix for x in row):
        raise TypeError("integer moments required")
    det = _bareiss(matrix)
    lower, diag = _ldlt(matrix)
    _reconstruct(matrix, lower, diag)
    rational = prod(diag)
    if det != expected or rational != expected:
        raise ValueError(f"determinants {det}, {rational} disagree with {expected}")
    return {"bareiss": det, "ldlt": rational.numerator,
            "diagonal": [str(d) for d in diag]}


def _matrix(moments, size, shift):
    return [[moments[shift + i + j] for j in range(size)] for i in range(size)]


def _prefixes(family, size, shift):
    """Count nonnegative prefixes by endpoint, independently of the moments."""
    stride = 1 if family == "motzkin" else 2
    width = size + (shift == 2)
    paths = [1]
    rows = []
    for i in range(size):
        length = stride * i + shift
        while len(paths) <= length:
            extended = [0] * (len(paths) + 1)
            for h, count in enumerate(paths):
                extended[h + 1] += count
                if h:
                    extended[h - 1] += count
                if family == "motzkin":
                    extended[h] += count
            paths = extended
        row = paths[shift % stride::stride]
        rows.append(row + [0] * (width - len(row)))
    return rows


def _gram(matrix, rows, shift):
    # Cut an excursion in two and read its second part backwards. Both
    # prefixes must end at the same height, giving a row dot product.
    extra = int(shift == 2)
    n = len(matrix)
    if len(rows) != n or any(len(row) != n + extra for row in rows):
        raise ValueError("incorrect prefix dimensions")
    for i, row in enumerate(rows):
        if row[i + extra] != 1 or any(row[i + extra + 1:]):
            raise ValueError("missing unique all-up prefix")
        for j, other in enumerate(rows):
            if sum(a * b for a, b in zip(row, other)) != matrix[i][j]:
                raise ValueError(f"prefix Gram mismatch at ({i}, {j})")
    if extra:
        # The last step from each odd height has two choices of opposite
        # parity in the column index. The signed minors span this kernel.
        if any(sum(row[::2]) != sum(row[1::2]) for row in rows):
            raise ValueError("missing alternating null vector")
        minors = [_bareiss([row[:k] + row[k + 1:] for row in rows])
                  for k in range(len(rows) + 1)]
    else:
        minors = [_bareiss(rows)]
    if any(det != 1 for det in minors):
        raise ValueError("nonunit maximal minor")
    return {"gram": sum(det**2 for det in minors), "maximal_minors": minors,
            "prefix_counts": rows}


def _recover(prefix, size, shift):
    # Only the last diagonal entry contains the new moment. Its cofactor
    # is the preceding determinant for this shift, including det(empty) = 1.
    if len(prefix) != 2 * size - 2 + shift:
        raise ValueError("moments must be recovered consecutively")
    constant = _matrix(prefix + [0], size, shift)
    cofactor = _bareiss([row[:-1] for row in constant[:-1]])
    if cofactor != 1:
        raise ValueError("nonunit coefficient in moment recovery")
    return 1 - _bareiss(constant)


def _lu64(matrix):
    """Binary64 partial row pivoting, first maximum wins ties."""
    if (float_info.radix, float_info.mant_dig, float_info.max_exp) != (2, 53, 1024):
        raise ArithmeticError("binary64 arithmetic required")
    a = [list(map(float, row)) for row in matrix]
    if a != matrix:
        raise ValueError("binary64 witness must start from exact matrix entries")
    n = len(a)
    det = 1.0
    for k in range(n):
        pivot = max(range(k, n), key=lambda i: abs(a[i][k]))
        if pivot != k:
            a[pivot], a[k] = a[k], a[pivot]
            det = -det
        if a[k][k] == 0.0:
            return 0.0
        det *= a[k][k]
        for i in range(k + 1, n):
            multiplier = a[i][k] / a[k][k]
            for j in range(k + 1, n):
                a[i][j] -= multiplier * a[k][j]
    return det


def _witness(size, det):
    if not isfinite(det) or det == 1.0:
        raise ValueError("missing binary64 error")
    if (size == 14 and det >= 0) or (size == 16 and det < 10_000):
        raise ValueError("missing binary64 sign or growth witness")
    return {"lu64": repr(det), "lu64_hex": det.hex()}


def certificates(catalans, motzkins):
    """Check four Hankel families and recover C_0 through C_27 from units."""
    rows = []
    recovered = []
    for size in range(1, 17):
        families = [("catalan", 0, catalans)]
        if size <= 14:
            families.extend([("catalan", 1, catalans), ("catalan", 2, catalans),
                             ("motzkin", 0, motzkins)])
        for family, shift, moments in families:
            matrix = _matrix(moments, size, shift)
            row = {"family": family, "shift": shift, "m": size}
            row.update(_certify(matrix, size + 1 if shift == 2 else 1))
            row.update(_gram(matrix, _prefixes(family, size, shift), shift))
            if row["gram"] != row["bareiss"]:
                raise ValueError("Cauchy-Binet determinant mismatch")
            if family == "catalan" and shift < 2 and size <= 14:
                value = _recover(recovered, size, shift)
                if value != catalans[len(recovered)]:
                    raise ValueError("recovered moment differs from Catalan number")
                recovered.append(value)
                row["recovered"] = value
            if family == "catalan" and shift == 0 and size >= 10:
                row.update(_witness(size, _lu64(matrix)))
            rows.append(row)
    return rows


def mutations():
    """Corrupt matrices, factors, a known minor and floating witnesses."""
    matrix = [[2, 5, 14], [5, 14, 42], [14, 42, 132]]
    _certify(matrix, 4)
    lower, diag = _ldlt(matrix)
    altered = [row.copy() for row in lower]
    altered[2][0] += 1
    prefixes = _prefixes("catalan", 3, 2)
    prefixes[2][1] += 1
    faults = [
        (_certify, (matrix, 1)),
        (_certify, (matrix[:2] + [[14, 42, 133]], 4)),
        (_certify, ([[1, 2], [1, 2]], 1)),
        (_certify, ([[1, 1], [1, 1]], 0)),
        (_reconstruct, (matrix, altered, diag)),
        (_reconstruct, (matrix, lower, diag[::-1])),
        (_reconstruct, (matrix, lower[:-1], diag)),
        (_gram, (matrix, prefixes, 2)),
        (_gram, (matrix, prefixes[:-1], 2)),
        (_gram, ([[2]], [[-1, 1]], 2)),
        (_gram, ([[1]], [[-1]], 0)),
        (_recover, ([2, 1], 2, 0)),
        (_lu64, ([[2**53 + 1]],)),
        (_witness, (14, 2.0)),
        (_witness, (16, 0.0)),
    ]
    for check, args in faults:
        try:
            check(*args)
        except ValueError:
            continue
        raise RuntimeError(f"surviving Hankel mutation in {check.__name__}")
    return len(faults)
