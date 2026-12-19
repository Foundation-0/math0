"""Diagnostic binary64 arithmetic. No floating result enters the certificates."""

import sys
from pathlib import Path

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from partitions import LIMIT, PROGRESSIONS, partitions
from sequences import bareiss, catalan


def cofactor_det(matrix, unit):
    """Expand along the first remaining row, caching minors by column mask."""
    n = len(matrix)
    minors = [unit]
    for mask in range(1, 1 << n):
        row = matrix[n - mask.bit_count()]
        total = 0
        sign = 1
        columns = mask
        while columns:
            bit = columns & -columns
            value = row[bit.bit_length() - 1] * minors[mask ^ bit]
            total += sign * value
            sign = -sign
            columns ^= bit
        minors.append(total)
    return minors[-1]


def pivoted_det(matrix):
    """Ordinary binary64 elimination with partial row pivoting."""
    a = [list(map(float, row)) for row in matrix]
    n = len(a)
    result = 1.0
    for j in range(n):
        pivot = max(range(j, n), key=lambda i: abs(a[i][j]))
        if a[pivot][j] == 0:
            return 0.0
        if pivot != j:
            a[pivot], a[j] = a[j], a[pivot]
            result = -result
        result *= a[j][j]
        for i in range(j + 1, n):
            scale = a[i][j] / a[j][j]
            for col in range(j + 1, n):
                a[i][col] -= scale * a[j][col]
    return result


def norm_inf(a):
    return max(sum(map(abs, row)) for row in a)


def unit_det_condition(a):
    """Exact infinity-norm condition number for a determinant-one matrix."""
    if bareiss(a) != 1:
        raise ValueError("expected unit determinant")
    indices = range(len(a))
    inverse = []
    for i in indices:
        row = []
        for j in indices:
            minor = [r[:i] + r[i+1:] for k, r in enumerate(a) if k != j]
            row.append((-1)**(i+j) * bareiss(minor))
        inverse.append(row)
    for i in indices:
        for j in indices:
            if sum(a[i][k] * inverse[k][j] for k in indices) != int(i == j):
                raise ArithmeticError("invalid adjugate")
    return norm_inf(a) * norm_inf(inverse)


def hankel_drift(k):
    indices = range(k + 1)
    a = [[catalan(i + j) for j in indices] for i in indices]
    condition = unit_det_condition(a)
    exact = cofactor_det(a, 1)
    if exact != 1:
        raise ArithmeticError("integer cofactor expansion disagrees with Bareiss")
    return exact, condition, cofactor_det(a, 1.0), pivoted_det(a)


def false_rejections(p, modulus, offset, last):
    """Return (progression index, partition index, rounding error, residue)."""
    failures = []
    for n in range(last + 1):
        index = n * modulus + offset
        actual = p[index]
        if actual % modulus:
            raise ArithmeticError(f"failed exact congruence at {index}")
        rounded = int(float(actual))
        if rounded % modulus:
            failures.append((n, index, rounded - actual, rounded % modulus))
    return failures


def main():
    if (sys.float_info.radix, sys.float_info.mant_dig, sys.float_info.max_exp) != (2, 53, 1024):
        raise RuntimeError("diagnostic requires binary64")
    print("k  exact  condition_inf           cofactor64                pivoted64")
    for k in range(10, 13):
        exact, condition, cofactor, pivoted = hankel_drift(k)
        print(f"{k} {exact:6}  {condition:20} {cofactor:24.16g} {pivoted:22.16g}")
    p = partitions(LIMIT)
    first = next(n for n, value in enumerate(p) if int(float(value)) != value)
    overflow = next(n for n, value in enumerate(p) if value >= 2**64)
    print(f"First binary64 rounding at p({first}) = {p[first]}")
    print(f"First unsigned 64-bit overflow at p({overflow}) = {p[overflow]}")
    for modulus, offset, last in PROGRESSIONS:
        failures = false_rejections(p, modulus, offset, last)
        n, index, error, residue = failures[0]
        later = sum(item[0] >= 50 for item in failures)
        print(f"mod {modulus}: first n={n}, p({index})={p[index]}, error={error:+}, "
              f"residue={residue}, false rejections {len(failures)}/{last+1} "
              f"({later}/{last-49} at n>=50)")


if __name__ == "__main__":
    main()
