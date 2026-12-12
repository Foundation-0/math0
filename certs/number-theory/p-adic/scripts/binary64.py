"""Non-verifying binary64 comparison. No verifier imports this script."""

import json
import sys
from fractions import Fraction
from pathlib import Path


def solve(A, b):
    """Gaussian elimination with partial pivoting in binary64."""
    n = len(b)
    rows = [list(map(float, row + [rhs])) for row, rhs in zip(A, b)]
    for i in range(n):
        pivot = max(range(i, n), key=lambda j: abs(rows[j][i]))
        rows[i], rows[pivot] = rows[pivot], rows[i]
        for j in range(i+1, n):
            factor = rows[j][i] / rows[i][i]
            for t in range(i+1, n+1):
                rows[j][t] -= factor * rows[i][t]
    x = [0.0] * n
    for i in reversed(range(n)):
        tail = sum(rows[i][j]*x[j] for j in range(i+1, n))
        x[i] = (rows[i][n] - tail) / rows[i][i]
    return x


def compare(record):
    _, p, A, b, _, digits, u, v, s, B = record
    norm_a = max(sum(map(abs, row)) for row in A)
    norm_b = max(sum(map(abs, row)) for row in B)
    kappa = Fraction(norm_a*norm_b, s)
    try:
        x = solve(A, b)
    except ZeroDivisionError:
        outcome = "zero pivot"
    else:
        # Measure the error of the returned binary numbers as exact rationals.
        delta = max(abs(Fraction(y)*v - t) for y, t in zip(x, u))
        outcome = f"{float(delta / max(map(abs, u))):.8e}"
    print(f"{len(A):2d}  {str(kappa):>22}  {p}^{len(digits)}  {outcome}")


def main():
    if sys.float_info.radix != 2 or sys.float_info.mant_dig != 53 or sys.float_info.max_exp != 1024:
        raise RuntimeError("requires binary64 Python floats")
    default = Path(__file__).resolve().parents[1] / "data" / "certificates.jsonl"
    source = Path(sys.argv[1]) if len(sys.argv) > 1 else default
    with source.open("rb") as stream:
        records = [r for r in map(json.loads, stream) if r[0] == 51]
    print("Non-verifying demo using certified Dixon solutions as references")
    print(" n          kappa_infinity    p^k  binary64 relative infinity error")
    for r in sorted(records, key=lambda z: len(z[2])):
        compare(r)


if __name__ == "__main__":
    main()
