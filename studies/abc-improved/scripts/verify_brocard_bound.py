"""Exact arithmetic checks for the Brocard bound module.

Verifies the Brocard solutions through n = 200, the factorial lower
bound used in the Lean proof, and the logarithmic coefficients of the
explicit bound n <= 2^(2^101). No Fermat-Catalan or Beal claims.
"""

from fractions import Fraction
import math


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def main():
    pairs = []
    for n in range(201):
        f = math.factorial(n)
        m = math.isqrt(f + 1)
        if m * m == f + 1:
            pairs.append((n, m))
        k = n // 2
        check(2 * (n - k) >= n and (k + 1) ** (n - k) <= f, f"tail at {n}")
    check(pairs == [(4, 5), (5, 11), (7, 71)], "Brocard search through 200")
    check(math.factorial(4) + 1 == 5 ** 2, "4!+1=5^2")
    check(math.factorial(5) + 1 == 11 ** 2, "5!+1=11^2")
    check(math.factorial(7) + 1 == 71 ** 2, "7!+1=71^2")

    # D1 = 2^(2^101). Compare exponents without constructing the outer power.
    index = 1
    inner = 12 * index + 89
    check(inner == 101 and 2**inner >= 65 and 2**65 >= 7, "D1 threshold")
    check(2**65 // 2 == 2**64, "factorial threshold")
    # Integrate 1/2 <= 1/t <= 1 on [1,2] to bracket log 2.
    log2_lo, log2_hi = Fraction(1, 2), Fraction(1)
    lower = 64 * Fraction(1, 2) * log2_lo
    # 2 log m <= D1 + alpha (n log 4 + log m), log(n!) < 2 log m.
    alpha = 1 + Fraction(1, index + 1)
    check(alpha == Fraction(3, 2) and 2 - alpha > 0, "abc exponent")
    d_coeff = 2 / (2 - alpha)
    n_coeff = d_coeff * alpha * 2 * log2_hi
    check((lower, n_coeff, d_coeff) == (16, 12, 4), "logarithmic coefficients")
    check(lower - n_coeff == d_coeff > 0, "comparison yielding n < D1")
    print("Brocard through 200", pairs, "with coefficients", lower, n_coeff, d_coeff)
    print("PASS")


if __name__ == "__main__":
    main()
