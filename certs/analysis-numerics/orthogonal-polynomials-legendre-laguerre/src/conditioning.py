"""An input-specific comparison of two binary64 algorithms for P_40."""

from fractions import Fraction as Q
from math import comb, nextafter
from sys import float_info

DEGREE = 40
WITNESS = float.fromhex("0x1.ff19035a30736p-1")


def numerator():
    """Coefficients of 2^n P_n in ascending order, from Rodrigues."""
    n = DEGREE
    coeff = [0] * (n + 1)
    for j in range(n // 2 + 1):
        coeff[n - 2 * j] = (-1)**j * comb(n, j) * comb(2*n - 2*j, n)
    return coeff


def oracle(x):
    # Leibniz rule applied to (x-1)^n (x+1)^n, independent of numerator().
    t = Q.from_float(x)
    return sum(comb(DEGREE, j)**2 * (t - 1)**j * (t + 1)**(DEGREE - j)
               for j in range(DEGREE + 1)) / 2**DEGREE


def horner(x, coeff):
    acc = 0.0
    for a in reversed(coeff):
        acc = acc * x + float(a)
    return acc / 2**DEGREE


def bonnet(x):
    previous, current = 1.0, x
    for k in range(1, DEGREE):
        previous, current = current, ((2*k + 1) * x * current - k * previous) / (k + 1)
    return current


def check(x, coeff, h, b):
    expected = oracle(x)
    t = Q.from_float(x)
    if expected == 0 or sum(a * t**k for k, a in enumerate(coeff)) != expected * 2**DEGREE:
        raise ValueError("monomial identity")
    err_h = abs((Q.from_float(h) - expected) / expected)
    err_b = abs((Q.from_float(b) - expected) / expected)
    if x == WITNESS and not (err_h > 10**5 and err_b < Q(1, 10**13)):
        raise ValueError("relative error thresholds")
    return {"x": x.hex(), "oracle": str(expected), "horner": h.hex(),
            "bonnet": b.hex(), "horner_relative_error": str(err_h),
            "bonnet_relative_error": str(err_b)}


def certificates():
    if (float_info.radix, float_info.mant_dig, float_info.max_exp) != (2, 53, 1024):
        raise RuntimeError("binary64 required")
    coeff = numerator()
    # Include the two adjacent representable inputs to expose conditioning.
    xs = (nextafter(WITNESS, 0.0), WITNESS, nextafter(WITNESS, 1.0))
    return {"binary64": [check(x, coeff, horner(x, coeff), bonnet(x)) for x in xs]}


def mutations():
    coeff = numerator()
    h, b = horner(WITNESS, coeff), bonnet(WITNESS)
    bad = coeff.copy()
    bad[20] += 1  # May disappear when converted to binary64.
    faults = [(bad, h, b, "monomial identity"), (coeff, b, b, "relative error thresholds"),
              (coeff, h, h, "relative error thresholds")]
    for c, first, second, reason in faults:
        try:
            check(WITNESS, c, first, second)
        except ValueError as err:
            if str(err) != reason:
                raise
        else:
            raise RuntimeError(f"surviving evaluation mutation in {reason}")
    return len(faults)
