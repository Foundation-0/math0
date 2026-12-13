"""Compare the native dump with direct monomial sums from the exact datasets."""

from fractions import Fraction
from itertools import product, zip_longest
from math import factorial
import subprocess


def integer(value):
    if value.denominator != 1:
        raise ArithmeticError("non-integral native scale")
    return value.numerator


def scaled(coeff, scale):
    return [integer(scale * Fraction(c)) for c in coeff]


def homogeneous(coeff, a, d):
    return sum(c * a**j * d**(len(coeff) - 1 - j) for j, c in enumerate(coeff))


def lines(data):
    families = ("P", "H", "He", "L")
    polynomials = {
        (row["family"], row["n"]): scaled(
            row["coefficients"], factorial(row["n"]) if row["family"] in ("P", "L") else 1)
        for row in data["families"] if row["n"] <= 6
    }
    kernels = {
        row["n"]: [scaled(line, 2 * factorial(row["n"])**2) for line in row["kernel"]]
        for row in data["kernels"] if row["n"] < 6
    }
    determinants = {
        row["n"]: scaled(row["delta"], (row["n"]+1) * factorial(row["n"])**2)
        for row in data["turan"] if row["n"] < 6
    }
    grid = range(-6, 7)
    for d, a, b, n in product(range(1, 6), grid, grid, range(7)):
        values = [homogeneous(polynomials[f, n], a, d) for f in families]
        kernel = delta = 0
        if n < 6:
            columns = [homogeneous(row, b, d) for row in kernels[n]]
            kernel = homogeneous(columns, a, d)
            if n:
                delta = homogeneous(determinants[n], a, d)
        yield " ".join(map(str, (a, b, d, n, *values, kernel, 0, delta)))

    gram = {(r["family"], r["n"]): r["inner_products"] for r in data["gram"]}
    for i, n, m in product(range(4), range(7), range(7)):
        scale = (45045, 64, 1, 1)[i]
        if i in (0, 3):
            scale *= factorial(n) * factorial(m)
        value = integer(Fraction(gram[families[i], n][m]) * scale)
        yield f"G {i} {n} {m} {value}"


def verify(executable, data):
    output = subprocess.check_output([str(executable.resolve()), "--dump"], encoding="ascii")
    for index, (expected, actual) in enumerate(zip_longest(lines(data), output.splitlines()), 1):
        if actual != expected:
            raise ValueError(f"native row {index} expected {expected!r}, got {actual!r}")
    print("Native cross-check passed for 5915 grid rows and 196 Gram entries")
