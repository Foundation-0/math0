"""Reproduce three binary64 residuals with exact controls."""

import json
from fractions import Fraction
from pathlib import Path
from sys import float_info


DATA = Path(__file__).resolve().parent / "data"


def column(table, key):
    with (DATA / (table + ".jsonl")).open(encoding="ascii") as rows:
        return {row["n"]: row[key] for row in map(json.loads, rows)}


def horner(coeffs, x):
    value = 0
    for c in reversed(coeffs):
        value = value * x + c
    return value


def product_error(phi, x):
    product = 1
    for d in range(1, 106):
        if 105 % d == 0:
            product *= horner(phi[d], x)
    return product - horner([-1] + [0] * 104 + [1], x)


def series_error(mu, s, one):
    """Sum mu(d) / (dk)^s over dk <= 96 in lexicographic order."""
    total = 0 * one
    for d in range(1, 97):
        for k in range(1, 96 // d + 1):
            n = d * k
            term = one * mu[d] / (n**s) if s > 0 else mu[d] * n ** (-s)
            total += term
    return total - one


def verify(name, exact, measured, expected):
    if type(exact) not in (int, Fraction) or exact != 0:
        raise ValueError(f"{name} failed exact cancellation")
    if type(measured) is not float or measured != expected or measured == 0:
        raise ValueError(f"{name} unexpected binary64 residual {measured}")
    print(f"{name} exact={exact} binary64={measured.hex()}")


def main():
    fmt = float_info.radix, float_info.mant_dig, float_info.max_exp, float_info.rounds
    if fmt != (2, 53, 1024, 1):
        raise SystemExit("binary64 with round-to-nearest required")
    phi = column("cyclotomic", "coeffs")
    mu = column("arithmetic", "mu")
    x = 1 + Fraction(1, 2**32)
    witnesses = [
        ("Phi product", product_error, (phi,), x, 5460 / 2**64),
        ("series s=2", series_error, (mu, 2), Fraction(1), -(2.0**-53)),
        ("series s=-8", series_error, (mu, -8), 1, 20.0),
    ]
    for name, evaluate, data, arg, expected in witnesses:
        verify(name, evaluate(*data, arg), evaluate(*data, float(arg)), expected)

    phi[105][7] += 1
    mu[2] += 1
    for name, evaluate, data, arg, expected in witnesses:
        try:
            verify(name, evaluate(*data, arg), evaluate(*data, float(arg)), expected)
        except ValueError:
            continue
        raise RuntimeError(f"{name} accepted corrupt input")
    print("drift witnesses=3 mutations_rejected=3")


if __name__ == "__main__":
    main()
