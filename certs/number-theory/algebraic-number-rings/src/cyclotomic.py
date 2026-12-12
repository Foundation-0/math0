"""Exact cyclotomic, Bernoulli and irregular-pair certificates.

Polynomials have ascending coefficients. Cached values are immutable and
indexed only by the bounded orders and degrees in the certificate domain.
"""

from fractions import Fraction
from functools import lru_cache
from math import comb, gcd, isqrt


def _prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


ODD_PRIMES = tuple(p for p in range(3, 60, 2) if _prime(p))


def _prime_exponents(n):
    return [p for p in range(2, n) if n % p and _prime(p)]


def _proper_divisors(n):
    return [d for d in range(1, n) if n % d == 0]


def _cyclotomics():
    """Divide out previously constructed monic factors of x^n - 1."""
    factors = {}
    for n in range(1, 106):
        poly = [-1] + [0] * (n - 1) + [1]
        for d in _proper_divisors(n):
            f = factors[d]
            quotient = [0] * (len(poly) - len(f) + 1)
            for i in reversed(range(len(quotient))):
                q = poly[i + len(f) - 1]
                quotient[i] = q
                for j, c in enumerate(f):
                    poly[i + j] -= q * c
            if any(poly):
                raise ArithmeticError("inexact cyclotomic division")
            poly = quotient
        factors[n] = poly
        yield {"kind": "cyclotomic", "n": n, "coefficients": poly.copy(),
               "frobenius": [[p, pow(n, -1, p)] for p in _prime_exponents(n)]}


def _akiyama_tanigawa():
    """Only even indices are used, so the sign convention at B1 drops out."""
    row = []
    for m in range(61):
        row.append(Fraction(1, m + 1))
        for j in range(m, 0, -1):
            row[j - 1] = j * (row[j - 1] - row[j])
        yield row[0]


def records():
    """Emit one record per polynomial, even Bernoulli index and odd prime."""
    yield from _cyclotomics()
    values = list(_akiyama_tanigawa())
    for n in range(0, 61, 2):
        yield {"kind": "bernoulli", "n": n, "numerator": values[n].numerator,
               "denominator": values[n].denominator}
    for p in ODD_PRIMES:
        residues, obstructions = [], []
        for k in range(2, p - 2, 2):
            q, r = divmod(values[k].numerator, p)
            residues.append([k, r])
            if r == 0:
                obstructions.append([k, q])
        yield {"kind": "kummer", "n": p, "residues": residues,
               "obstructions": obstructions,
               "status": "irregular" if obstructions else "regular"}


@lru_cache(maxsize=None)
def _trace(d, k):
    """Sum of k-th powers of primitive d-th roots by exact order."""
    total = d if k % d == 0 else 0
    return total - sum(_trace(m, k) for m in _proper_divisors(d))


@lru_cache(maxsize=None)
def _lower_factor(d):
    """Newton identities reconstruct proper factors without long division."""
    descending = [1]
    for k in range(1, _trace(d, 0) + 1):
        s = sum(descending[k - j] * _trace(d, j) for j in range(1, k + 1))
        c, remainder = divmod(-s, k)
        if remainder:
            raise ArithmeticError("nonintegral Newton coefficient")
        descending.append(c)
    return tuple(reversed(descending))


def _multiply(f, g):
    result = [0] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            result[i + j] += a * b
    return result


def _pairs(value):
    return type(value) is list and all(
        type(pair) is list and len(pair) == 2 and all(type(v) is int for v in pair)
        for pair in value
    )


def _verify_cyclotomic(n, coefficients, frobenius):
    degree = sum(gcd(j, n) == 1 for j in range(n))
    if (type(coefficients) is not list or len(coefficients) != degree + 1
            or any(type(c) is not int for c in coefficients) or coefficients[-1] != 1):
        raise ValueError("expected a monic integer polynomial of degree phi(n)")
    product = coefficients
    for d in _proper_divisors(n):
        product = _multiply(product, _lower_factor(d))
    if product != [-1] + [0] * (n - 1) + [1]:
        raise ValueError("cyclotomic factorization failed")

    # If z and z^p lie in distinct monic irreducible factors f,g over Q,
    # then f divides g(x^p). Modulo p this forces a common factor of f
    # and g since g(x^p) = g(x)^p, contradicting squarefreeness of F=x^n-1.
    if not _pairs(frobenius) or [p for p, _ in frobenius] != _prime_exponents(n):
        raise ValueError("incorrect list of prime exponents")
    for p, t in frobenius:
        # t*x*F' - F = 1 modulo p certifies squarefreeness.
        if not (0 < t < p and n * t % p == 1):
            raise ValueError("invalid squarefreeness witness")
    orbit = {1 % n}
    pending = list(orbit)
    while pending:
        j = pending.pop()
        for p, _ in frobenius:
            k = j * p % n
            if k not in orbit:
                orbit.add(k)
                pending.append(k)
    if len(orbit) != degree:
        raise ValueError("prime exponents do not reach all primitive roots")


@lru_cache(maxsize=None)
def _bernoulli(n):
    """Use the binomial recurrence with B1 = -1/2 for verification."""
    if n == 0:
        return Fraction(1)
    return -sum(comb(n + 1, k) * _bernoulli(k) for k in range(n)) / (n + 1)


def _verify_kummer(p, residues, obstructions, status):
    if not _pairs(residues) or not _pairs(obstructions):
        raise ValueError("expected lists of integer pairs")
    if [k for k, _ in residues] != list(range(2, p - 2, 2)):
        raise ValueError("wrong range of Bernoulli indices")
    for k, residue in residues:
        value = _bernoulli(k)
        if value.denominator % p == 0 or value.numerator % p != residue:
            raise ValueError("invalid Bernoulli residue")
    if [k for k, _ in obstructions] != [k for k, r in residues if r == 0]:
        raise ValueError("incorrect irregular indices")
    for k, quotient in obstructions:
        if p * quotient != _bernoulli(k).numerator:
            raise ValueError("invalid irregular quotient")
    if status != ("irregular" if obstructions else "regular"):
        raise ValueError("false regularity classification")


def verify(record):
    """Reject malformed, out-of-scope or mathematically false records."""
    if type(record) is not dict or type(record.get("n")) is not int:
        raise ValueError("expected a record with integer index")
    n, kind = record["n"], record.get("kind")
    fields = record.keys() - {"n", "kind"}
    if kind == "cyclotomic" and 1 <= n <= 105 and fields == {"coefficients", "frobenius"}:
        _verify_cyclotomic(n, record["coefficients"], record["frobenius"])
    elif kind == "bernoulli" and n in range(0, 61, 2) and fields == {"numerator", "denominator"}:
        a, b = record["numerator"], record["denominator"]
        if type(a) is not int or type(b) is not int or b <= 0 or gcd(a, b) != 1:
            raise ValueError("expected a reduced rational with positive denominator")
        if Fraction(a, b) != _bernoulli(n):
            raise ValueError("Bernoulli recurrence failed")
    elif kind == "kummer" and n in ODD_PRIMES and fields == {"residues", "obstructions", "status"}:
        _verify_kummer(n, record["residues"], record["obstructions"], record["status"])
    else:
        raise ValueError("invalid record kind, index or fields")
