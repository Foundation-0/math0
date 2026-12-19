"""Exact arithmetic functions and coefficient certificates for 1 <= n <= 10000."""

from fractions import Fraction
from functools import cache
from hashlib import sha256
from math import gcd, isqrt
from typing import NamedTuple

LIMIT = 10_000
EXPLICIT = 105
BLOCK = 100


def _check_index(n):
    if type(n) is not int or not 1 <= n <= LIMIT:
        raise ValueError("index outside the certified range")


@cache
def _divisors(n):
    lower, upper = [], []
    for d in range(1, isqrt(n) + 1):
        q, r = divmod(n, d)
        if not r:
            lower.append(d)
            if d != q:
                upper.append(q)
    return tuple(lower + upper[::-1])


class _Values(NamedTuple):
    mu: int
    phi: int
    sigma0: int
    sigma1: int
    rad_pp: int


@cache
def _values(n):
    """Construct values by prime powers, independently of the divisor sums."""
    m, phi = n, n
    mu = sigma0 = sigma1 = 1
    factors = []
    p = 2
    while m > 1:
        if p * p > m:
            p = m
        if m % p == 0:
            factors.append(p)
            exponent = 0
            while m % p == 0:
                m //= p
                exponent += 1
            mu = -mu if exponent == 1 else 0
            phi -= phi // p
            sigma0 *= exponent + 1
            sigma1 *= (p ** (exponent + 1) - 1) // (p - 1)
        p += 1
    base = factors[0] if len(factors) == 1 else 1
    return _Values(mu, phi, sigma0, sigma1, base)


def _dirichlet(n):
    v = _values(n)
    density = Fraction(v.phi, n)
    return dict(kind="dirichlet", n=n, **v._asdict(), density=list(density.as_integer_ratio()))


def _check_lattice(n, record):
    """Use the proposed values at n and calculate only proper divisors from scratch."""
    if record.keys() != {"kind", "n", "density", *_Values._fields}:
        raise ValueError("invalid arithmetic fields")
    v = _Values(*(record[k] for k in _Values._fields))
    pair = record["density"]
    if any(type(x) is not int for x in v) or type(pair) is not list or len(pair) != 2:
        raise ValueError("invalid integer values or density")
    if any(type(x) is not int for x in pair):
        raise ValueError("expected a pair of integers")
    mu_one = phi_one = mu_id = sigma0_mu = sigma1_mu = 0
    density = Fraction(0)
    product = 1
    for d in _divisors(n):
        q = n // d
        a = v if d == n else _values(d)
        b = v if q == n else _values(q)
        mu_one += a.mu
        phi_one += a.phi
        mu_id += a.mu * q
        sigma0_mu += a.sigma0 * b.mu
        sigma1_mu += a.sigma1 * b.mu
        density += Fraction(a.mu, d)
        product *= a.rad_pp
        if gcd(d, q) == 1:
            if (a.mu * b.mu != v.mu or a.phi * b.phi != v.phi
                    or a.sigma0 * b.sigma0 != v.sigma0 or a.sigma1 * b.sigma1 != v.sigma1):
                raise ValueError(f"multiplicativity failed for {d} and {q}")
    if (mu_one, phi_one, mu_id, sigma0_mu, sigma1_mu) != (int(n == 1), n, v.phi, 1, n):
        raise ValueError(f"Dirichlet convolution failed at {n}")
    if density != Fraction(v.phi, n) or pair != list(density.as_integer_ratio()) or product != n:
        raise ValueError(f"density or prime-power product failed at {n}")


def _candidate(n):
    """Compute the Möbius product truncated to degree phi(n).

    Evaluate at 256 modulo 256**(phi(n)+1). Each inverse factor 1/(1-z)
    is the finite product of 1+z, 1+z**2, ... up to truncation. Adding
    128 in each digit decodes signed coefficients as bytes with bias 128.
    This step only proposes coefficients. The proof below checks them even
    if carries between digits or a wrong truncation corrupted the proposal.
    """
    size = _values(n).phi + 1
    bits = 8 * size
    mask = (1 << bits) - 1
    value = 1
    for d in _divisors(n):
        if d >= size:
            break
        sign = _values(n // d).mu
        shift = 8 * d
        if sign == 1:
            value = (value - (value << shift)) & mask
        elif sign == -1:
            while shift < bits:
                value = (value + (value << shift)) & mask
                shift *= 2
    bias = int.from_bytes(b"\x80" * size, "little")
    return ((value + bias) & mask).to_bytes(size, "little")


def _height(poly):
    return max(max(poly) - 128, 128 - min(poly))


def _evaluate(poly, width):
    """Evaluate a biased coefficient vector at 256**width exactly."""
    if width == 1:
        return int.from_bytes(poly, "little") - int.from_bytes(b"\x80" * len(poly), "little")
    digits = bytearray(width * len(poly))
    digits[::width] = poly
    bias = (b"\x80" + bytes(width - 1)) * len(poly)
    return int.from_bytes(digits, "little") - int.from_bytes(bias, "little")


def _check_extension(n, p, parent, child):
    """Check the divisor product by grouping all powers of the largest prime p.

    Write n = m*p. If p does not divide m, pair Phi_m and Phi_n to get
    Phi_m(x**p). Higher powers satisfy Phi_n = Phi_m(x**p) directly.
    Applying these equalities to each p-free divisor and its p-multiples
    reduces the full product for n to that for m with x replaced by x**p.
    """
    target = bytearray(b"\x80" * (p * (len(parent) - 1) + 1))
    target[::p] = parent
    if (n // p) % p == 0:
        valid = child == target
    else:
        # Each coefficient of parent*child - target is bounded by this
        # triangle inequality. With base strictly larger, a zero evaluation
        # forces each coefficient to vanish, starting at the constant term.
        bound = _height(parent) * (len(parent) * _height(child) + 1)
        width = max(1, (bound.bit_length() + 7) // 8)
        valid = _evaluate(parent, width) * _evaluate(child, width) == _evaluate(target, width)
    if not valid:
        raise ValueError(f"cyclotomic product failed at {n}")


@cache
def _coefficients(n):
    if n == 1:
        return bytes([127, 129])  # x - 1
    child = _candidate(n)
    p = next(d for d in reversed(_divisors(n)) if len(_divisors(d)) == 2)
    _check_extension(n, p, _coefficients(n // p), child)
    return child


def cyclotomic(n):
    """Return the verified integer coefficients of Phi_n in ascending order."""
    _check_index(n)
    return tuple(x - 128 for x in _coefficients(n))


def _block(start):
    end = min(start + BLOCK - 1, LIMIT)
    digest = sha256()
    height = 0
    for n in range(start, end + 1):
        poly = _coefficients(n)
        digest.update(len(poly).to_bytes(2, "little"))
        digest.update(poly)
        height = max(height, _height(poly))
    return dict(kind="cyclotomic_block", n=start, end=end, height=height, sha256=digest.hexdigest())


def records():
    """Emit compact certificates, keeping the first exceptional polynomial explicit."""
    for n in range(1, LIMIT + 1):
        yield _dirichlet(n)
    for n in range(1, EXPLICIT + 1):
        yield dict(kind="cyclotomic", n=n, coefficients=list(cyclotomic(n)))
    for start in range(EXPLICIT + 1, LIMIT + 1, BLOCK):
        yield _block(start)


def verify(record):
    """Verify both the mathematical identity and its exact record representation."""
    if type(record) is not dict:
        raise ValueError("expected an arithmetic record")
    n = record.get("n")
    _check_index(n)
    kind = record.get("kind")
    if kind == "dirichlet":
        _check_lattice(n, record)
        return
    elif kind == "cyclotomic" and n <= EXPLICIT:
        expected = dict(kind=kind, n=n, coefficients=list(cyclotomic(n)))
    elif kind == "cyclotomic_block" and (n - EXPLICIT - 1) % BLOCK == 0 and n > EXPLICIT:
        expected = _block(n)
    else:
        raise ValueError("unknown arithmetic record or invalid range")
    if record != expected or any(type(record[k]) is not type(v) for k, v in expected.items()):
        raise ValueError(f"invalid {kind} record at {n}")
    if kind == "cyclotomic" and any(type(x) is not int for x in record["coefficients"]):
        raise ValueError("expected integer coefficients")
