"""Characteristic-zero decisions, with explicit finite-field evidence."""

from math import comb

from . import cayley
from .finite import factors, prime, shape
from .poly import (discriminant, divexact, integer_roots,
                   monic_integral, mul, square)

CYCLES = {
    "C2": {"11", "2"},
    "C3": {"111", "3"},
    "S3": {"111", "12", "3"},
    "C4": {"1111", "22", "4"},
    "V4": {"1111", "22"},
    "D4": {"1111", "112", "22", "4"},
    "A4": {"1111", "13", "22"},
    "S4": {"1111", "112", "13", "22", "4"},
    "C5": {"11111", "5"},
    "D5": {"11111", "122", "5"},
    "F20": {"11111", "122", "14", "5"},
    "A5": {"11111", "113", "122", "5"},
    "S5": {"11111", "1112", "113", "122", "14", "23", "5"},
}


def quartic(f):
    """Return group, cubic, integral factors and block radicand (if applicable)."""
    r, q, p, a, lead = f
    if a or lead != 1 or any(type(c) is not int for c in f):
        raise ValueError("expected a monic depressed integral quartic")
    disc = discriminant(f)
    if not disc or integer_roots(f):
        raise ValueError("repeated or rational quartic root")
    h = (4*p*r - q*q, -4*r, -p, 1)
    if discriminant(h) != disc:
        raise ArithmeticError("resolvent discriminant mismatch")
    roots = integer_roots(h)
    cofactor = h
    parts = []
    for y in roots:
        # (x^2+s*x+b)(x^2-s*x+d), y=b+d. When s=0 we need
        # rational b,d. Otherwise d-b=q/s gives both rationally.
        if square(y-p if y != p else y*y-4*r):
            raise ValueError("quartic splits into rational quadratics")
        parts.append((-y, 1))
        cofactor = divexact(cofactor, parts[-1])
    if cofactor != (1,):
        if integer_roots(cofactor) or len(cofactor) not in (3, 4):
            raise ArithmeticError("incomplete cubic factorization")
        parts.append(cofactor)
    block = 0
    if len(roots) == 3:
        group = "V4"
    elif not roots:
        group = "A4" if square(disc) else "S4"
    else:
        y, = roots
        block = y-p if y != p else y*y-4*r
        group = "C4" if square(disc * block) else "D4"
    return group, h, tuple(parts), block


def classify_small(f):
    """Classify irreducible degree 2..4 over Q. Reject reducible input."""
    g = monic_integral(f)
    n = len(g)-1
    if n in (2, 3):
        if integer_roots(g):
            raise ValueError("rational root")
        if n == 2:
            return "C2"
        return "C3" if square(discriminant(g)) else "S3"
    if n != 4:
        raise ValueError("degree outside 2..4")
    if g[3] != 0:
        # 256 g((x-a)/4) is integral, monic and depressed.
        g = tuple(sum(c * 4**(4-i) * comb(i, j) * (-g[3])**(i-j)
                      for i, c in enumerate(g) if i >= j) for j in range(5))
    return quartic(g)[0]


def real_lift(f):
    """z^n f(z + 1/z) as an integral polynomial."""
    n = len(f) - 1
    lifted = [0] * (2*n+1)
    for i, a in enumerate(f):
        for k in range(i+1):
            lifted[n-i+2*k] += a*comb(i, k)
    return tuple(lifted)


def eisenstein(f, p):
    """Test the ordinary integral criterion at a specified prime."""
    return (len(f) >= 2 and all(type(a) is int for a in f) and prime(p)
            and f[-1] % p != 0 and f[0] % (p*p) != 0
            and all(a % p == 0 for a in f[:-1]))


def classify_quintic(f, primes):
    """Verify the supplied good primes and decide when the witnesses suffice."""
    f = tuple(f)
    if len(f) != 6 or f[-1] != 1 or any(type(c) is not int for c in f):
        raise ValueError("expected a monic integral quintic")
    return _quintic(f, {shape(factors(f, p)) for p in primes})[0]


def _quintic(f, shapes):
    """Classify using verified shapes, the sextic and two explicit towers.

    shapes must come from square-free full-degree factorizations of f.
    """
    if "5" not in shapes:
        raise ValueError("missing irreducible reduction")
    disc = discriminant(f)
    h = cayley.resolvent(f)
    roots = cayley.rational_roots(f, h)
    if not disc or not discriminant(h):
        raise ValueError("inseparable polynomial or colliding sextic values")
    tower = ()
    if "23" in shapes or "1112" in shapes:
        if roots or square(disc):
            raise ValueError("transposition contradicts resolvent or sign")
        group = "S5"
    elif "113" in shapes and square(disc):
        if roots:
            raise ValueError("3-cycle cannot fix a pentagon class")
        group = "A5"
    elif len(roots) == 1:
        if not square(disc):
            group = "F20"
            if f == (-2, 0, 0, 0, 0, 1):
                # Eisenstein at 2, and Phi_5(1+x) Eisenstein at 5.
                shifted = tuple(comb(5, k) for k in range(1, 6))
                if not eisenstein(f, 2) or not eisenstein(shifted, 5):
                    raise ArithmeticError("radical tower degree")
                if mul((-1, 1), (1,)*5) != (-1, 0, 0, 0, 0, 1):
                    raise ArithmeticError("fifth roots of unity")
                tower = ("RADICAL", 2, 5, 4, 5*4)
        elif "122" in shapes:
            group = "D5"
        elif real_lift(f) == (1,)*11:
            if not eisenstein(tuple(comb(11, k) for k in range(1, 12)), 11):
                raise ArithmeticError("cyclotomic degree")
            group = "C5"
            tower = ("REAL11", *real_lift(f))
        else:
            raise ValueError("need a reflection or proof of cyclicity")
    else:
        raise ValueError("inconclusive quintic witnesses")
    if not set(shapes) <= CYCLES[group]:
        raise ValueError("incompatible Frobenius shape")
    return group, h, roots, tower


def odd_part(n):
    if type(n) is not int or n < 1:
        raise ValueError("positive degree required")
    while n % 2 == 0:
        n //= 2
    return n
