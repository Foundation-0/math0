"""Independent checks against known roots, primitive points and finite searches."""

import sys
from fractions import Fraction
from itertools import combinations_with_replacement, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "python"))

import geometry
import lifting
import local
import polygons
from common import check


PRIMES = (2, 3, 5, 7, 11, 13)


def split_polynomials():
    count = 0
    for p in PRIMES:
        # The table specifies valuations before constructing any coefficients.
        orders = {0: None, 1: 0, -1: 0, p: 1, -p: 1, p*p: 2,
                  Fraction(1, p): -1, Fraction(-1, p*p): -2}
        for roots in combinations_with_replacement(orders, 3):
            c = count % 5 - 2
            f = [1]
            for r in roots:
                # Product of linear factors with roots r+c.
                a, b = (r+c).numerator, (r+c).denominator
                g = [0] * (len(f)+1)
                for j, x in enumerate(f):
                    g[j] -= a*x
                    g[j+1] += b*x
                f = g
            rec = polygons.newton(p, f, c)
            polygons.verify(rec)
            values = [Fraction(edge[7], edge[8]) for edge in rec[7] for _ in range(edge[4])]
            expected = sorted((orders[r] for r in roots if r), reverse=True)
            check(values == expected and rec[6] == roots.count(0), "split root valuations")
            bound = polygons.strassmann(p, rec[4])
            polygons.verify(bound)
            check(bound[5] == sum(r.denominator == 1 for r in roots), "unit disc count")
            count += 1
    return count


def cyclotomics():
    count = 0
    for p, k in product(PRIMES, range(1, 8)):
        stride = p**(k-1)
        n = (p-1)*stride
        if n > 64:
            continue
        # Recover the quotient by exact division of X^(p^k)-1 by X^stride-1.
        rem = [-1] + [0]*(p**k-1) + [1]
        f = [0]*(n+1)
        for j in range(n, -1, -1):
            f[j] = rem[j+stride]
            rem[j+stride] = 0
            rem[j] += f[j]
        check(not any(rem), "cyclotomic division")
        rec = polygons.newton(p, f, 1, k)
        polygons.verify(rec)
        check(rec[8:] == [1, 1] and rec[7] == [[0, 1, n, 0, n, -1, n, 1, n]],
              "shifted prime-power cyclotomic")
        count += 1
    return count


def primitive_forms():
    count = 0
    for n in (3, 4, 5):
        x = list(range(1, n)) + [1]
        for coeff in product((-2, -1, 1, 2), repeat=n-1):
            last = -sum(a*i*i for i, a in enumerate(coeff, 1))
            if last:
                rec = local.form([*coeff, last], x)
                check(rec[-1] == [], "obstructed despite explicit primitive zero")
                local.verify(rec)
                count += 1
    return count


def modular_sign(a, b, p):
    """Search for a primitive zero of a X^2 + b Y^2 - Z^2 for squarefree a,b."""
    if p == 0:
        return 1 if max(a, b) > 0 else -1
    # If some unit coordinate has unit coefficient, Hensel applies directly.
    # Otherwise primitivity modulo p^2 forces p | a,b and p | Z. Substitute
    # Z=pW and divide by p. A unit coordinate now has unit coefficient,
    # and the remaining precision (p for odd p, 8 for p=2) suffices.
    m = 16 if p == 2 else p*p
    squares = {x*x % m for x in range(m)}
    for u, v in product(squares, repeat=2):
        w = (a*u + b*v) % m
        if w in squares and (u % p or v % p or w % p):
            return 1
    return -1


def hilbert_symbols():
    choices = (-10, -7, -6, -5, -3, -2, -1, 1, 2, 3, 5, 6, 7, 10)
    scale = Fraction(2**137 * 3**93, 5**81 * 7**107)**2
    count = 0
    for a, b in product(choices, repeat=2):
        total = 1
        for p in (0, 2, 3, 5, 7):
            expected = modular_sign(a, b, p)
            check(local.hilbert(a, b, p) == expected, "modular Hilbert search")
            check(local.hilbert(Fraction(b, scale), a * scale, p) == expected, "square classes")
            total *= expected
            count += 1
        check(total == 1, "reciprocity from primitive searches")
    return count


def large_values():
    count = 0
    for p in PRIMES:
        x = Fraction((p+1)**371, p**421)
        check(geometry.v_p(x, p) == -421 and geometry.v_p(Fraction(1, x), p) == 421,
              "large rational valuations")
        d = 1 + p*p
        rec = lifting.hensel(p, [-1, 0, d*d], 1, 2 if p == 2 else 1, 9)
        lifting.verify_unbounded(rec)
        for k, a in rec[-1]:
            check(a == pow(d, -1, p**k), "known rational Newton root")
        rec = lifting.teichmuller(p, 257)
        lifting.verify_unbounded(rec)
        m = p**257
        units = rec[-1]
        for a, u in enumerate(units, 1):
            check(u % p == a and pow(u, p-1, m) == 1, "large unit")
            for b, v in enumerate(units, 1):
                check(u*v % m == units[a*b % p - 1], "large unit product")
        count += 3
    d = 2**180 + 1
    rec = lifting.dixon(5, [[d, 1], [0, d]], [0, 1], 400)
    lifting.verify_unbounded(rec)
    check(rec[-2:] == [[-1, d], d*d], "triangular system")
    return count + 1


if __name__ == "__main__":
    for test in (split_polynomials, cyclotomics, primitive_forms, hilbert_symbols, large_values):
        print(test.__name__, test())
