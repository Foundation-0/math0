#!/usr/bin/env python3
"""Exact finite tests for the totient argument and the formal series witness."""

from fractions import Fraction as Q
from itertools import product
from math import comb, gcd


class Defect(Exception):
    """A certificate condition failed."""


def check(ok, reason):
    if not ok:
        raise Defect(reason)


def reject(reason, operation):
    try:
        operation()
    except Defect as failure:
        check(failure.args == (reason,), "unexpected mutation failure")
        return 1
    raise Defect("undetected mutation of " + reason)


def div(a, b):
    return Q(a, b) if b else Q(0)


def weight(k, r):
    return min(1, div(k + 1, r)) - min(1, div(k, r))


def check_weight(k, r, observed):
    expected = 0 if r <= k else div(min(r - k, 1), r)
    check(observed == expected, "clipping")


def window(records, k, x, weak=False):
    a, b = x.numerator, x.denominator
    return {d for d, e in records.items()
            if 1 <= d <= a // b and (k*a < b*e or (weak and k*a == b*e))
            and b*e <= (k + 1)*a}


def check_window(actual, expected):
    check(actual == expected, "window endpoints")


def check_preimages(first):
    values = (1, 2, 4, 6, 8, 10, 12)
    check(tuple(first[d] for d in values) == (1, 3, 5, 7, 15, 11, 13), "least preimages")
    check(max(Q(first[d], d) for d in values) == Q(15, 8), "seven-value maximum")
    check(first[128] == 255 and max(Q(e, d) for d, e in first.items()) == Q(255, 128),
          "sample maximum")


def totients():
    first = {}
    for n in range(1, 257):
        d = sum(gcd(n, a) == 1 for a in range(1, n+1))
        first.setdefault(d, n)
    check_preimages(first)
    check(min(d for d, e in first.items() if d < e) == 2, "first seed")
    check_window(window(first, 1, Q(2)), {2})
    check(weight(1, Q(first[2], 2)) == Q(1, 3), "seed weight")
    count = 0
    for k in range(6):
        for d, e in [(0, 0), (3, 0), *first.items()]:
            r = div(e, d)
            w = weight(k, r)
            check_weight(k, r, w)
            if e <= k*d:
                check(w == 0, "vanishing weight")
                for inner in (-13, Q(5, 7), 0):
                    check(div(w, d)*inner == 0, "zero summand")
            else:
                x = max(Q(d), Q(e, k + 1))
                check(d in window(first, k, x) and w > 0, "converse witness")
        small = {d: e for d, e in first.items() if e <= k*d}
        intervals = [(d, max(Q(d), Q(e, k+1)), div(e, k)) for d, e in first.items()]
        for j in range(1025):
            x = Q(j, 4)
            expected = {d for d, left, right in intervals if left <= x and (k == 0 or x < right)}
            check_window(window(first, k, x), expected)
            check_window(window(small, k, x), set())
            count += 1
    failed = reject("least preimages", lambda: check_preimages({**first, 8: 16}))
    failed += reject("clipping", lambda: check_weight(2, Q(2), Q(1, 2)))
    failed += reject("window endpoints", lambda: check_window(window(first, 1, Q(1), True), set()))
    return len(first), count, failed


# Polynomials are sparse maps from exponents of X, Y, T to rational coefficients.
O, X, Y, T = (0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)
ONE = {O: 1}


def add(*terms):
    result = {}
    for p in terms:
        for m, c in p.items():
            result[m] = result.get(m, 0) + c
    return {m: c for m, c in result.items() if c}


def neg(p):
    return {m: -c for m, c in p.items()}


def mul(p, q):
    result = {}
    for (i, j, k), c in p.items():
        for (a, b, d), e in q.items():
            m = i+a, j+b, k+d
            result[m] = result.get(m, 0) + c*e
    return {m: c for m, c in result.items() if c}


def jet(p, n, axes=3):
    return {m: c for m, c in p.items() if sum(m[:axes]) < n}


def initial(p):
    d = min(map(sum, p))
    return {m: c for m, c in p.items() if sum(m) == d}


def specialise(p, j):
    return jet(p, 1, j)


def check_product(p, q):
    pq = mul(p, q)
    check(bool(pq) and initial(pq) == mul(initial(p), initial(q)), "leading form")
    for j in range(1, 4):
        a, b = specialise(p, j), specialise(q, j)
        ab = specialise(pq, j)
        check(ab == mul(a, b) and bool(ab) == (bool(a) and bool(b)), "prime quotient")
    check(pq.get(O, 0) == p.get(O, 0)*q.get(O, 0), "residue product")
    check(add(p, q).get(O, 0) == p.get(O, 0)+q.get(O, 0), "residue sum")


def check_inverse(f, g, n):
    check(jet(mul(f, g), n) == ONE, "inverse")


def check_restriction(p, n, smaller):
    check(jet(p, n) == smaller, "compatibility")


def series():
    family = [{m: c for m, c in zip((O, X, Y, T), coeffs) if c}
              for coeffs in product((-1, 0, 1), repeat=4) if any(coeffs)]
    for p, q in product(family, repeat=2):
        check_product(p, q)
    for j, m in enumerate((X, Y, T)):
        check(specialise({m: 1}, j) == {m: 1} and not specialise({m: 1}, j+1), "strict chain")
    u = {X: Q(1, 2), Y: Q(-2, 3), T: Q(3, 5)}
    f = add(ONE, neg(u))
    inverse = {}
    power = ONE
    for n in range(1, 9):
        old = inverse
        inverse = add(inverse, power)
        check_restriction(inverse, n-1, old)
        check_inverse(f, inverse, n)
        basis = [m for m in product(range(n), repeat=3) if sum(m) < n]
        check(len(basis) == comb(n+2, 3) and set(inverse) == set(basis), "jet basis")
        for m in basis:
            i, j, k = m
            coefficient = comb(i+j+k, i)*comb(j+k, j)*u[X]**i*u[Y]**j*u[T]**k
            check(inverse[m] == coefficient, "multinomial coefficient")
            for r in range(sum(m)+1):
                a = min(i, r)
                b = min(j, r-a)
                divisor = a, b, r-a-b
                check(sum(divisor) == r and all(0 <= v <= w for v, w in zip(divisor, m)),
                      "power of the maximal ideal")
        power = mul(power, u)
    check(len(inverse) == 120, "dimension at precision eight")
    failed = reject("inverse", lambda: check_inverse(f, add(inverse, {X: 1}), 8))
    failed += reject("compatibility", lambda: check_restriction(inverse, 7, add(old, {T: 1})))
    return len(family)**2, len(inverse), failed


def shift(p):
    return {(i, j, k-2): c for (i, j, k), c in p.items() if k >= 2}


def check_monic(p):
    check(shift(p) == ONE, "monic quadratic")


def division():
    # Only X and Y contribute to the filtration in this calculation.
    t2 = {(0, 0, 2): 1}
    h = {X: 1, (0, 1, 1): 1, (1, 0, 3): 1}
    f = add(t2, neg(h))
    q = {}
    for n in range(1, 9):
        prev = q
        q = jet(add(ONE, shift(mul(h, prev))), n, 2)
        check(jet(q, n-1, 2) == prev, "coefficient contraction")
        check(jet(q, 1, 2) == ONE, "unit quotient")
        p = jet(mul(q, f), n, 2)
        check_monic(p)
        check(jet(p, 1, 2) == t2, "distinguished reduction")
        r = add(t2, neg(p))
        check(all(k < 2 for i, j, k in r), "remainder degree")
        check(jet(add(mul(q, f), r), n, 2) == t2, "division identity")
    return reject("monic quadratic", lambda: check_monic(add(p, {(0, 1, 3): 1})))


def main():
    records, windows, a = totients()
    pairs, terms, b = series()
    c = division()
    print(f"Totients | {records} first occurrences | {windows} windows")
    print(f"Series | {pairs} products | {terms} terms through degree 7")
    print("Division | 8 coefficient precisions | no T cutoff")
    print(f"PASS | {a+b+c} mutations rejected")


if __name__ == "__main__":
    main()
