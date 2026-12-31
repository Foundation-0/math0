"""Integer tests of the least scalar clearing an inverse-phase interpolant.

For a primitive root z and every unit a modulo m, b(z^a) = z^(j/a).
The ordinary finite Fourier inversion polynomial with zero values away
from units gives m*b over the integers. Reduce BOTH its variables modulo
Phi_m. In this free integral basis the denominator is m divided by the
gcd of m and all the resulting entries. No valuation estimates enter
the computation of the observed denominator.
"""

from functools import lru_cache
from math import gcd


def check(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def predicted(m, j):
    """Smallest d > 0 with m dividing 24*j*d^2, by trial division."""
    leftover = m // gcd(m, 24 * j)
    d = 1
    p = 2
    while leftover > 1:
        while leftover % p == 0:
            leftover //= p
            d *= p
            if leftover % p == 0:
                leftover //= p
        p += 1
    return d


@lru_cache(None)
def cyclotomic(m):
    poly = [-1] + [0] * (m - 1) + [1]
    for d in range(1, m):
        if m % d:
            continue
        divisor = cyclotomic(d)
        quotient = [0] * (len(poly) - len(divisor) + 1)
        for shift in reversed(range(len(quotient))):
            c = poly[shift + len(divisor) - 1]
            quotient[shift] = c
            for offset, value in enumerate(divisor):
                poly[shift + offset] -= c * value
        check(not any(poly), ("nonzero remainder", m, d))
        poly = quotient
    return tuple(poly)


@lru_cache(None)
def reductions(m):
    """Sparse normal form of each power of a primitive m-th root."""
    polynomial = cyclotomic(m)
    d = len(polynomial) - 1
    vector = [1] + [0] * (d - 1)
    forms = []
    for _ in range(m):
        forms.append(tuple((i, v) for i, v in enumerate(vector) if v))
        lead = vector[-1]
        vector = [0] + vector[:-1]
        if lead:
            for i in range(d):
                vector[i] -= polynomial[i] * lead
    check(vector == [1] + [0] * (d - 1), ("period", m))
    return tuple(forms)


def numerator(m, j):
    """Rows index the interpolation variable, columns the coefficient root."""
    forms = reductions(m)
    units = [(a, j * pow(a, -1, m)) for a in range(m) if gcd(a, m) == 1]
    d = len(units)
    check(len(cyclotomic(m)) == d + 1, ("degree", m))
    rows = [[0] * d for _ in range(d)]
    for r in range(m):
        row = [0] * d
        for a, phase in units:
            for i, c in forms[(phase - a * r) % m]:
                row[i] += c
        for index, factor in forms[r]:
            target = rows[index]
            for i, c in enumerate(row):
                target[i] += factor * c
    return rows


def evaluate(m, j, rows):
    """Check the numerator by substitution at every primitive root."""
    forms = reductions(m)
    terms = [(i, k, c) for i, row in enumerate(rows)
             for k, c in enumerate(row) if c]
    for a in range(m):
        if gcd(a, m) != 1:
            continue
        values = [0] * len(rows)
        for i, k, c in terms:
            for t, u in forms[(a * i + k) % m]:
                values[t] += c * u
        for t, u in forms[(j * pow(a, -1, m)) % m]:
            values[t] -= m * u
        check(not any(values), ("interpolation", m, j, a))


def prime_power(p, n):
    """Stream the reduced numerator for j=1 without storing a square array.

    Write q = p*h. The last h powers in each variable are eliminated
    using 1 + X^h + ... + X^((p-1)*h) = 0. In row r the eliminated row
    has index (r mod h)-h modulo q. Its phase therefore differs
    by (1 + floor(r/h))*h*a.
    """
    q = p**n
    h = q // p
    d = q - h
    units = [(a, pow(a, -1, q)) for a in range(1, q) if a % p]
    content = q
    witness = None
    for r in range(d):
        if r % h == 0:
            offset = r + h
            triples = [(a, inv, (offset * a) % q) for a, inv in units]
        row = [0] * q
        for a, inv, shift in triples:
            i = (inv - a * r) % q
            row[i] += 1
            row[(i + shift) % q] -= 1
        for i in range(d):
            c = row[i] - row[d + i % h]
            if c % content:
                content = gcd(content, c)
                witness = (r, i, c)
    got = q // content
    check(got == predicted(q, 1), ("prime power", p, n, got, witness))
    if got > 1:
        check(gcd(witness[2], q) == content, ("sharpness", p, n, witness))
    return got, witness


def main():
    total = 0
    integral = 0
    for m in range(1, 61):
        for j in range(m):
            rows = numerator(m, j)
            evaluate(m, j, rows)
            common = gcd(m, *(gcd(*row) for row in rows))
            got = m // common
            check(got == predicted(m, j), ("denominator", m, j, got))
            check((got == 1) == (24 * j % m == 0), ("integrality", m, j))
            total += 1
            integral += int(got == 1)
    print("m=1..60, all residues and primitive evaluations:", total,
          "interpolants,", integral, "integral")
    for p, limit in ((2, 12), (3, 7), (5, 5), (7, 4), (11, 3), (13, 3),
                     (17, 2), (19, 2), (23, 2)):
        results = [prime_power(p, n) for n in range(1, limit + 1)]
        print("p =", p, "j = 1, denominators:", *(r[0] for r in results),
              "last (row, column, numerator):", results[-1][1])


if __name__ == "__main__":
    main()
