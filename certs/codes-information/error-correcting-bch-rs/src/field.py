"""Polynomial-basis GF(256) and a prime-field Cauchy certificate."""

from itertools import combinations
from math import comb, gcd, prod

MODULUS = 0x11B
ALPHA = 3


def require(condition, message):
    if not condition:
        raise ValueError(message)


def product_mod(a, b, modulus):
    """Carry-less product, then long division over GF(2)."""
    require(a >= 0 and b >= 0 and modulus >= 2, "invalid binary polynomial")
    raw = 0
    while b:
        if b & 1:
            raw ^= a
        a <<= 1
        b >>= 1
    while raw.bit_length() >= modulus.bit_length():
        raw ^= modulus << (raw.bit_length() - modulus.bit_length())
    return raw


def orbit(a, modulus):
    """List successive distinct powers from 1. Reject nonunits."""
    powers = []
    seen = set()
    x = 1
    while x not in seen:
        powers.append(x)
        seen.add(x)
        x = product_mod(x, a, modulus)
    require(x == 1, "element is not a unit")
    return powers


# Rows are indexed by the left operand. No logarithm table is needed.
MUL = tuple(bytes(product_mod(i, j, MODULUS) for j in range(256)) for i in range(256))
POINTS = tuple(orbit(ALPHA, MODULUS))


def inv(a):
    if a == 0:
        raise ZeroDivisionError("inverse of zero")
    require(type(a) is int and 1 <= a <= 255, "expected a nonzero byte")
    return MUL[a].index(1)


def field_records():
    require(len(POINTS) == 255 and set(POINTS) == set(range(1, 256)), "generator")
    orders = {}
    for i, a in enumerate(POINTS):
        order = len(orbit(a, MODULUS))
        require(order == 255 // gcd(255, i), "wrong multiplicative order")
        orders[order] = orders.get(order, 0) + 1
        require(MUL[a][inv(a)] == 1 and inv(inv(a)) == a, "inverse")
        require(MUL[0][a] == MUL[a][0] == 0, "zero product")
        for j, b in enumerate(POINTS):
            require(MUL[a][b] == POINTS[(i + j) % 255], "group law")
    require(MUL[0][0] == 0, "zero squared")
    comparison = [len(orbit(2, p)) for p in (0x11B, 0x11D, 0x101)]
    require(comparison == [51, 255, 8], "order contrast")
    require(product_mod(3, 255, 0x101) == 0, "missing zero divisor")
    return [
        {"id": "gf256", "modulus": MODULUS, "generator": ALPHA,
         "orders": [list(pair) for pair in sorted(orders.items())],
         "inverses": [inv(i) for i in range(1, 256)], "products": 256**2},
        {"id": "order_obstruction", "element": 2,
         "moduli": [0x11B, 0x11D, 0x101], "orders": comparison,
         "zero_divisors_mod_poly_0x101": [3, 255]},
    ]


def det_prime(matrix, p):
    """Eliminate in a prime field, accounting for row swaps."""
    a = [list(row) for row in matrix]
    det = 1
    for col in range(len(a)):
        pivot = next((i for i in range(col, len(a)) if a[i][col] % p), None)
        if pivot is None:
            return 0
        if pivot != col:
            a[col], a[pivot] = a[pivot], a[col]
            det = -det
        det = det * a[col][col] % p
        reciprocal = pow(a[col][col], -1, p)
        for i in range(col + 1, len(a)):
            scale = a[i][col] * reciprocal % p
            a[i] = [(x - scale * y) % p for x, y in zip(a[i], a[col])]
    return det


def prime_record():
    p, n, k = 17, 9, 5
    block = [[pow(i - j, -1, p) for j in range(k, n)] for i in range(k)]
    g = [[int(i == j) for j in range(k)] + row for i, row in enumerate(block)]
    h = [[-x % p for x in col] + [int(i == j) for j in range(n - k)]
         for i, col in enumerate(zip(*block))]
    for u in g:
        for v in h:
            require(sum(x*y for x, y in zip(u, v)) % p == 0, "prime duality")
    # Compare all full-size minors with the nonzero Cauchy determinant
    # after expanding along the selected identity columns.
    minors = []
    for cols in combinations(range(n), k):
        xs = [i for i in range(k) if i not in cols]
        ys = [j for j in cols if j >= k]
        sign = (-1)**sum(j-i for i, j in enumerate(cols) if j < k)
        num = prod(b-a for a, b in combinations(xs, 2))
        num *= prod(a-b for a, b in combinations(ys, 2))
        den = prod(x-y for x in xs for y in ys)
        expected = sign * num * pow(den, -1, p) % p
        actual = det_prime([[row[j] for j in cols] for row in g], p)
        require(actual == expected != 0, "Cauchy minor")
        minors.append(actual)
    require(len(minors) == comb(n, k), "incomplete Cauchy sweep")
    require(sum(x != 0 for x in g[0]) == n-k+1, "prime distance witness")
    return {"id": "cauchy17", "p": p, "n": n, "k": k, "d": n-k+1,
            "G": g, "H": h, "determinants": minors}


if __name__ == "__main__":
    for record in [*field_records(), prime_record()]:
        print(record["id"], "verified")
