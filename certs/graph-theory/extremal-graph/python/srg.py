"""Exact degree obstructions and entrywise strongly regular graph proofs."""

from itertools import combinations
from math import isqrt


def _product(left, right):
    """Multiply integral polynomials, constant coefficient first."""
    result = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i + j] += a * b
    return tuple(result)


def _multiplicities(n, degree, linear, discriminant):
    # On the orthogonal complement of the all-ones vector, the two
    # eigenvalues are (linear ± sqrt(discriminant)) / 2.
    numerator = -2 * degree - linear * (n - 1)
    root = isqrt(discriminant)
    if root * root != discriminant:
        if numerator != 0:
            raise ValueError("irrational root with nonzero trace difference")
        difference = 0
    else:
        difference, remainder = divmod(numerator, root)
        if remainder:
            raise ValueError("nonintegral spectral difference")
    plus, parity = divmod(n - 1 + difference, 2)
    if parity or not 0 <= plus < n:
        raise ValueError("invalid spectral multiplicities")
    return plus, n - 1 - plus


def _moore(cert):
    # (4d - 3)(4d - 5) is congruent to 15 modulo d(d - 2).
    delta = (-3, 4)
    trace = (0, -2, 1)
    remainder = tuple(16 * a - b for a, b in zip(trace, _product(delta, (-5, 4))))
    if remainder != (-15, 0, 0):
        raise ValueError("Moore polynomial remainder")
    cert.row("moore-identity", *delta, *trace, 16, *remainder)

    bound = -remainder[0]
    divisors = [s for s in range(1, bound + 1) if bound % s == 0]
    cert.row("moore-divisors", bound, *divisors)
    degrees = [2]  # zero trace difference, irrational roots
    for s in divisors:
        degree, residue = divmod(s * s + 3, 4)
        if residue or degree * (degree - 2) % s != 0:
            raise ValueError("invalid Moore candidate")
        degrees.append(degree)
    if sorted(degrees) != [1, 2, 3, 7, 57]:
        raise ValueError("incomplete degree list")
    for d in sorted(degrees):
        n, disc = d * d + 1, 4 * d - 3
        cert.row("moore-degree", d, n, disc, *_multiplicities(n, d, -1, disc))


def _rows(n, edges):
    rows = [0] * n
    for a, b in edges:
        rows[a] |= 1 << b
        rows[b] |= 1 << a
    return rows


def _pentagons(count):
    # With one copy per side the same construction gives Petersen.
    vertices = 5 * count
    edges = []
    for i in range(count):
        for j in range(5):
            p = 5 * i + j
            edges.append((p, 5 * i + (j + 1) % 5))
            edges.append((vertices + p, vertices + 5 * i + (j + 2) % 5))
            for k in range(count):
                edges.append((p, vertices + 5 * k + (i * k + j) % 5))
    return _rows(2 * vertices, edges)


def _clebsch():
    # Even subsets of five points, indexed by the first four bits.
    labels = [v | ((v.bit_count() % 2) << 4) for v in range(16)]
    return _rows(16, ((a, b) for a, b in combinations(range(16), 2)
                      if (labels[a] ^ labels[b]).bit_count() == 4))


def _schlafli():
    # Two sixes, followed by the fifteen pairs in lexicographic order.
    pairs = list(combinations(range(6), 2))
    edges = [(i, i + 6) for i in range(6)]
    for i, j in pairs:
        edges.extend([(i, j), (i + 6, j + 6)])
    for a, pair in enumerate(pairs, 12):
        edges.extend((a, b) for b in range(12) if b % 6 not in pair)
        for b in range(12, a):
            if set(pair).intersection(pairs[b - 12]):
                edges.append((a, b))
    return _rows(27, edges)


def _neighbors(rows):
    n = len(rows)
    result = []
    for i, row in enumerate(rows):
        if not 0 <= row < (1 << n) or (row >> i) & 1:
            raise ValueError("invalid adjacency mask")
        neighbors = [j for j in range(n) if (row >> j) & 1]
        if any(not (rows[j] >> i) & 1 for j in neighbors):
            raise ValueError("asymmetric adjacency")
        result.append(neighbors)
    return result


def _flips(cert, rows, d):
    # The edges 0--1--2 lie on the first pentagon in both graphs.
    for b, adding in ((2, 1), (1, 0)):
        changed = list(rows)
        changed[0] ^= 1 << b
        changed[b] ^= 1
        if (changed[b] & 1) != adding:
            raise ValueError("incorrect edge flip")
        failures = 0
        for i, row in enumerate(changed):
            for j, other in enumerate(changed):
                lhs = (row & other).bit_count() + ((row >> j) & 1)
                failures += lhs != 1 + (d - 1) * (i == j)
        common = changed[0] & changed[b]
        if failures != 4 * (d + adding) or common != (2 if adding else 0):
            raise ValueError("unexpected flip effect")
        cert.row("srg-flip", len(rows), 0, b, adding, failures, common.bit_length() - 1)


def _srg(cert, witness, d, lam, mu):
    n = len(witness)
    rows = cert.row("srg-graph", n, d, *witness)[2:]
    neighbors = _neighbors(rows)
    edges = sum(map(len, neighbors)) // 2
    if any(len(row) != d for row in neighbors) or 2 * edges != n * d:
        raise ValueError("degree mismatch")
    u, v = lam - mu, d - mu
    square = [[(a & b).bit_count() for b in rows] for a in rows]
    # (x-d)(x^2-u*x-v)
    poly = _product((-d, 1), (-v, -u, 1))
    traces = [0] * 4
    for i in range(n):
        for j in range(n):
            a = (rows[i] >> j) & 1
            if square[i][j] != v * (i == j) + u * a + mu:
                raise ValueError("SRG equation")
            cube = sum(square[i][k] for k in neighbors[j])
            terms = (int(i == j), a, square[i][j], cube)
            if sum(x * y for x, y in zip(poly, terms)) != 0:
                raise ValueError("cubic annihilator")
            if i == j:
                traces = [x + y for x, y in zip(traces, terms)]
    if traces != [n, 0, n * d, n * d * lam]:
        raise ValueError("SRG traces")
    disc = u * u + 4 * v
    counts = _multiplicities(n, d, u, disc)
    if min(counts) < 1 or d * d - u * d - v != mu * n:
        raise ValueError("degenerate SRG spectrum")
    cert.row("srg-proof", n, d, lam, mu, edges, n * n, u, disc, *counts, *traces, *poly)
    if (lam, mu) == (0, 1):
        if n != d * d + 1 or any((i + 1) % 5 not in neighbors[i] for i in range(5)):
            raise ValueError("Moore order or pentagon")
        if n in (10, 50):
            _flips(cert, rows, d)


def _friendship(cert):
    # AJ - JA + AD - DA has (i,j) entry
    # (1 - Aij)*d_i + (Aij - 1)*d_j.
    coefficients = tuple(c for a in (0, 1) for c in (1 - a, a - 1))
    radicand = (-1, 1)
    order = (1, -1, 1)
    square = (0, 0, 1)
    if tuple(x + y for x, y in zip(order, (*radicand, 0))) != square:
        raise ValueError("friendship row sums")
    remainder = tuple(x - y for x, y in zip(square, _product(radicand, (1, 1))))
    if remainder != (1, 0, 0) or coefficients != (1, -1, 0, 0):
        raise ValueError("friendship obstruction")
    cert.row("friendship-identity", *order, *radicand, *remainder, *coefficients)
    for k in (*range(1, 8), 24):
        n = 2 * k + 1
        edges = [(0, i) for i in range(1, n)]
        edges.extend((i, i + 1) for i in range(1, n, 2))
        rows = cert.row("windmill", n, k, 3 * k, *_rows(n, edges))[3:]
        neighbors = _neighbors(rows)
        if list(map(len, neighbors)) != [2 * k] + [2] * (2 * k):
            raise ValueError("windmill degrees")
        for i, a in enumerate(rows):
            if len(neighbors[i]) % 2 or any((a & rows[j]).bit_count() != 1 for j in neighbors[i]):
                raise ValueError("neighborhood is not a perfect matching")
            for j, b in enumerate(rows):
                expected = len(neighbors[i]) if i == j else 1
                if (a & b).bit_count() != expected:
                    raise ValueError("friendship equation")


def verify(cert):
    _moore(cert)
    _srg(cert, _rows(5, ((i, (i + 1) % 5) for i in range(5))), 2, 0, 1)
    _srg(cert, _pentagons(1), 3, 0, 1)
    _srg(cert, _pentagons(5), 7, 0, 1)
    _srg(cert, _clebsch(), 5, 0, 2)
    _srg(cert, _schlafli(), 16, 10, 8)
    _friendship(cert)
