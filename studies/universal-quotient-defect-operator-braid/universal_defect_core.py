"""Exact finite models for the quotient, section and filtration tests.

Rows represent linear forms. Matrices are iterables of rows. Field routines
take a prime p or use p=None for the rationals. All residue lifts are explicit.
"""

from collections import Counter
from fractions import Fraction
from itertools import product, combinations_with_replacement
from math import comb, gcd, prod


def square_defect(fine, coarse, source, target, x):
    """Residual in the target additive group, evaluated at a single input."""
    return coarse(source(x)) - target(fine(x))


def section_carry(b, section, x, y):
    """The section must lift the specified residues modulo b into Z/b²."""
    z = (x + y) % b
    lifts = tuple(section(t) for t in (x, y, z))
    if any((s - t) % b for s, t in zip(lifts, (x, y, z))):
        raise ValueError("section does not lift its input")
    return ((lifts[0] + lifts[1] - lifts[2]) // b) % b


def tau(p, x):
    return pow(x, p, p * p)


def witt(p, x, y):
    return section_carry(p, lambda t: tau(p, t), x, y)


def newton_layer(p, alpha):
    """Valuation before clipping at two, for the length-two evaluation grid."""
    if any(not 0 <= j < p * p for j in alpha):
        raise ValueError("index outside the grid")
    return sum(j // p for j in alpha)


def fibre_slope(p, f, centre, step):
    moved = tuple((a + p * b) % (p * p) for a, b in zip(centre, step, strict=True))
    delta = f(moved) - f(centre)
    if delta % p:
        raise ValueError("output changes fibre")
    return (delta // p) % p


def reduce_rows(rows, p=None, coefficients=None):
    """Reduced echelon form with optional trailing data excluded from pivots."""
    a = [[x % p if p else Fraction(x) for x in row] for row in rows]
    width = len(a[0]) if a else 0
    if any(len(row) != width for row in a):
        raise ValueError("ragged matrix")
    pivots = []
    for col in range(width if coefficients is None else coefficients):
        i = len(pivots)
        j = next((j for j in range(i, len(a)) if a[j][col]), None)
        if j is None:
            continue
        a[i], a[j] = a[j], a[i]
        pivot = a[i][col]
        if p:
            inv = pow(pivot, -1, p)
            a[i] = [v * inv % p for v in a[i]]
        else:
            a[i] = [v / pivot for v in a[i]]
        for k, row in enumerate(a):
            c = row[col]
            if k != i and c:
                if p:
                    a[k] = [(x - c * y) % p for x, y in zip(row, a[i])]
                else:
                    a[k] = [x - c * y for x, y in zip(row, a[i])]
        pivots.append(col)
    return a, tuple(pivots)


def rank(rows, p=None):
    return len(reduce_rows(rows, p)[1])


def dot(v, w):
    return sum(a * b for a, b in zip(v, w, strict=True))


def projective_points(p, dimension):
    return tuple((0,) * i + (1,) + rest for i in range(dimension)
                 for rest in product(range(p), repeat=dimension - i - 1))


def moments(p, dimension, probes):
    """Monomial entries of the symmetric tensor, without multinomial weights."""
    probes = tuple(probes)
    return {key: sum(w * prod(v[i] for i in key) for w, v in probes) % p
            for key in combinations_with_replacement(range(dimension), p)}


def flattened_ranks(p, dimension, tensor):
    def labels(d):
        return tuple(combinations_with_replacement(range(dimension), d))
    return tuple(rank(([tensor[tuple(sorted(u + v))] for v in labels(p - j)]
                       for u in labels(j)), p) for j in range(1, p))


def observed_carry(p, dimension, probes):
    """Full numerical evaluation, independent of the moment formula."""
    points = tuple(product(range(p), repeat=dimension))
    table = [[witt(p, x, y) for y in range(p)] for x in range(p)]
    values = [(w, [dot(v, x) % p for x in points]) for w, v in probes]
    return [[sum(w * table[ev[i]][ev[j]] for w, ev in values) % p
             for j in range(len(points))] for i in range(len(points))]


def tensor_sum(triples, dimension):
    return tuple(sum(x[i] * y[j] * z[k] for x, y, z in triples)
                 for i, j, k in product(range(dimension), repeat=3))


def first_lift(p, triples, target, tied=False):
    """Return carry, Jacobian ranks and one lift or None for an impossible lift."""
    d = len(triples[0][0])
    residual = [v - m for v, m in zip(tensor_sum(triples, d), target, strict=True)]
    if any(x % p for x in residual):
        raise ValueError("target incorrect already modulo p")
    carry = tuple((x // p) % p for x in residual)
    if tied and any(x != y or x != z for x, y, z in triples):
        raise ValueError("tied lifts require cubes")
    slots = 1 if tied else 3
    columns = []
    for term in triples:
        for s in range(slots):
            for j in range(d):
                unit = tuple(int(j == i) for i in range(d))
                changes = [term[:i] + (unit,) + term[i + 1:]
                           for i in (range(3) if tied else (s,))]
                columns.append(tensor_sum(changes, d))
    aug = [list(row) + [-c] for row, c in zip(zip(*columns), carry, strict=True)]
    echelon, pivots = reduce_rows(aug, p, len(columns))
    r = len(pivots)
    if any(row[-1] for row in echelon[r:]):
        return carry, r, r + 1, None
    solution = [0] * len(columns)
    for col, row in zip(pivots, echelon):
        solution[col] = row[-1]
    lifted = []
    for t, term in enumerate(triples):
        out = []
        for s, v in enumerate(term):
            start = (t * slots + s % slots) * d
            out.append(tuple((x + p * solution[start + j]) % (p * p)
                             for j, x in enumerate(v)))
        lifted.append(tuple(out))
    return carry, r, r, tuple(lifted)


def kernel(rows, width, p=None):
    """Basis of the right nullspace, including the empty observation case."""
    echelon, pivots = reduce_rows(rows, p)
    vectors = []
    for j in range(width):
        if j not in pivots:
            v = [0] * width
            v[j] = 1
            for i, col in enumerate(pivots):
                v[col] = (-echelon[i][j]) % p if p else -echelon[i][j]
            vectors.append(tuple(v))
    return tuple(vectors)


def jet_position(P, Q, p=None):
    """Decreasing filtrations by row bases, including ambient and zero levels."""
    for flag in (P, Q):
        if flag[-1] or any(rank(list(u) + list(v), p) != rank(u, p)
                           for u, v in zip(flag, flag[1:])):
            raise ValueError("filtration must decrease to zero")
    d = rank(P[0], p)
    if rank(Q[0], p) != d or rank(list(P[0]) + list(Q[0]), p) != d:
        raise ValueError("different ambient spaces")
    meet = [[rank(u, p) + rank(v, p) - rank(list(u) + list(v), p)
             for v in Q] for u in P]
    result = []
    for a in range(len(P) - 1):
        for b in range(len(Q) - 1):
            multiplicity = (meet[a][b] - meet[a + 1][b] -
                            meet[a][b + 1] + meet[a + 1][b + 1])
            result.extend([b - a] * multiplicity)
    return tuple(sorted(result))


def trace_pairing(image, reverse):
    """Gram matrix of rectangular maps with prescribed reverse test maps."""
    return tuple(tuple(sum(dot(row, col) for row, col in zip(f, zip(*g), strict=True))
                       for g in reverse) for f in image)


def word_stats(words):
    """Distinct words, indistinguishable unordered pairs, next-symbol collision.

    Words include the next symbol as their last letter. The first two
    statistics concern prefixes with that last letter removed.
    """
    counts = Counter(words)
    prefix = Counter()
    for w, n in counts.items():
        prefix[w[:-1]] += n
    pairs = sum(comb(n, 2) for n in prefix.values())
    same = sum(Fraction(n * n, prefix[w[:-1]]) for w, n in counts.items())
    return len(prefix), pairs, 1 - same / sum(counts.values())


def delay_matrix(operator, sensors, length):
    block = list(sensors)
    rows = []
    for _ in range(length):
        rows.extend(block)
        block = [tuple(dot(row, col) for col in zip(*operator)) for row in block]
    return rows


def lucas(a, t):
    u, v = 0, 1
    for _ in range(t):
        u, v = v, a * v + u
    return u


def clock_factors(a, n, times):
    """A=((a,1),(1,0)), g | h, and the period of minimum fibre size."""
    if min(a, n) < 1 or not times or times[0] != 0 or min(times) < 0:
        raise ValueError("positive clock parameters and sampling from zero required")
    u, v = lucas(a, n), lucas(a, n - 1) - 1
    g = gcd(u, v)
    h = abs((a * u + v) * v - u * u) // g
    return g, h, gcd(g, *(lucas(a, t) for t in times))


def clock_profile(factors, q):
    g, h, c = factors
    size = gcd(q, g) * gcd(q, h)
    ambiguity = gcd(q, c)
    return size, ambiguity, size // ambiguity


def digits(n, b):
    if b < 2 or n < 0:
        raise ValueError("nonnegative integer and radix at least two required")
    result = []
    while n:
        n, d = divmod(n, b)
        result.append(d)
    return tuple(result or [0])


def raw_power(n, b, k):
    base = digits(n, b)
    out = [1]
    for _ in range(k):
        new = [0] * (len(base) + len(out) - 1)
        for i, x in enumerate(base):
            for j, y in enumerate(out):
                new[i + j] += x * y
        out = new
    return tuple(out)


def normalize(coefficients, b):
    """Little-endian nonnegative columns. Return digits and outgoing flows."""
    if b < 2 or any(x < 0 for x in coefficients):
        raise ValueError("invalid radix or column")
    flow = 0
    output, carries = [], []
    for column in coefficients:
        flow, digit = divmod(column + flow, b)
        output.append(digit)
        carries.append(flow)
    while flow:
        flow, digit = divmod(flow, b)
        output.append(digit)
        carries.append(flow)
    return tuple(output), tuple(carries)
