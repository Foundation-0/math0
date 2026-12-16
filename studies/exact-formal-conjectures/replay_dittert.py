"""Recover the curvature blocks by polarising exact directional differences."""

import json
import sys
from fractions import Fraction as Q
from itertools import permutations, product
from math import factorial, lcm, prod
from operator import add, mul
from pathlib import Path


def check(ok):
    if not ok:
        raise ArithmeticError("Dittert replay failed")


def translate(a, step, v):
    return tuple(x + step*y for x, y in zip(a, v))


def directions(n, face):
    """Include the order-three face ridge to check the full tangent space."""
    cells = list(product(range(n), repeat=2))

    def tensor(u, v):
        return tuple(u[i]*v[j] for i, j in cells)

    def transpose(a):
        return tuple(a[n*j+i] for i, j in cells)

    span = range(n)
    bulk = [int(i >= face) for i in span]
    if face:
        edge = [1-x for x in bulk]
        change = [n*x-1 for x in edge]
        a = tensor(change, bulk)
        yield (a, transpose(a))
    contrasts = [[int(face <= i < j) - (j-face)*(i == j) for i in span]
                 for j in range(face+1, n)]
    for h in contrasts:
        group = (tensor(bulk, h),)
        if face:
            group = (tensor(edge, h),) + group
        yield group
        yield tuple(map(transpose, group))
    for u, v in product(contrasts, repeat=2):
        yield (tensor(u, v),)


def polynomial(n):
    # Ryser's formula on the integer matrix, including the two product terms.
    subsets = [tuple(i for i in range(n) if mask & (1 << i))
               for mask in range(1, 1 << n)]

    def value(a):
        rows = [a[k:k+n] for k in range(0, n*n, n)]
        permanent = sum((-1)**(n-len(s)) * prod(sum(row[j] for j in s) for row in rows)
                        for s in subsets)
        return permanent - prod(map(sum, rows)) - prod(map(sum, zip(*rows)))
    return value


def scaled_slope(value, a, v):
    # The first and second derivative stencils are exact through degree five.
    return sum(w * (value(translate(a, t, v)) - value(translate(a, -t, v)))
               for t, w in enumerate((45, -9, 1), 1))  # 60 times the slope


def curvature(value, a, v, base):
    numerator = -30*base + sum(w*value(translate(a, t, v))
                               for t, w in ((-2, -1), (-1, 16), (1, 16), (2, -1)))
    check(numerator % 12 == 0)
    return numerator // 12


def positive(block):
    return block[0] > 0 and (len(block) == 1 or block[0]*block[2] > block[1]**2)


def recover(n, face, value, a, d, flat):
    basis = list(directions(n, face))
    ids = [i for i, group in enumerate(basis) for _ in group]
    vectors = [v for group in basis for v in group]
    check(len(vectors) == n*n - 1 - face)
    check(all(sum(v) == 0 and (not face or v[0] == 0) for v in vectors))
    # On the ridge each first derivative has degree at most two in its offset.
    for step in ((-1, 0, 1) if flat else (0,)):
        centre = translate(a, step, vectors[-1])
        check(all(scaled_slope(value, centre, v) == 0 for v in vectors))

    base = value(a)
    diagonal = [curvature(value, a, v, base) for v in vectors]
    gram = [[] for _ in basis]
    shifted = [[] for _ in basis]
    for i, u in enumerate(vectors):
        for j in range(i, len(vectors)):
            v = vectors[j]
            g = sum(map(mul, u, v))
            twice = (2*diagonal[i] if i == j else
                     curvature(value, a, translate(u, 1, v), base) - diagonal[i] - diagonal[j])
            if ids[i] != ids[j]:
                check(g == twice == 0)
            else:
                gram[ids[i]].append(g)
                shifted[ids[i]].append(16*twice - d*g)
    # Positive Gram blocks certify full rank, including the flat direction.
    check(all(map(positive, gram)))
    if flat:
        check(shifted.pop() == [-d*gram[-1][0]])
    check(all(map(positive, shifted)))
    return shifted


def contraction(n, delta, largest):
    check(1+n*delta <= Q(9, 8) and largest+delta <= Q(5, 8))
    k = n - 2
    # Telescope products, then sum errors across one full Hessian row.
    line = k * n*delta * Q(9, 8)**(k-1)
    minor = factorial(k) * k*delta * Q(5, 8)**(k-1)
    bound = sum(line*((i != 0) + (j != 0)) + minor*(i*j != 0)
                for i, j in product(range(n), repeat=2))
    factor = 32*n*bound
    check(0 < factor < 1)
    return factor


def rounded(x):
    # Every nonzero intermediate is normal. Round ties to even using integers.
    if not x:
        return Q(0)
    exponent = abs(x.numerator).bit_length() - x.denominator.bit_length()
    if abs(x) < Q(2)**exponent:
        exponent -= 1
    check(-1022 <= exponent <= 1023)
    unit = Q(2)**(exponent - 52)
    return round(x / unit) * unit


def simulated_phi(a, n):
    def fold(op, start, items):
        for item in items:
            start = rounded(op(start, item))
        return start

    cells = list(map(rounded, a))
    rows = [cells[i:i+n] for i in range(0, n*n, n)]
    total = Q(0)
    for lines in (rows, zip(*rows)):
        term = fold(mul, Q(1), (fold(add, Q(0), row) for row in lines))
        total = rounded(total + term)
    permanent = Q(0)
    for p in permutations(range(n)):
        term = fold(mul, Q(1), (row[j] for row, j in zip(rows, p)))
        permanent = rounded(permanent + term)
    return rounded(total - permanent)


def replay(n, face):
    cells = list(product(range(n), repeat=2))
    if face:
        edge = Q(1, n-1)
        inner = (1-edge)/(n-1)
        centre = tuple(inner if i and j else edge if i or j else Q(0) for i, j in cells)
    else:
        centre = (Q(1, n),)*(n*n)
    s = lcm(*(x.denominator for x in centre))
    a = tuple(int(s*x) for x in centre)
    value = polynomial(n)
    flat = face and n == 3
    d = s**(n-2)
    blocks = recover(n, face, value, a, d, flat)
    gap = Q(value(a), s**n) - Q(value((1,)*(n*n)), n**n)
    check(gap > 0 if face else gap == 0)

    # Only two rows change, so the checkerboard polynomial is at most quadratic.
    h = [int(i == face) - int(i == face+1) for i in range(n)]
    board = tuple(h[i]*h[j] for i, j in cells)
    coeff = Q(curvature(value, a, board, value(a)), 2*d)
    check(coeff == 0 if flat else coeff > 0)
    check(scaled_slope(value, a, board) == 0)
    moved = translate(centre, Q(1, 2**30), board)
    ulps = (simulated_phi(centre, n) - simulated_phi(moved, n)) * 2**52
    check(ulps.denominator == 1)
    bits = 2*n + 8
    factor = contraction(n, Q(2 if flat else 1, 2**bits), max(centre))
    case = dict(n=n, face=face, blocks=blocks, radius_bits=bits,
                contraction=factor.as_integer_ratio(), gap=gap.as_integer_ratio(),
                quadratic=coeff.as_integer_ratio(), ulps=int(ulps))
    if face:
        displacement = Q(3 if flat else 2, 2**bits)
        check(max(centre)+displacement <= Q(5, 8) and 1+n*displacement <= Q(9, 8))
        # Sum the absolute derivative bounds for both affected cells.
        bound = 2*(2*9**(n-1) + factorial(n-1)*5**(n-1))
        floor = gap - Q(bound, 8**(n-1) << bits)
        check(floor > 0)
        case["inward_floor"] = floor.as_integer_ratio()
    return case


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Run replay_dittert.py dittert.json")
    cases = [replay(n, face) for n, face in product(range(3, 6), range(2))]
    expected = (json.dumps(cases, separators=(",", ":")) + "\n").encode("ascii")
    with Path(sys.argv[1]).open("rb") as stream:
        if stream.read(len(expected) + 1) != expected:
            raise SystemExit(f"Certificate mismatch in {sys.argv[1]}")
