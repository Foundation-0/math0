"""Exact framework ranks and polynomial certificates of infinitesimal motions."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import prod


def rigidity_matrix(points, edges):
    """One row per bar, with endpoint blocks p_i - p_j and p_j - p_i."""
    d = len(points[0])
    if any(len(p) != d for p in points):
        raise ValueError("inconsistent point dimensions")
    rows = []
    for i, j in edges:
        if not 0 <= i < len(points) or not 0 <= j < len(points) or i == j:
            raise ValueError("invalid bar")
        row = [0] * (d * len(points))
        for k in range(d):
            row[d * i + k] = points[i][k] - points[j][k]
            row[d * j + k] = -row[d * i + k]
        rows.append(row)
    return rows


def _adjoin(basis, row):
    """Extend a sparse rational row basis in insertion order."""
    v = {j: Fraction(a) for j, a in enumerate(row) if a}
    for col, pivot in basis:
        factor = v.get(col)
        if factor:
            for j, x in pivot.items():
                v[j] = v.get(j, 0) - factor * x
                if not v[j]:
                    del v[j]
    if not v:
        return basis, 0
    col = min(v)
    scalar = v[col]
    return basis + ((col, {j: x / scalar for j, x in v.items()}),), scalar


def _profile(rows):
    """Rank, masks of the lex-first independent rows and columns, signed minor."""
    basis = ()
    row_mask = 0
    det = Fraction(1)
    for i, row in enumerate(rows):
        basis, pivot = _adjoin(basis, row)
        if pivot:
            row_mask |= 1 << i
            det *= pivot
    cols = [j for j, _ in basis]
    if sum(a > b for a, b in combinations(cols, 2)) % 2:
        det = -det
    if not det or det.denominator != 1:
        raise ArithmeticError("invalid pivot product")
    return len(basis), row_mask, sum(1 << j for j in cols), det.numerator


def _edge_ranks(rows):
    ranks = [0] * (1 << len(rows))

    def visit(mask, first, basis):
        ranks[mask] = len(basis)
        for i in range(first, len(rows)):
            enlarged, _ = _adjoin(basis, rows[i])
            visit(mask | (1 << i), i + 1, enlarged)

    visit(0, 0, ())
    return ranks


def _counts(n, edges, d):
    """Count induced bars by adjoining the highest vertex of each mask."""
    neighbours = [0] * n
    for i, j in edges:
        if neighbours[i] & (1 << j):
            raise ValueError("repeated bar")
        neighbours[i] |= 1 << j
        neighbours[j] |= 1 << i
    count = bytearray(1 << n)
    tight = [0] * (n + 1)
    bad = 0
    bounds = [0, 0, 1] + [d * k - d * (d + 1) // 2 for k in range(3, n + 1)]
    for i, adjacent in enumerate(neighbours):
        bit = 1 << i
        for rest in range(1, bit):
            m = count[rest] + (adjacent & rest).bit_count()
            count[bit + rest] = m
            k = rest.bit_count() + 1
            if m == bounds[k]:
                tight[k] += 1
            elif m > bounds[k]:
                bad += 1
    return (1 << n) - 1 - n, bad, *tight[2:]


def laman_ranks(n, edges):
    """Return all edge-subset ranks by exhaustive sparsity and deletion."""
    limits = []
    for v in range(1 << n):
        if v.bit_count() >= 2:
            inside = sum(1 << k for k, (i, j) in enumerate(edges)
                         if v >> i & 1 and v >> j & 1)
            limits.append((inside, 2 * v.bit_count() - 3))
    ranks = [0]
    for mask in range(1, 1 << len(edges)):
        if all((mask & s).bit_count() <= b for s, b in limits):
            ranks.append(mask.bit_count())
        else:
            ranks.append(max(ranks[mask ^ (1 << i)] for i in range(len(edges))
                             if mask >> i & 1))
    return ranks


def _motions(points, edges):
    # Each scalar velocity is a list of signed monomials in 24 coordinates.
    terms = [[[] for _ in range(24)] for _ in range(7)]
    for i in range(8):
        for a in range(3):
            b, c = (a + 1) % 3, (a + 2) % 3
            terms[a][3 * i + a].append((1, ()))
            terms[3 + a][3 * i + b].append((-1, (3 * i + c,)))
            terms[3 + a][3 * i + c].append((1, (3 * i + b,)))
            if i >= 5:
                # (p_1 - p_0) cross (p_i - p_0) on the second side.
                for u, v, sign in ((b, c, 1), (c, b, -1)):
                    for x, s in ((3 + u, 1), (u, -1)):
                        for y, t in ((3 * i + v, 1), (v, -1)):
                            terms[6][3 * i + a].append((sign * s * t, (x, y)))

    for motion in terms:
        for i, j in edges:
            polynomial = Counter()
            for a in range(3):
                u, v = 3 * i + a, 3 * j + a
                for x, s in ((u, 1), (v, -1)):
                    for y, t in ((u, 1), (v, -1)):
                        for sign, factors in motion[y]:
                            monomial = tuple(sorted((x, *factors)))
                            polynomial[monomial] += s * t * sign
            if any(polynomial.values()):
                raise ArithmeticError("a motion fails the symbolic bar constraints")

    p = [x for point in points for x in point]
    return [[sum(sign * prod(p[i] for i in monomial) for sign, monomial in scalar)
             for scalar in motion] for motion in terms]


def _banana_edges():
    return [e for t in (2, 5) for e in combinations((0, 1, t, t + 1, t + 2), 2)
            if e != (0, 1)]


def check_hinge(coords):
    """Check lower and upper rank witnesses at an integer placement."""
    if len(coords) != 24 or any(type(x) is not int or abs(x) > 1 for x in coords):
        raise ValueError("expected 24 ternary coordinates")
    points = [coords[i:i+3] for i in range(0, 24, 3)]
    edges = _banana_edges()
    if _profile(rigidity_matrix(points, edges))[0] != 17:
        raise ValueError("placement misses the rigidity rank")
    if _profile(_motions(points, edges))[0] != 7:
        raise ValueError("dependent hinge motions")


def _frameworks():
    plane = [(0, 0), (1, 0), (0, 1), (2, 2), (3, 1), (1, 2)]
    for n in (3, 4):
        yield f"K{n}", plane[:n], list(combinations(range(n), 2))
    yield "K33", plane, list(product(range(3), range(3, 6)))
    prism = [e for t in (0, 3) for e in combinations(range(t, t + 3), 2)]
    yield "prism", plane, prism + [(i, i + 3) for i in range(3)]
    outer = [(i, (i + 1) % 10) for i in range(10)]
    inner = [(i + 10, (i + 3) % 10 + 10) for i in range(10)]
    spokes = [(i, i + 10) for i in range(10)]
    yield "Desargues", list(product(range(5), range(4))), outer + spokes + inner
    space = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1),
             (1, 1, 1), (0, -1, 0), (0, 0, -1), (1, -1, -1)]
    yield "banana", space, _banana_edges()
    # Exchange the last internal bar 67 for a bar 26 crossing the hinge.
    yield "braced", space, _banana_edges()[:-1] + [(2, 6)]


def certify(emit):
    """Prove the generic ranks via lower and upper bounds on each graph."""
    for name, points, edges in _frameworks():
        n, d, m = len(points), len(points[0]), len(edges)
        key = f"rig.{name}."
        rows = rigidity_matrix(points, edges)
        counts = _counts(n, edges, d)
        rank, *minor = _profile(rows)
        bound = d * n - d * (d + 1) // 2
        emit(key + "points", *(x for p in points for x in p))
        emit(key + "edges", *(x for e in edges for x in e))
        emit(key + "counts", *counts)
        emit(key + "minor", rank, *minor)
        if d == 2:
            if m <= 9:
                ranks = laman_ranks(n, edges)
                if ranks != _edge_ranks(rows) or ranks[-1] != rank:
                    raise ArithmeticError("Laman and rational ranks disagree")
                emit(key + "ranks", *ranks)
            elif counts[1] or rank != m:
                raise ArithmeticError("full independence proof failed")
            if rank != min(m, bound) or counts[1] != int(name == "K4"):
                raise ArithmeticError("unexpected planar sparsity")
        elif name == "braced":
            if counts[1] or rank != m or rank != bound:
                raise ArithmeticError("single-bar control failed")
        else:
            motions = _motions(points, edges)
            kernel = _profile(motions)
            if (n, m, bound, counts[1], rank, kernel[0]) != (8, 18, 18, 0, 17, 7):
                raise ArithmeticError("unexpected hinge certificate")
            emit(key + "motions", m * len(motions), *kernel)
        emit(key + "result", d, n, m, bound, int(m == bound and not counts[1]), rank)
