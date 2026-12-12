"""Polynomial identities, graphic specializations and binary code weights."""

from itertools import combinations, product
from math import comb

from .activity import activities
from .deletion import deletion_contraction
from . import knots
from .axioms import certify_axioms
from .matrix import check_representation


def evaluate(poly, x, y):
    return sum(c * x ** i * y ** j for (i, j), c in poly.items())


def polynomial(ranks):
    """Use two paths on a valid rank table. Only the second consumes the bases."""
    if not ranks or len(ranks) & (len(ranks) - 1):
        raise ValueError("expected a rank table of length a power of two")
    n = len(ranks).bit_length() - 1
    bases = [s for s, r in enumerate(ranks) if r == ranks[-1] == s.bit_count()]
    poly = deletion_contraction(ranks)
    if poly != activities(n, bases) or min(poly.values()) <= 0:
        raise ValueError("basis activity disagreement")
    if evaluate(poly, 1, 1) != len(bases) or evaluate(poly, 2, 2) != 1 << n:
        raise ValueError("Tutte normalization")
    return poly


def _trees(vertices, edges):
    # Kirchhoff cofactor by fraction-free elimination. The graphs are connected.
    lap = [[0] * vertices for _ in range(vertices)]
    for u, v in edges:
        lap[u][u] += 1
        lap[v][v] += 1
        lap[u][v] -= 1
        lap[v][u] -= 1
    prev = 1
    for i in range(vertices - 2):
        for j in range(i + 1, vertices - 1):
            for k in range(i + 1, vertices - 1):
                a = lap[i][i] * lap[j][k] - lap[j][i] * lap[i][k]
                lap[j][k], remainder = divmod(a, prev)
                if remainder:
                    raise ValueError("nonintegral elimination")
        prev = lap[i][i]
    return lap[-2][-2]


def _acyclic(vertices, edges):
    count = 0
    for mask in range(1 << len(edges)):
        predecessors = [0] * vertices
        for i, (u, v) in enumerate(edges):
            if mask >> i & 1:
                u, v = v, u
            predecessors[v] |= 1 << u
        left = (1 << vertices) - 1
        while left:
            sources = sum(1 << u for u, incoming in enumerate(predecessors)
                          if left >> u & 1 and not left & incoming)
            if not sources:
                break
            left ^= sources
        count += left == 0
    return count


def _specialize(poly, degree, flow):
    # Connected graph. Read low degrees first, including the constant.
    coeffs = [0] * (degree + 1)
    sign = (-1) ** (degree - int(not flow))
    for (i, j), c in poly.items():
        if (i if flow else j) == 0:
            d = j if flow else i
            for k in range(d + 1):
                coeffs[k + int(not flow)] += sign * (-1) ** k * c * comb(d, k)
    return coeffs


def _graph(emit, name, v, edges, poly):
    m = len(edges)
    trees = _trees(v, edges)
    acyclic = _acyclic(v, edges)
    if (trees, acyclic) != (evaluate(poly, 1, 1), evaluate(poly, 2, 0)):
        raise ValueError("graph counts")
    chromatic = _specialize(poly, v, False)
    flow = _specialize(poly, m - v + 1, True)
    # Inclusion-exclusion, using reachability in each spanning subgraph.
    colors = [0] * len(chromatic)
    currents = [0] * len(flow)
    for mask in range(1 << m):
        blocks = [{i} for i in range(v)]
        for j, (a, b) in enumerate(edges):
            if mask >> j & 1:
                merged = blocks[a] | blocks[b]
                for i in merged:
                    blocks[i] = merged
        k = sum(i == min(blocks[i]) for i in range(v))
        e = mask.bit_count()
        colors[k] += (-1) ** e
        currents[e - v + k] += (-1) ** (m - e)
    if chromatic != colors or flow != currents:
        raise ValueError("graph specialization")
    emit("graph." + name, v, m, trees, acyclic)
    emit("chromatic." + name, *chromatic)
    emit("flow." + name, *flow)


def _codes(emit, polynomials):
    # The columns of the binary simplex generator are all nonzero triples.
    rows = [sum(1 << (x - 1) for x in range(1, 8) if x & bit) for bit in (1, 2, 4)]
    simplex = {a ^ b ^ c for a, b, c in product(*[(0, r) for r in rows])}
    hamming = {x for x in range(128) if all((x & r).bit_count() % 2 == 0 for r in rows)}
    for name, code, rank in (("F7", simplex, 3), ("F7dual", hamming, 4)):
        weights = [sum(x.bit_count() == i for x in code) for i in range(8)]
        # Greene identity for W(1,z). Degree at most 7, checked at eight z.
        for z in range(2, 10):
            lhs = sum(c * z ** i for i, c in enumerate(weights))
            rhs = sum(c * z ** (7 - rank - j) * (1 - z) ** (rank - i)
                      * (1 + z) ** i for (i, j), c in polynomials[name].items())
            if lhs != rhs:
                raise ValueError("binary weight enumerator")
        emit("weight." + name, *weights)


def certify(emit, tables):
    polys = {}
    for name, ranks in tables.items():
        poly = polys[name] = polynomial(ranks)
        terms = [(i, j, c) for (i, j), c in sorted(poly.items())]
        emit("tutte." + name, len(terms), *(z for term in terms for z in term))
        emit("values." + name, *(evaluate(poly, x, y) for x, y in
                                 [(1, 1), (2, 0), (0, 2), (2, 2)]))
    for name, other in (("U25", "U35"), ("F7", "F7dual"), ("F7m", "F7mdual"),
                        ("K33", "K33dual")):
        if polys[other] != {(j, i): c for (i, j), c in polys[name].items()}:
            raise ValueError("dual polynomial")
    direct = {}
    for (i, j), a in polys["F7"].items():
        for (k, l), b in polys["F7m"].items():
            key = i + k, j + l
            direct[key] = direct.get(key, 0) + a * b
    if direct != polys["sum"]:
        raise ValueError("direct sum")
    for v in (3, 4, 5):
        key = f"K{v}"
        _graph(emit, key, v, list(combinations(range(v), 2)), polys[key])
    _graph(emit, "K33", 6, list(product(range(3), range(3, 6))), polys["K33"])
    _graph(emit, "figure8", 3, [(0, 1), (0, 1), (0, 2), (1, 2)], polys["figure8"])
    _relaxations(emit, tables, polys)
    _codes(emit, polys)
    knots.certify(emit, polys)


def _relaxations(emit, tables, polys):
    """Compare three circuit-hyperplane relaxations with unlike field effects."""
    # A,B are skew projective lines. C,D are transversals meeting both.
    matrix = ((1, 1, 0, 0, 1, 1, 0, 0),
              (1, 2, 0, 0, 0, 0, 1, 1),
              (0, 0, 1, 1, 1, 2, 0, 0),
              (0, 0, 1, 2, 0, 0, 5, 6))
    control = list(tables["Vamos"])
    control[15] = 4
    certify_axioms(control)
    check_representation(control, matrix, 0)
    emit("control.Vamos.Q", 4, 8, *(x for row in matrix for x in row))
    for key, mask, after, poly in (
        ("F7", 56, tables["F7m"], polys["F7m"]),
        ("Pappus", 448, tables["nonPappus"], polys["nonPappus"]),
        ("Vamos", 15, control, polynomial(control)),
    ):
        before = tables[key]
        changes = [(s, b-a) for s, (a, b) in enumerate(zip(before, after)) if a != b]
        if changes != [(mask, 1)] or mask.bit_count() != before[-1]:
            raise ValueError("not a single relaxation")
        old = polys[key]
        delta = {t: poly.get(t, 0) - old.get(t, 0) for t in poly.keys() | old.keys()}
        if {t: c for t, c in delta.items() if c} != {(1, 0): 1, (0, 1): 1, (1, 1): -1}:
            raise ValueError("wrong relaxation polynomial")
        emit("relax." + key, mask, before[mask], after[mask],
             evaluate(old, 1, 1), evaluate(poly, 1, 1))
