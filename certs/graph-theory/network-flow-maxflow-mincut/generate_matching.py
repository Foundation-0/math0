"""Write bipartite certificates and regular non-bipartite counterexamples."""

from fractions import Fraction
from itertools import combinations, product
import json


def bipartite(name, nl, nr, edges):
    rows = [[] for _ in range(nl)]
    edges = sorted(edges)
    for u, v in edges:
        rows[u].append(v)
    owner = [None] * nr

    def augment(u, seen):
        for v in rows[u]:
            if v in seen:
                continue
            seen.add(v)
            if owner[v] is None or augment(owner[v], seen):
                owner[v] = u
                return True
        return False

    for u in range(nl):
        augment(u, set())
    pairs = sorted((u, v) for v, u in enumerate(owner) if u is not None)

    # Alternate from every free left vertex. From a matched left vertex,
    # its own matched edge leads back to an already reached right vertex.
    left = set(range(nl)).difference(owner)
    right = set()
    pending = sorted(left)
    while pending:
        u = pending.pop()
        for v in rows[u]:
            right.add(v)
            mate = owner[v]
            if mate is None:
                raise ValueError("unexhausted augmenting path")
            if mate not in left:
                left.add(mate)
                pending.append(mate)

    return dict(kind="bipartite", name=name, nl=nl, nr=nr, edges=edges,
                matching=pairs, cover_left=sorted(set(range(nl)) - left),
                cover_right=sorted(right), hall=sorted(left),
                neighbors=sorted(right), deficit=len(left) - len(right))


def examples():
    for nl, nr in product(range(1, 4), repeat=2):
        board = list(product(range(nl), range(nr)))
        for mask in range(1 << len(board)):
            yield (f"{nl}x{nr}-{mask}", nl, nr,
                   [edge for i, edge in enumerate(board) if mask & (1 << i)])

    yield "empty-8", 8, 8, []
    yield "complete-6", 6, 6, product(range(6), repeat=2)
    yield "cycle-8", 8, 8, [(u, (u + k) % 8) for u in range(8) for k in (0, 1)]
    chain = [(u, u + k) for u in range(11) for k in (0, 1)]
    yield "chain-12", 12, 12, chain + [(11, 0)]
    yield "hall-core", 6, 6, [(u, v) for u in range(6)
                              for v in (range(2) if u < 4 else range(2, 6))]
    blocks = [(3, [0]), (4, range(1, 4)), (2, range(4, 9))]
    edges = []
    start = 0
    for width, columns in blocks:
        edges.extend(product(range(start, start + width), columns))
        start += width
    yield "two-deficits", 9, 9, edges
    yield "wide", 4, 9, [(v % 4, v) for v in range(9)]
    yield "tall", 9, 4, [(u, u % 4) for u in range(9)]
    yield "double-star", 13, 13, [(u, v) for u, v in product(range(13), repeat=2)
                                  if u == 0 or v == 0]
    yield "offset-60", 60, 60, [(u, (u + 59) % 60) for u in range(60)]
    # The deficient component reaches bit 59 in both vertex masks.
    low = [(u, u + k) for u in range(20) for k in (0, 19)]
    high = [(u, 39 + u % 21) for u in range(20, 60)]
    yield "block-60", 60, 60, low + high
    yield "dense-32", 32, 32, [(u, v) for u, v in product(range(32), repeat=2)
                               if u != v]


def ratio(x):
    return [x.numerator, x.denominator]


def obstruction(name, n, edges, pairs, cycle):
    edges = sorted((min(u, v), max(u, v)) for u, v in edges)
    # A regular graph has uniform tight fractional packing and covering.
    x = Fraction(n, 2 * len(edges))
    y = Fraction(1, 2)
    for size in range(n + 1):
        for cover in combinations(range(n), size):
            if all(u in cover or v in cover for u, v in edges):
                return dict(kind="general", name=name, n=n, edges=edges,
                            matching=pairs, cover=cover, odd_cycle=cycle,
                            minor_det=2, fractional_matching=[ratio(x)] * len(edges),
                            fractional_cover=[ratio(y)] * n, optimum=ratio(y * n))
    raise ValueError("missing cover")


def certificates():
    for args in examples():
        yield bipartite(*args)
    for n in (3, 5, 7):
        cycle = [(v, (v + 1) % n) for v in range(n)]
        pairs = [(v, v + 1) for v in range(0, n - 1, 2)]
        yield obstruction(f"C{n}", n, cycle, pairs, list(range(n)))
    outer = [(v, (v + 1) % 5) for v in range(5)]
    inner = [(v + 5, (v + 2) % 5 + 5) for v in range(5)]
    spokes = [(v, v + 5) for v in range(5)]
    yield obstruction("Petersen", 10, outer + inner + spokes, spokes, list(range(5)))


if __name__ == "__main__":
    for row in certificates():
        print(json.dumps(row, sort_keys=True, separators=(",", ":")))
