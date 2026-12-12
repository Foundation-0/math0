"""Explicit cubic edge cases. Each permutation gives a perfect matching."""
from itertools import combinations, product

from .graphs import families, from_edges, lift_bases
from .lifts import lift


def _cubic(p, q):
    n = len(p)
    return from_edges(2*n, ((i, n+j) for i in range(n) for j in (i, p[i], q[i])))


def boundary():
    return _cubic((6, 0, 4, 9, 3, 10, 7, 2, 1, 5, 11, 8),
                  (11, 8, 7, 4, 9, 3, 2, 1, 0, 10, 5, 6))


def outside():
    return _cubic((2, 4, 8, 1, 11, 7, 9, 13, 0, 12, 3, 6, 5, 10),
                  (1, 8, 7, 13, 0, 9, 12, 4, 2, 5, 11, 10, 6, 3))


def closer():
    return _cubic((2, 11, 7, 5, 14, 8, 3, 15, 9, 12, 4, 1, 10, 6, 13, 0),
                  (4, 3, 12, 8, 15, 11, 10, 2, 13, 1, 14, 9, 6, 5, 0, 7))


def shear():
    """K4,4 with one extra K4 joined by two perfect matchings."""
    links = list(product(range(4), range(4, 8)))
    links.extend(combinations(range(8, 12), 2))
    links.extend((i, 8+i % 4) for i in range(8))
    return from_edges(12, links)


def corpus():
    bases = dict(lift_bases())
    for name, graph in families():
        yield name, graph, name in bases
    yield "Boundary24", boundary(), False
    yield "Outside28", outside(), False
    yield "Outside32", closer(), False
    yield "Shear12", shear(), False
    yield "Upper12", lift(bases["K6"], 1), False
    yield "Lower12", lift(bases["K6"], (1 << 15)-2), False
    # A nonbipartite union can have a bipartite component.
    yield "Mixed10", bases["K4"] + tuple(r << 4 for r in bases["K3_3"]), False
