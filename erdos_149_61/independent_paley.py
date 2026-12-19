"""Check the Paley face by cutting a product of integral polytopes."""

from itertools import combinations, pairwise, product
from math import gcd


def stable_sets(path):
    for choices in product((0, 1), repeat=len(path)):
        if not any(a and b for a, b in pairwise(choices)):
            yield {i for i, take in zip(path, choices) if take}


def seed():
    # Exclusive neighbours of 0, exclusive neighbours of 1, neighbours of neither.
    paths = ((8, 4, 13, 15), (3, 5, 14, 10), (6, 7, 11, 12))
    residues = {i * i % 17 for i in range(1, 17)}
    available = (0, 1) + sum(paths, ())
    edges = {
        frozenset((i, j)) for i, j in combinations(available, 2) if (i - j) % 17 in residues
    }
    common = residues & {(1 + r) % 17 for r in residues}
    if set(range(17)) - set(available) != common:
        raise ValueError("common neighbours")
    initial = []
    for side, path in enumerate(paths):
        induced = {e for e in edges if e.issubset(path)}
        if induced != {frozenset(t) for t in pairwise(path)}:
            raise ValueError("path edges")
        for i in path:
            anchors = {j for j in (0, 1) if frozenset((i, j)) in edges}
            if anchors != ({side} if side < 2 else set()):
                raise ValueError("path membership")
        initial.extend(
            tuple(sorted(e)) + ((side,) if side < 2 else ())
            for e in sorted(induced, key=sorted)
        )
    triangles = [
        t
        for t in combinations(sorted(available), 3)
        if all(frozenset(pair) in edges for pair in combinations(t, 2))
    ]
    if any(
        all(frozenset(pair) in edges for pair in combinations(s, 2))
        for s in combinations(available, 4)
    ):
        raise ValueError("four-clique")
    if any(not any(e.issubset(t) for t in triangles) for e in edges - {frozenset((0, 1))}):
        raise ValueError("uncovered edge")
    # Nonnegativity, then the nine path inequalities. The 0,1 sum is fixed.
    vertices = []
    for side in (0, 1):
        for label, other in product(stable_sets(paths[side]), stable_sets(paths[2])):
            support = label | other | {1 - side}
            point = tuple(int(i in support) for i in range(17)) + (1,)
            active = [i not in support for i in available]
            active += [not support.isdisjoint(t) for t in initial]
            mask = sum(1 << i for i, tight in enumerate(active) if tight)
            vertices.append((point, mask))
    cuts = [t for t in triangles if min(t) > 1]
    return vertices, cuts, len(available) + len(initial)


def clip(vertices, triangle, index):
    i, j, k = triangle
    keep, inside, outside = [], [], []
    incidence = [0] * index
    for label, (v, tight) in enumerate(vertices):
        bit = 1 << label
        mask = tight
        while mask:
            low = mask & -mask
            mask ^= low
            incidence[low.bit_length() - 1] |= bit
        slack = v[-1] - v[i] - v[j] - v[k]
        if slack >= 0:
            keep.append((v, tight if slack else tight | (1 << index)))
        if slack:
            (inside if slack > 0 else outside).append((v, tight, bit, abs(slack)))

    # A crossing pair spans an edge exactly when its common tight face
    # has no third vertex. In dimension 13 at least 12 rows must be tight.
    universe = (1 << len(vertices)) - 1
    for v, vmask, vbit, a in outside:
        for w, wmask, wbit, b in inside:
            common = vmask & wmask
            if common.bit_count() < 12:
                continue
            others = universe ^ vbit ^ wbit
            mask = common
            while mask and others:
                low = mask & -mask
                mask ^= low
                others &= incidence[low.bit_length() - 1]
            if not others:
                # Slacks and coordinates already include the common denominators.
                point = tuple(b * x + a * y for x, y in zip(v, w))
                scale = gcd(*point)
                keep.append((tuple(u // scale for u in point), common | (1 << index)))
    return keep


def face():
    vertices, cuts, start = seed()
    for index, triangle in enumerate(cuts, start):
        vertices = clip(vertices, triangle, index)
    return sorted(v for v, _ in vertices)
