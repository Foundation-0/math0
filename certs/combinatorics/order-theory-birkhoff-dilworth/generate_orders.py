"""Construct dual partitions and finite-lattice certificates from explicit orders."""

import argparse
import json
from itertools import combinations, product
from pathlib import Path


def bits(mask):
    """Yield indices in increasing order."""
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def transpose(rows):
    return [sum(1 << i for i, row in enumerate(rows) if row & (1 << j))
            for j in range(len(rows))]


def dilworth(strict):
    """Match two copies of the order, using all strict comparisons as edges."""
    n = len(strict)
    pred = [None] * n

    def augment(i, seen):
        for j in bits(strict[i]):
            if j in seen:
                continue
            seen.add(j)
            if pred[j] is None or augment(pred[j], seen):
                pred[j] = i
                return True
        return False

    for i in range(n):
        augment(i, set())

    succ = {i: j for j, i in enumerate(pred) if i is not None}
    chains = []
    for start in range(n):
        if pred[start] is None:
            path = [start]
            while path[-1] in succ:
                path.append(succ[path[-1]])
            chains.append(path)

    # Reachability by alternating paths from unmatched left vertices.
    # Unreached left and reached right vertices form a minimum vertex cover.
    stack = [i for i in range(n) if i not in succ]
    left, right = set(stack), set()
    while stack:
        i = stack.pop()
        for j in bits(strict[i]):
            if succ.get(i) == j or j in right:
                continue
            right.add(j)
            if pred[j] is None:
                raise ValueError("augmenting path remains")
            if pred[j] not in left:
                left.add(pred[j])
                stack.append(pred[j])

    antichain = sorted(left - right)
    if len(antichain) != len(chains):
        raise ValueError("width gap")
    return antichain, chains


def mirsky(up, covers):
    """Propagate a longest path along covers in a linear extension."""
    paths = [[i] for i in range(len(up))]
    # Every strict successor has a strictly smaller principal filter.
    for i in sorted(range(len(up)), key=lambda x: -up[x].bit_count()):
        for j in bits(covers[i]):
            if len(paths[i]) + 1 > len(paths[j]):
                paths[j] = paths[i] + [j]
    longest = max(paths, key=len)
    levels = [[] for _ in longest]
    for i, path in enumerate(paths):
        levels[len(path) - 1].append(i)
    return longest, levels


def obstruction(meet, join):
    """Locate a closed diamond or pentagon, allowing gaps in the ambient order."""
    for a, b, c in combinations(range(len(meet)), 3):
        bottom, top = meet[a][b], join[a][b]
        points = [bottom, a, b, c, top]
        if len(set(points)) != 5:
            continue
        if meet[a][c] == meet[b][c] == bottom and join[a][c] == join[b][c] == top:
            return {"type": "M3", "points": points}

    for a, b, c in product(range(len(meet)), repeat=3):
        bottom, top = meet[a][b], join[a][b]
        points = [bottom, a, b, c, top]
        if len(set(points)) != 5:
            continue
        if meet[a][c] == a and meet[b][c] == bottom and join[b][c] == top:
            return {"type": "N5", "points": points}
    raise ValueError("no forbidden sublattice found")


def lattice_data(up, covers):
    down = transpose(up)
    # Intersections of two principal filters (ideals) must again be principal.
    def bounds(rows):
        owner = {mask: i for i, mask in enumerate(rows)}
        return [[owner[x & y] for y in rows] for x in rows]

    join, meet = bounds(up), bounds(down)
    irr = [i for i, row in enumerate(transpose(covers)) if row.bit_count() == 1]
    phi = [sum(1 << k for k, p in enumerate(irr) if row & (1 << p))
           for row in down]

    # Adjoin generators of principal ideals one at a time. Every ideal is
    # the union of the principal ideals of its maximal elements.
    ideals = {0}
    for p in irr:
        ideals |= {ideal | phi[p] for ideal in ideals}

    distributive = modular = True
    for x, y, z in product(range(len(up)), repeat=3):
        if meet[x][join[y][z]] != join[meet[x][y]][meet[x][z]]:
            distributive = False
        if up[x] & (1 << z) and join[x][meet[y][z]] != meet[join[x][y]][z]:
            modular = False
    embedding = None if distributive else obstruction(meet, join)
    return dict(meet=meet, join=join, irr=irr, ideals=sorted(ideals), phi=phi,
                distributive=distributive, modular=modular, embedding=embedding)


def certify(name, labels, up, lattice):
    strict = [row ^ (1 << i) for i, row in enumerate(up)]
    covers = []
    for row in strict:
        immediate = row
        for j in bits(row):
            immediate &= ~strict[j]
        covers.append(immediate)

    antichain, chains = dilworth(strict)
    chain, levels = mirsky(up, covers)
    return dict(name=name, labels=labels, up=up, covers=covers,
                width=len(antichain), height=len(chain), antichain=antichain,
                chains=chains, chain=chain, levels=levels,
                lattice=lattice_data(up, covers) if lattice else None)


def ordered(name, labels, leq, *, lattice=True):
    labels = list(labels)
    up = [sum(1 << j for j, y in enumerate(labels) if leq(x, y)) for x in labels]
    return certify(name, labels, up, lattice)


def diagram(name, n, edges, *, lattice_labels=None):
    up = [1 << i for i in range(n)]
    for i, j in edges:
        # Every new comparison factors through the one newly inserted edge.
        for x in range(n):
            if up[x] & (1 << i):
                up[x] |= up[j]
    if lattice_labels is None:
        return certify(name, list(range(n)), up, False)
    return certify(name, lattice_labels, up, True)


def subset(x, y):
    return (x & y) == x


def coordinatewise(x, y):
    return all(a <= b for a, b in zip(x, y))


def young(name, lower, upper):
    candidates = product(*(range(a, b + 1) for a, b in zip(lower, upper)))
    shapes = [s for s in candidates if all(a >= b for a, b in zip(s, s[1:]))]
    return ordered(name, shapes, coordinatewise)


def free_distributive(n):
    # A nonconstant monotone function has a positive disjunctive normal
    # form, with one monomial for each minimal true input. Check monotonicity
    # by flipping each zero bit of a true input to one.
    full = (1 << (1 << n)) - 1
    functions = []
    for table in range(1, full):
        if all(table & (1 << (x | (1 << i))) for x in bits(table) for i in range(n)):
            functions.append(table)
    return ordered(f"FD{n}", functions, subset)


def partitions(prefix=(0,)):
    """Canonical block numbers in order of first appearance."""
    if len(prefix) == 4:
        yield prefix
    else:
        for block in range(max(prefix) + 2):
            yield from partitions(prefix + (block,))


def refines(x, y):
    def blocks(p):
        return [{i for i, b in enumerate(p) if b == block} for block in set(p)]

    coarse = blocks(y)
    return all(any(a <= b for b in coarse) for a in blocks(x))


def subspaces():
    # A subset of the binary vector space containing zero and closed under
    # addition is already a subspace. Addition is XOR in these coordinates.
    for mask in range(1, 1 << 8, 2):
        if all(mask & (1 << (i ^ j)) for i, j in combinations(bits(mask), 2)):
            yield mask


def lattices():
    for n in range(2, 7):
        yield ordered(f"B{n}", range(1 << n), subset)
    for n in (12, 24, 30, 36, 60):
        divisors = [i for i in range(1, n + 1) if n % i == 0]
        yield ordered(f"D{n}", divisors, lambda x, y: y % x == 0)
    for dims in ((1, 1), (1, 7), (6, 1), (2, 2), (2, 5), (3, 4), (4, 4), (5, 7),
                 (2, 2, 3), (2, 3, 4), (3, 3, 3)):
        name = "Grid" if len(dims) == 2 else "Product"
        points = product(*(range(d) for d in dims))
        yield ordered(name + "x".join(map(str, dims)), points, coordinatewise)
    for m, n in ((2, 3), (3, 3), (3, 4)):
        yield young(f"Young{m}x{n}", [0] * m, [n] * m)
    yield young("YoungSkew1", [2, 1, 0], [4, 3, 2])
    yield young("YoungSkew2", [1, 1, 0, 0], [3, 3, 2, 1])
    for n in (2, 3):
        yield free_distributive(n)

    labels = ["0", "a", "b", "c", "1"]
    yield diagram("M3", 5, [(0, 1), (0, 2), (0, 3), (1, 4), (2, 4), (3, 4)],
                  lattice_labels=labels)
    yield diagram("N5", 5, [(0, 1), (0, 2), (1, 3), (2, 4), (3, 4)], lattice_labels=labels)
    yield ordered("Pi4", partitions(), refines)
    yield ordered("F2^3", subspaces(), subset)


def others():
    for n in (3, 4, 5, 6, 8, 12):
        edges = [(i, n + j) for i in range(n) for j in (i, (i + 1) % n)]
        yield diagram(f"Crown{n}", 2 * n, edges)
        edges = [(i, n + j) for i, j in product(range(n), repeat=2) if i != j]
        yield diagram(f"Standard{n}", 2 * n, edges)
    for n in (4, 5, 6, 7, 9, 12, 17, 32, 63):
        edges = [(i, i + 1) if i % 2 == 0 else (i + 1, i) for i in range(n - 1)]
        yield diagram(f"Fence{n}", n, edges)
    for a, b in ((2, 5), (3, 4), (4, 4), (5, 3), (8, 8)):
        yield ordered(f"Layers{a}x{b}", range(a * b),
                      lambda i, j: i == j or i // a < j // a, lattice=False)
    yield diagram("SeriesParallel1", 8, [
        (0, 1), (2, 3), (3, 4), (1, 5), (1, 6), (4, 5), (4, 6), (6, 7)])
    yield diagram("SeriesParallel2", 10, [
        (0, 2), (1, 2), (2, 3), (2, 4), (5, 6), (5, 7), (7, 8), (6, 9), (8, 9)])
    yield diagram("Irregular1", 11, [
        (0, 3), (0, 4), (1, 4), (1, 5), (2, 3), (2, 6), (3, 7),
        (4, 7), (4, 8), (5, 8), (6, 9), (7, 9), (7, 10), (8, 10)])
    yield diagram("Irregular2", 13, [
        (0, 2), (1, 3), (1, 4), (2, 4), (2, 5), (3, 6), (4, 6), (4, 7),
        (5, 9), (6, 8), (7, 10), (7, 11), (8, 11), (9, 12), (10, 12)])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    with args.output.open("w", encoding="utf-8", newline="\n") as out:
        for rows in (lattices(), others()):
            for row in rows:
                print(json.dumps(row, sort_keys=True, separators=(",", ":")), file=out)


if __name__ == "__main__":
    main()
