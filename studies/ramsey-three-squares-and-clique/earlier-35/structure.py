"""Compute symmetry, local changes and the obstruction to adding one vertex."""

from collections import Counter
from itertools import combinations
from pathlib import Path


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def maximal_sets(vertices, graph):
    # Keep both later and earlier compatible vertices. Earlier ones rule out
    # nonmaximal leaves without forcing the same set to be visited twice.
    def visit(chosen, later, earlier):
        if not later and not earlier:
            yield chosen
        while later:
            x = later.pop()
            yield from visit(chosen | {x}, later & graph[x], earlier & graph[x])
            earlier.add(x)

    yield from visit(set(), set(vertices), set())


def main():
    matrix = Path(__file__).with_name("colouring.txt").read_text(encoding="ascii").splitlines()
    require(len(matrix) == 35 and all(len(row) == 35 for row in matrix), "matrix shape")
    vertices = range(35)
    perm = [3 * (i // 3) + (i + 1) % 3 for i in range(33)] + [33, 34]
    rotate = dict(zip("0123-", "1203-", strict=True))
    for i in vertices:
        for j in vertices:
            require(matrix[perm[i]][perm[j]] == rotate[matrix[i][j]], "broken symmetry")
    adj = {k: [{j for j in vertices if line[j] == k} for line in matrix] for k in "0123"}
    black = adj["3"]
    triangles = [{i, j, k} for i, j, k in combinations(vertices, 3)
                 if j in black[i] and k in black[i] & black[j]]
    require(len(triangles) == 876, "black triangle count")
    common = [len(black[i] & black[j]) for i, j in combinations(vertices, 2) if j in black[i]]
    require((min(common), max(common)) == (5, 10), "black edge codegrees")
    print("black triangles", len(triangles), "common neighbours of 33 and 34",
          sorted(black[33] & black[34]))

    # For an otherwise unchanged witness, a recolouring can only create
    # a forbidden copy containing the recoloured edge in its new colour.
    legal = Counter()
    for i, j in combinations(vertices, 2):
        for colour, graph in adj.items():
            if matrix[i][j] == colour:
                continue
            if colour == "3":
                fails = any(y in black[x] for x, y in combinations(black[i] & black[j], 2))
            else:
                fails = any(graph[x] & graph[j] for x in graph[i])
            if not fails:
                legal[matrix[i][j] + colour] += 1
    require(legal == {"03": 7, "13": 7, "23": 7, "30": 8, "31": 8, "32": 8},
            "single-edge changes")
    print("valid single-edge changes", sum(legal.values()))

    # Bit t means that black triangle t misses the proposed neighbour set.
    missed = []
    for colour in "012":
        graph = adj[colour]
        degrees = Counter(map(len, graph))
        require(degrees == {3: 1, 4: 7, 5: 21, 6: 6}, "degree distribution")
        codegrees = Counter(len(s & t) for s, t in combinations(graph, 2))
        require(codegrees == {0: 250, 1: 345}, "cycle colour codegrees")
        compatible = [{y for y in vertices if x != y and graph[x].isdisjoint(graph[y])}
                      for x in vertices]
        choices = list(maximal_sets(vertices, compatible))
        require(Counter(map(len, choices)) == {3: 99, 4: 119, 5: 10}, "maximal sets")
        print("colour", colour, "maximal neighbour sets", len(choices))
        missed.append([sum(1 << t for t, tri in enumerate(triangles) if tri.isdisjoint(s))
                       for s in choices])
    residual = min(((a & b) & c).bit_count()
                   for a in missed[0] for b in missed[1] for c in missed[2])
    require(residual == 48, "extension minimum")
    print("minimum black triangles left uncovered", residual)


if __name__ == "__main__":
    main()
