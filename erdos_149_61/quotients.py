"""Exact clique and stable set constraints on quotients of order at most eight."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product


def extensions(b, k):
    """Extend a labelled b-cycle by k vertices, allowing repeated neighbours."""
    masks = range(1 << b)
    # Each table sends a set of cycle neighbours through one dihedral symmetry.
    tables = []
    for start in range(b):
        for step in (1, -1):
            perm = [(start + step * j) % b for j in range(b)]
            tables.append([sum(((s >> i) & 1) << perm[i] for i in range(b)) for s in masks])

    pairs = list(combinations(range(b, b + k), 2))
    for rows in combinations_with_replacement(masks, k):
        if any(tuple(sorted(tab[r] for r in rows)) < rows for tab in tables):
            continue
        base = [(1 << ((i + 1) % b)) | (1 << ((i - 1) % b)) for i in range(b)] + list(rows)
        for j, r in enumerate(rows, b):
            for i in range(b):
                if (r >> i) & 1:
                    base[i] |= 1 << j
        # Include every choice even when equal rows permit further symmetries.
        for bits in range(1 << len(pairs)):
            graph = base.copy()
            for t, (i, j) in enumerate(pairs):
                if (bits >> t) & 1:
                    graph[i] |= 1 << j
                    graph[j] |= 1 << i
            yield graph


def maximal_cliques(graph):
    """Bron–Kerbosch search with bit masks for the three sets."""
    found = []

    def visit(chosen, candidates, excluded):
        if not (candidates | excluded):
            found.append(chosen)
        while candidates:
            bit = candidates & -candidates
            candidates ^= bit
            neighbours = graph[bit.bit_length() - 1]
            visit(chosen | bit, candidates & neighbours, excluded & neighbours)
            excluded |= bit

    visit(0, (1 << len(graph)) - 1, 0)
    return found


def positive_vertices(n, masks):
    """Solve every possible full rank tight system with positive coordinates."""
    rows = [[(mask >> j) & 1 for j in range(n)] + [1] for mask in masks]
    vertices = set()
    for basis in combinations(rows, n):
        # Eliminate without division. Each operation replaces a whole row.
        matrix = list(basis)
        for i in range(n):
            pivot = next((j for j in range(i, n) if matrix[j][i]), None)
            if pivot is None:
                break
            matrix[i], matrix[pivot] = matrix[pivot], matrix[i]
            top = matrix[i]
            for j, row in enumerate(matrix):
                if j != i and row[i]:
                    matrix[j] = [a * top[i] - b * row[i] for a, b in zip(row, top)]
        else:
            point = tuple(Fraction(row[-1], row[i]) for i, row in enumerate(matrix))
            if min(point) > 0 and all(
                sum(v for v, bit in zip(point, row) if bit) <= 1 for row in rows
            ):
                vertices.add(point)
    return vertices


def verify_powers(products):
    """Bound each sum at log base four of five by integer comparisons."""
    if not 4**65 < 5**56:
        raise ValueError("invalid exponent comparison")
    bounds = {
        Fraction(1, 6): 125,
        Fraction(1, 12): 56,
        Fraction(1, 3): 280,
        Fraction(1, 9): 79,
        Fraction(2, 9): 175,
    }
    for t, u in bounds.items():
        if not t**65 < Fraction(u, 1000) ** 56:
            raise ValueError(f"invalid upper bound for {t}")
    equality = (Fraction(1, 4),) * 5
    if products[equality] != 1:
        raise ValueError("missing or repeated equality case")
    for row in products:
        if row != equality and sum(bounds[t] for t in row) > 1000:
            raise ValueError(f"insufficient precision for {row}")


def compute():
    census = []
    products = Counter()
    for b in (5, 7):
        for k in range(9 - b):
            n = b + k
            tested = enough = positive = 0
            for graph in extensions(b, k):
                tested += 1
                complement = [
                    ((1 << n) - 1) ^ (1 << i) ^ neighbours
                    for i, neighbours in enumerate(graph)
                ]
                cliques = maximal_cliques(graph)
                stable = maximal_cliques(complement)
                if min(len(cliques), len(stable)) < n:
                    continue
                enough += 1
                # Exchanging the systems leaves every product unchanged.
                first, second = sorted((cliques, stable), key=len)
                xs = positive_vertices(n, first)
                if not xs:
                    continue
                ys = positive_vertices(n, second)
                if ys:
                    positive += 1
                for x, y in product(xs, ys):
                    products[tuple(sorted(u * v for u, v in zip(x, y)))] += 1
            census.append([b, k, tested, enough, positive])
    verify_powers(products)
    return {
        "census": census,
        "products": [[list(map(str, row)), count] for row, count in sorted(products.items())],
    }


if __name__ == "__main__":
    print(compute())
