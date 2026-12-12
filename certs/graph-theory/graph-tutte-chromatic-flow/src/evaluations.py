"""Direct counts for the five evaluations, independent of either polynomial."""

from itertools import product


def _join(parent, u, v):
    while u != parent[u]:
        u = parent[u]
    while v != parent[v]:
        v = parent[v]
    if u == v:
        return False
    parent[u] = v
    return True


def _determinant(matrix):
    """Bareiss elimination on a positive definite principal minor."""
    size = len(matrix)
    if size == 0:
        return 1
    previous = 1
    for k in range(size - 1):
        pivot = matrix[k][k]
        if pivot <= 0:
            raise ArithmeticError("nonpositive reduced Laplacian pivot")
        for i in range(k + 1, size):
            for j in range(k + 1, size):
                numerator = pivot * matrix[i][j] - matrix[i][k] * matrix[k][j]
                matrix[i][j], remainder = divmod(numerator, previous)
                if remainder:
                    raise ArithmeticError("inexact Bareiss division")
        previous = pivot
    return matrix[-1][-1]


def _acyclic(n, arcs):
    """Kahn's algorithm counts parallel arcs separately and retains loops."""
    outgoing = [[] for _ in range(n)]
    indegree = [0] * n
    for u, v in arcs:
        outgoing[u].append(v)
        indegree[v] += 1
    order = [u for u, degree in enumerate(indegree) if degree == 0]
    for u in order:
        for v in outgoing[u]:
            indegree[v] -= 1
            if indegree[v] == 0:
                order.append(v)
    return len(order) == n


def counts(n, edges):
    """For disconnected graphs, trees and connectivity apply per component."""
    edges = tuple(edges)
    parent = list(range(n))
    laplacian = [[0] * n for _ in range(n)]
    for u, v in edges:
        _join(parent, u, v)
        if u != v:
            laplacian[u][u] += 1
            laplacian[v][v] += 1
            laplacian[u][v] -= 1
            laplacian[v][u] -= 1

    # Remove one row and column per component, including each isolate.
    keep = [v for v in range(n) if v != parent[v]]
    trees = _determinant([[laplacian[i][j] for j in keep] for i in keep])
    bases = forests = connected = subsets = 0
    for mask in range(1 << len(edges)):
        parent = list(range(n))
        rank = 0
        for i, (u, v) in enumerate(edges):
            if mask & (1 << i):
                rank += _join(parent, u, v)
        independent = rank == mask.bit_count()
        spanning = rank == len(keep)
        bases += independent and spanning
        forests += independent
        connected += spanning
        subsets += 1
    if bases != trees:
        raise ArithmeticError("matrix-tree determinant disagrees with subset count")

    choices = [((u, v), (v, u)) for u, v in edges]
    acyclic = sum(_acyclic(n, arcs) for arcs in product(*choices))
    return dict(trees=trees, forests=forests, connected=connected,
                subsets=subsets, acyclic=acyclic)
