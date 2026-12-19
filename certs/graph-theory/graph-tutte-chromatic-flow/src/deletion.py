"""Tutte coefficients by deletion and contraction of single edge occurrences."""

from functools import cache


def _reachable(n, edges, start, end):
    neighbours = [[] for _ in range(n)]
    for u, v in edges:
        neighbours[u].append(v)
        neighbours[v].append(u)
    seen = {start}
    pending = [start]
    while pending:
        for v in neighbours[pending.pop()]:
            if v == end:
                return True
            if v not in seen:
                seen.add(v)
                pending.append(v)
    return False


def tutte(n, edges):
    """Return {(x exponent, y exponent): multiplicity}, ignoring isolates."""
    @cache
    def solve(graph):
        if not graph:
            return {(0, 0): 1}

        a, b = graph[-1]
        rest = graph[:-1]
        if a == b:
            return {(i, j + 1): c for (i, j), c in solve(rest).items()}

        # Identify b with a and leave the unused vertex slot isolated.
        merged = []
        for u, v in rest:
            u = a if u == b else u
            v = a if v == b else v
            merged.append((min(u, v), max(u, v)))
        contracted = solve(tuple(sorted(merged)))
        if not _reachable(n, rest, a, b):
            return {(i + 1, j): c for (i, j), c in contracted.items()}

        result = contracted.copy()
        for powers, c in solve(rest).items():
            result[powers] = result.get(powers, 0) + c
        return result

    initial = tuple(sorted((min(u, v), max(u, v)) for u, v in edges))
    result = solve(initial)
    solve.cache_clear()
    return result
