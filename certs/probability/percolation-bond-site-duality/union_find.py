"""Independent crossing enumeration by union–find on a strip."""

from functools import cache


def enumerate_strip(n):
    """Return the entire labelled truth table and its rank polynomial.

    Wire the left and right sides separately to vertices 0 and 1. Sweep
    from right to left. Each interior column is a consecutive block of n
    vertex labels. The last edge visited is bit 0 of a configuration.
    """
    edges = []
    previous = [0] * n
    for column in range(1, n + 1):
        if column == n:
            current = [1] * n
        else:
            start = 2 + (column - 1) * n
            current = list(range(start, start + n))
        edges.extend(zip(previous, current))
        if column != n:
            edges.extend(zip(current, current[1:]))
        previous = current

    # The smallest label represents each set, so deleting a suffix preserves
    # the representative of every surviving vertex. Both terminals survive.
    prefix = [2]
    for a, b in edges:
        prefix.append(max(prefix[-1], a + 1, b + 1))

    @cache
    def visit(remaining, parent):
        if remaining == 0:
            connected = int(parent[0] == parent[1])
            return connected, (connected,)

        index = remaining - 1
        u, v = edges[index]
        left, right = sorted((parent[u], parent[v]))
        kept = parent[:prefix[index]]
        merged = tuple(left if root == right else root for root in kept)
        closed, low = visit(index, kept)
        opened, high = visit(index, merged)
        # Every suffix has two distinct entries, even for redundant edges.
        table = closed | (opened << (1 << index))
        counts = tuple(a + b for a, b in zip(low + (0,), (0,) + high))
        return table, counts

    result = visit(len(edges), tuple(range(prefix[-1])))
    visit.cache_clear()
    return result
