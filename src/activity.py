"""Tutte coefficients from fundamental cuts and cycles in an ordered graph."""

from itertools import combinations


def _rank(n, edges):
    # Count the descendants in a full graph traversal, omitting each root.
    adjacency = [set() for _ in range(n)]
    for u, v in edges:
        adjacency[u].add(v)
        adjacency[v].add(u)
    unseen = set(range(n))
    rank = 0
    while unseen:
        queue = [unseen.pop()]
        for u in queue:
            children = adjacency[u] & unseen
            rank += len(children)
            unseen.difference_update(children)
            queue.extend(children)
    return rank


def _paths(n, candidate):
    """Label vertices by root-path edge masks, rejecting cyclic candidates."""
    incident = [[] for _ in range(n)]
    for u, v, bit in candidate:
        incident[u].append((v, bit))
        incident[v].append((u, bit))

    path = [None] * n
    for root in range(n):
        if path[root] is not None:
            continue
        path[root] = 0
        stack = [(root, 0)]
        while stack:
            u, incoming = stack.pop()
            for v, bit in incident[u]:
                if bit == incoming:
                    continue
                if path[v] is not None:
                    return None
                path[v] = path[u] | bit
                stack.append((v, bit))
    return path


def tutte(n, edges):
    """Enumerate maximal spanning forests with earlier edges ordered first."""
    edges = tuple(edges)
    ordered = [(u, v, 1 << i) for i, (u, v) in enumerate(edges)]
    eligible = [edge for edge in ordered if edge[0] != edge[1]]
    histogram = {}
    for basis in combinations(eligible, _rank(n, edges)):
        paths = _paths(n, basis)
        if paths is None:
            continue
        chosen = sum(bit for _, _, bit in basis)
        internal = chosen
        external = 0
        for u, v, bit in ordered:
            if chosen & bit:
                continue
            # The symmetric difference of root paths is the fundamental
            # cycle minus its chord. For a loop the difference is empty.
            cycle_path = paths[u] ^ paths[v]
            earlier = bit - 1
            if not (cycle_path & earlier):
                external += 1
            # This chord crosses the fundamental cut of each path edge.
            # Every later edge on the path loses internal activity.
            internal &= ~(cycle_path & ~earlier)
        powers = (internal.bit_count(), external)
        histogram[powers] = histogram.get(powers, 0) + 1
    return histogram
