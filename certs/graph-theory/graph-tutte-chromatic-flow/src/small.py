"""Exhaustive regression checks on labelled multigraphs with at most four edges."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb

import activity
import deletion
from enumerate_maps import all_flows, colourings, edge_colourings, flows


def _rank(n, edges):
    # Rows of the reflexive transitive closure coincide within each component.
    reach = [1 << v for v in range(n)]
    for u, v in edges:
        reach[u] |= 1 << v
        reach[v] |= 1 << u
    for mid in range(n):
        for u in range(n):
            if reach[u] & (1 << mid):
                reach[u] |= reach[mid]
    return n - len(set(reach))


def _rank_sum(n, edges):
    full = _rank(n, edges)
    terms = Counter()
    for size in range(len(edges) + 1):
        for subset in combinations(edges, size):
            rank = _rank(n, subset)
            a, b = full - rank, size - rank
            # Expand (x-1)^a (y-1)^b, counting equal edge occurrences separately.
            for i in range(a + 1):
                for j in range(b + 1):
                    sign = (-1) ** (a - i + b - j)
                    terms[i, j] += sign * comb(a, i) * comb(b, j)
    return {key: value for key, value in terms.items() if value}


def _orientations(edges):
    yield edges
    flipped = []
    reverse = True
    for u, v in edges:
        flipped.append((v, u) if reverse else (u, v))
        if u != v:
            reverse = not reverse
    if tuple(flipped) != edges:
        yield tuple(flipped)


def _check_maps(n, edges, k):
    case = (n, edges, k)
    palette = range(k)
    proper = {
        colours for colours in product(palette, repeat=n)
        if all(colours[u] != colours[v] for u, v in edges)
    }
    count, first = colourings(n, edges, k)
    if count != len(proper) or (first is None and proper) or (
            first is not None and tuple(first) not in proper):
        raise ValueError(f"vertex colouring mismatch for {case}")

    # Each vertex-colour incidence must occur at most once.
    m = len(edges)
    edge_count = sum(
        len({(v, c) for edge, c in zip(edges, labels) for v in edge}) == 2 * m
        for labels in product(palette, repeat=m)
    )
    if edge_colourings(n, edges, k) != edge_count:
        raise ValueError(f"edge colouring mismatch for {case}")

    incidence = [[(v == tail) - (v == head) for tail, head in edges] for v in range(n)]
    valid = {
        labels for labels in product(range(1, k), repeat=m)
        if all(sum(a * b for a, b in zip(row, labels)) % k == 0 for row in incidence)
    }
    witnesses = list(all_flows(n, edges, k))
    expected = (len(valid), witnesses[0] if witnesses else None)
    if (set(map(tuple, witnesses)) != valid or len(witnesses) != len(valid)
            or flows(n, edges, k) != expected):
        raise ValueError(f"flow mismatch for {case}")


def run():
    """Return the number of edge multisets checked, including empty graphs."""
    tested = 0
    for n in range(1, 4):
        pairs = tuple(combinations_with_replacement(range(n), 2))
        for m in range(5):
            for edges in combinations_with_replacement(pairs, m):
                expected = _rank_sum(n, edges)
                if deletion.tutte(n, edges) != expected:
                    raise ValueError(f"deletion-contraction mismatch for {n}, {edges}")
                for order in sorted(set(permutations(edges))):
                    if activity.tutte(n, order) != expected:
                        raise ValueError(f"activity mismatch for {n}, {order}")
                for oriented in _orientations(edges):
                    for k in range(1, 6):
                        _check_maps(n, oriented, k)
                tested += 1
    return tested
