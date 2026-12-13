"""Closed-form witnesses constructed independently of the matching verifier."""

from copy import deepcopy


def _balanced(k, degree):
    # Circular bands include the diagonal, a perfect matching.
    graph = [[i, k + (i + j) % k] for i in range(k) for j in range(degree)]
    base = dict(n=2 * k, edges=graph, left=list(range(k)),
                matching=[[i, k + i] for i in range(k)])
    yield dict(kind="hall", **deepcopy(base))
    yield dict(kind="konig", cover=list(range(k, 2 * k)), **base)


def _deficient(k, size, defect):
    # The first size left vertices share exactly size - defect neighbors.
    width = size - defect
    graph = [[i, k + j] for i in range(k) for j in range(width if i < size else k)]
    base = dict(n=2 * k, edges=graph, left=list(range(k)))
    neighbors = list(range(k, k + width))
    yield dict(kind="hall_obstruction", subset=list(range(size)), neighbors=neighbors[:],
               **deepcopy(base))
    cover = neighbors + list(range(size, k))
    matching = [[i, k + i] for i in range(k) if i < width or i >= size]
    yield dict(kind="konig", matching=matching, cover=cover, **base)


def _petersen(k):
    # Generalized Petersen graph G(k, 2). The spokes alone are a perfect matching.
    spokes = [[i, k + i] for i in range(k)]
    graph = ([[i, (i + 1) % k] for i in range(k)] + spokes
             + [[k + i, k + (i + 2) % k] for i in range(k)])
    return dict(kind="tutte_berge", n=2 * k, edges=graph, matching=[e[:] for e in spokes],
                barrier=[], odd=[], even=[list(range(2 * k))])


def _blossoms(hubs, lengths):
    # Each hub can absorb the exposed vertex of one odd component. An extra
    # pair makes parity errors observable even when the odd count looks right.
    barrier = list(range(hubs))
    graph, matching, odd = [], [], []
    start = hubs
    for i, length in enumerate(lengths):
        cycle = list(range(start, start + length))
        odd.append(cycle)
        if length > 1:
            graph.extend([u, v] for u, v in zip(cycle, cycle[1:] + cycle[:1]))
        graph.extend([j, start] for j in barrier)
        if i < hubs:
            matching.append([i, start])
        matching.extend([u, u + 1] for u in cycle[1::2])
        start += length
    pair = [start, start + 1]
    graph.extend([[0, start], pair[:]])
    matching.append(pair[:])
    return dict(kind="tutte_berge", n=start + 2, edges=graph, matching=matching,
                barrier=barrier, odd=odd, even=[pair])


def _cycle(n):
    component = [list(range(n))]
    return dict(kind="fractional", n=n, edges=[[i, (i + 1) % n] for i in range(n)],
                matching=[[i, i + 1] for i in range(0, n - 1, 2)], barrier=[],
                odd=component if n % 2 else [], even=[] if n % 2 else component,
                weights=["1/2"] * n, prices=["1/2"] * n)


def records():
    for k, degree in ((4, 2), (1, 1), (7, 3), (12, 12)):
        yield from _balanced(k, degree)
    for k, size, defect in ((5, 3, 1), (1, 1, 1), (7, 5, 2), (12, 8, 5)):
        yield from _deficient(k, size, defect)
    yield _blossoms(1, [3, 5, 7])
    yield _blossoms(1, [1, 1, 1])
    yield _blossoms(2, [3, 3, 5, 1, 7, 9])
    yield _petersen(5)
    yield _petersen(11)
    for n in range(3, 9):
        yield _cycle(n)
