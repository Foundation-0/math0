"""A weight-preserving bijection between disjoint lattice paths and tableaux."""

from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement

import schur


@cache
def _choices(n, i, width):
    """Choose the positions of the east steps among all unit steps of path i."""
    routes = []
    length = width + n - 1
    for east in combinations(range(length), width):
        x, y = -i, 1
        vertices = [(x, y)]
        for step in range(length):
            if step in east:
                x += 1
            else:
                y += 1
            vertices.append((x, y))
        routes.append(tuple(vertices))
    return routes


def families(n, shape):
    """Extend a family using only the condition on vertices."""
    options = [_choices(n, i, width) for i, width in enumerate(shape, 1)]

    def extend(paths, occupied):
        if len(paths) == len(options):
            yield paths
            return
        for route in options[len(paths)]:
            if occupied.isdisjoint(route):
                yield from extend(paths + (route,), occupied.union(route))

    yield from extend((), set())


def read(n, shape, family):
    """Record the heights of east steps from left to right."""
    if len(family) != len(shape):
        raise ValueError("wrong number of paths")
    occupied = set()
    rows = []
    for i, (route, width) in enumerate(zip(family, shape), 1):
        if not route or route[0] != (-i, 1) or route[-1] != (width - i, n):
            raise ValueError("wrong path endpoints")
        if not occupied.isdisjoint(route):
            raise ValueError("shared vertex")
        occupied.update(route)
        row = []
        for (x, y), (u, v) in zip(route, route[1:]):
            if (u, v) == (x + 1, y):
                row.append(y)
            elif (u, v) != (x, y + 1):
                raise ValueError("invalid path step")
        rows.append(tuple(row))
    return tuple(rows)


def encode(n, shape, rows):
    """Recover a family from the multiplicities in each semistandard row."""
    if tuple(map(len, rows)) != shape:
        raise ValueError("incorrect tableau shape")
    paths = []
    for i, row in enumerate(rows, 1):
        if any(letter < 1 or letter > n for letter in row):
            raise ValueError("letter outside alphabet")
        if any(a > b for a, b in zip(row, row[1:])):
            raise ValueError("row decreases")
        if i > 1 and any(a >= b for a, b in zip(rows[i - 2], row)):
            raise ValueError("column fails strictness")
        x = -i
        route = []
        for height in range(1, n + 1):
            route.append((x, height))
            for _ in range(row.count(height)):
                x += 1
                route.append((x, height))
        paths.append(tuple(route))
    return tuple(paths)


def _certify(n, shape):
    seen = set()
    weights = Counter()
    for family in families(n, shape):
        rows = read(n, shape, family)
        if rows in seen or encode(n, shape, rows) != family:
            raise ValueError("path inverse or uniqueness failed")
        seen.add(rows)
        counts = tuple(sum(row.count(k) for row in rows) for k in range(1, n + 1))
        weights[counts] += 1
    # Injectivity plus equality with the independently enumerated weight
    # classes gives surjectivity, including when both sets are empty.
    if not dict(weights) == schur.tableaux(n, shape) == schur.jacobi_trudi(n, shape):
        raise ValueError(f"path weight mismatch for {n=}, {shape=}")
    return dict(n=n, shape=shape, families=len(seen), terms=len(weights))


def certificates():
    shapes = [()]
    for height in range(1, 8):
        for parts in combinations_with_replacement(range(1, 8), height):
            if sum(parts) <= 7:
                shapes.append(parts[::-1])
    if len(shapes) != 45:
        raise ValueError("incomplete path shape coverage")
    return {"paths": [_certify(n, s) for n in range(1, 6) for s in shapes]}


def mutations():
    upper = ((-1, 1), (0, 1), (0, 2))
    lower = ((-2, 1), (-1, 1), (-1, 2))
    tests = [
        (read, (1, 1), (upper, lower), "shared vertex"),
        (read, (1,), (upper[:2],), "wrong path endpoints"),
        (read, (1,), (upper[::2],), "invalid path step"),
        (read, (1,), (), "wrong number of paths"),
        (encode, (1,), ((1, 2),), "incorrect tableau shape"),
        (encode, (1,), ((3,),), "letter outside alphabet"),
        (encode, (2,), ((2, 1),), "row decreases"),
        (encode, (1, 1), ((1,), (1,)), "column fails strictness"),
    ]
    for operation, shape, corrupted, reason in tests:
        try:
            operation(2, shape, corrupted)
        except ValueError as error:
            if str(error) != reason:
                raise
        else:
            raise ValueError(f"surviving path mutation for {reason}")
    return len(tests)
