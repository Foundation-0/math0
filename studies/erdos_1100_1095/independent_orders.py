"""Enumerate strict orders on one through five atoms by cutting a simplex.

Write coordinates in increasing order and use their successive gaps from zero
as coordinates. A common scaling puts these gaps in the open unit simplex.
Every subset comparison cancels to a ternary normal, whose suffix sums
give its coefficients in gap coordinates. Only mixed signs cut the interior.

Keep each chamber closure as vertices in integer homogeneous coordinates.
When a new plane separates two vertices, the edge between them contributes
an intersection vertex exactly when no third vertex lies on every constraint
tight at both ends. Indeed those tight constraints cut out the smallest
face containing both vertices. Its vertex set has size two exactly for an
edge. Cutting the polytope retains the vertices on each closed side and
adds these intersections. The sum of the resulting rays gives an interior
point because every bounding inequality is strict at some vertex.
"""

from itertools import accumulate, combinations, product
from math import gcd


# Positive signs on any three of these comparisons force a negative fourth.
# No two rows add to a ternary vector. Each three-row subsystem has a
# strict witness below, indexed by the omitted row.
TRADE = (
    (-1, -1, -1, 0, 1),
    (-1, 1, 1, -1, 0),
    (1, -1, 1, 1, -1),
    (1, 1, -1, 0, 0),
)
WITNESSES = (
    (3, 8, 10, 12, 16),
    (3, 6, 8, 15, 19),
    (2, 6, 7, 10, 20),
    (1, 4, 12, 14, 20),
)


def _dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def _order(coordinates):
    pairs = sorted((_dot(mask, coordinates), mask)
                   for mask in product((0, 1), repeat=len(coordinates)))
    if any(a == b for (a, _), (b, _) in zip(pairs, pairs[1:])):
        raise ValueError("subset tie at a strict representative")
    return tuple(mask for _, mask in pairs)


def _planes(k):
    seen = set()
    if k == 5:
        for row in TRADE:
            seen.add(row)
            yield tuple(accumulate(row[::-1]))[::-1]
    for row in product((-1, 0, 1), repeat=k):
        normal = tuple(accumulate(row[::-1]))[::-1]
        if (min(normal) < 0 < max(normal) and row not in seen
                and tuple(-x for x in row) not in seen):
            seen.add(row)
            yield normal


def _cut(vertices, normal, flag):
    tight = {}
    sides = ({}, {})
    values = {}
    for ray, active in vertices.items():
        value = _dot(normal, ray)
        if value:
            sides[value > 0][ray] = active
            values[ray] = value
        else:
            tight[ray] = active | flag
    negative, positive = sides
    for a, b in product(negative, positive):
        common = negative[a] & positive[b]
        if any(c != a and c != b and mask & common == common
               for c, mask in vertices.items()):
            continue
        point = tuple(values[b] * x - values[a] * y for x, y in zip(a, b))
        scale = gcd(*point)
        tight[tuple(x // scale for x in point)] = common | flag
    for side in sides:
        if side:
            yield side | tight


def _chambers(k):
    simplex = {}
    for i in range(k):
        ray = tuple(int(i == j) for j in range(k))
        simplex[ray] = (1 << k) - 1 - (1 << i)
    cells = [simplex]
    for index, normal in enumerate(_planes(k), start=k):
        cells = [child for cell in cells for child in _cut(cell, normal, 1 << index)]
    for cell in cells:
        gaps = tuple(map(sum, zip(*cell)))
        if min(gaps) <= 0:
            raise ValueError("outside the ordered simplex")
        yield tuple(accumulate(gaps))


def check():
    """Return the number of verified claims, raising ValueError on failure."""
    if any(map(sum, zip(*TRADE))):
        raise ValueError("the four unit Farkas multipliers do not cancel")
    if any(all(abs(x + y) <= 1 for x, y in zip(a, b))
           for a, b in combinations(TRADE, 2)):
        raise ValueError("a pair of rows reduces to a ternary comparison")
    checks = 2
    for i, coordinates in enumerate(WITNESSES):
        _order(coordinates)
        if min(coordinates) <= 0 or any(x >= y for x, y in zip(coordinates, coordinates[1:])):
            raise ValueError("invalid trade witness")
        if any(_dot(row, coordinates) <= 0 for j, row in enumerate(TRADE) if i != j):
            raise ValueError("failed three-row witness")
        checks += 3

    targets = ((1, 1), (1, 2), (2, 4), (14, 7), (516, 13))
    signs = set()
    for k, (count, maximum) in enumerate(targets, 1):
        orders = set()
        best = 0
        for coordinates in _chambers(k):
            order = _order(coordinates)
            if order in orders:
                raise ValueError("duplicate strict order")
            orders.add(order)
            if k == 5:
                signs.add(tuple(_dot(row, coordinates) > 0 for row in TRADE))
            best = max(best, sum(_dot(a, b) == 0 for a, b in zip(order, order[1:])))
            checks += 3  # positive gaps, no subset tie, new order
        if len(orders) != count or best != maximum:
            raise ValueError(f"census mismatch at {k} atoms")
        checks += 2
    if signs != {s for s in product((False, True), repeat=4) if any(s) and not all(s)}:
        raise ValueError("the first four cuts must realise exactly the mixed signs")
    return checks + 1


if __name__ == "__main__":
    print(check())
