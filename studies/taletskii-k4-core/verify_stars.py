"""Outward-rounded joint occupancy bounds for the four-copy operation."""

from itertools import combinations_with_replacement
from math import prod

SCALE = 500
DEPTH = 10


def round_ratio(n, d, upper):
    return (n + d - 1) // d if upper else n // d


def frontier(pairs, upper):
    """Discard only points dominated coordinatewise in the indicated direction."""
    keep = []
    limit = -1 if upper else SCALE + 1
    for x, y in sorted(pairs, reverse=upper):
        if (upper and y > limit) or (not upper and y < limit):
            keep.append((x, y))
            limit = y
    return keep


def extend(products, children, upper):
    """Adjoin a child via a product of the two vacancy probabilities."""
    return frontier(
        ((round_ratio(x * (SCALE - u), SCALE, upper),
          round_ratio(y * (SCALE - v), SCALE, upper))
         for x, y in products for u, v in children),
        upper,
    )


def occupancies(products, leaves, upper):
    return [
        (round_ratio(SCALE*x, SCALE+x, upper),
         round_ratio(SCALE*y, (SCALE << leaves)+y, upper))
        for x, y in products
    ]


def layer(children, upper):
    products = [(SCALE, SCALE)]
    result = []
    for count in range(4):
        if count:
            products = extend(products, children, upper)
        result.extend(occupancies(products, 3 - count, upper))
    return frontier(result, upper)


def upper_hull(pairs):
    """Every discarded point is below a segment or dominated by one vertex."""
    points = []
    for x, y in frontier(pairs, True):
        while len(points) >= 2:
            a, b = points[-2]
            c, d = points[-1]
            if (a-x)*(d-y) > (b-y)*(c-x):
                break
            points.pop()
        points.append((x, y))
    return points


def gap(points):
    return (2 * (SCALE**4 + prod(SCALE - x for x, _ in points))
            - prod(SCALE + y for _, y in points)
            - prod(SCALE - y for _, y in points))


def verify():
    lower, upper = [(0, 0)], [(SCALE//2, SCALE//2)]
    if SCALE % 2:
        raise ValueError("boundary rounding")
    for _ in range(DEPTH - 1):
        lower, upper = layer(upper, False), layer(lower, True)
    products = [(SCALE, SCALE)]
    for degree in range(4):
        if degree:
            products = extend(products, lower, True)
        points = occupancies(products, 4 - degree, True)
        hull = upper_hull(points)
        # Explicitly confirm domination by convex combinations of retained points.
        for x, y in points:
            if any(a >= x and b >= y for a, b in hull):
                continue
            if not any(a >= x >= c and (a-c)*y <= (x-c)*b + (a-x)*d
                       for (a, b), (c, d) in zip(hull, hull[1:])):
                raise ValueError(("uncovered", x, y))
        minimum = min(gap(row) for row in combinations_with_replacement(hull, 4))
        if minimum <= 0:
            raise ValueError(("nonpositive", degree, minimum))
        print(f"Degree {degree}, hull size {len(hull)}, minimum scaled gap {minimum}")


if __name__ == "__main__":
    verify()
