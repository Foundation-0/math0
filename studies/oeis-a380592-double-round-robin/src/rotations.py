"""Fixed schedules under independent rotations of blocks of teams."""

from collections import Counter
from functools import cache
from itertools import product
from math import comb


def blocks(n, p):
    """Read the base p digits as counts of blocks with size a power of p."""
    sizes = []
    unit = 1
    while n:
        n, digit = divmod(n, p)
        sizes.extend([unit] * digit)
        unit *= p
    return tuple(reversed(sizes))


@cache
def cross_games(sizes):
    """Enumerate the two ordered fixture orbits against each other block."""
    first, *rest = sizes
    points = ((3, 0), (1, 1), (0, 3))
    options = Counter()
    for games in product(points, repeat=2 * len(rest)):
        own = 0
        others = []
        for j, count in enumerate(rest):
            (a, b), (c, d) = games[2*j:2*j+2]
            own += count * (a + d)
            others.append(first * (b + c))
        options[own, tuple(others)] += 1
    return options.items()


@cache
def fixed(sizes, needed):
    """Count fixed assignments exactly. Each coordinate is per team."""
    if not sizes:
        return 1
    size = sizes[0]
    rest = sizes[1:]
    total = 0
    cap = sum(rest)
    for (earned, awards), ways in cross_games(sizes):
        h = needed[0] - earned - 2 * (size - 1)
        if 0 <= h < size:
            child = tuple(x-y for x, y in zip(needed[1:], awards))
            if all(0 <= x <= 6*(cap-b)+3*(b-1) for x, b in zip(child, rest)):
                total += ways * comb(size-1, h) * 2**h * fixed(rest, child)
    return total


def checks(n):
    for p in (2, 3, 5, 7, 11):
        if p <= n:
            sizes = blocks(n, p)
            for s in range(2*n-2, 3*n-2):
                yield p, s, fixed(sizes, (s,) * len(sizes))


if __name__ == "__main__":
    for teams in range(2, 13):
        for prime, score, value in checks(teams):
            print(teams, prime, score, value)
