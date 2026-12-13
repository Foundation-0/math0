"""Recover crossing histograms from the paths alone, independent of grid floods."""

from functools import cache
from hashlib import sha256
from math import comb


def simple_paths(n):
    """Trim crossings to start at their last visit to the left boundary and
    end on first reaching the right. Erase loops to get simple witnesses.
    """
    paths = set()

    def extend(x, y, visited, mask):
        if x == n:
            paths.add(mask)
            return
        for a, b in ((x+1, y), (x-1, y), (x, y-1), (x, y+1)):
            if not (1 <= a <= n and 0 <= b < n) or (a, b) in visited:
                continue
            if x == a:
                e = (x-1)*(2*n-1) + n + min(y, b)
            else:
                e = min(x, a)*(2*n-1) + y
            extend(a, b, visited | {(a, b)}, mask | (1 << e))

    for y in range(n):
        extend(0, y, set(), 0)
    return tuple(sorted(paths))


def restrict(paths, edge):
    """Fix one bond and compact all higher bit positions. If the bond is
    closed discard paths containing it. If open, omit it from every path.
    """
    bit = 1 << edge
    off, on = set(), set()
    for path in paths:
        rest = (path % bit) + (path // (2*bit))*bit
        if not path & bit:
            off.add(rest)
        on.add(rest)
    return tuple(sorted(off)), tuple(sorted(on))


def derive(n):
    """A state crosses if it contains some path. The empty path succeeds
    unconditionally, while an empty family has no successful states.
    """
    m = 2*n*(n-1) + 1
    paths = simple_paths(n)

    @cache
    def render(bits, family):
        if not family:
            return 0
        if family[0] == 0:
            return (1 << (1 << bits)) - 1
        low, high = restrict(family, bits-1)
        return render(bits-1, low) | (render(bits-1, high) << (1 << (bits-1)))

    raw = render(m, paths).to_bytes((2**m + 7)//8, "little")
    render.cache_clear()

    @cache
    def rank(bits, family):
        if not family:
            return (0,) * (bits+1)
        if family[0] == 0:
            return tuple(comb(bits, j) for j in range(bits+1))
        low, high = restrict(family, bits-1)
        a = rank(bits-1, low) + (0,)
        b = (0,) + rank(bits-1, high)
        return tuple(x+y for x, y in zip(a, b))

    counts = list(rank(m, paths))
    pivots = []
    for i in range(m):
        off, on = restrict(paths, i)
        # Every closed-edge success survives opening, so the difference
        # counts states which require this edge, by weight on the others.
        a, b = rank(m-1, off), rank(m-1, on)
        pivots.append([y-x for x, y in zip(a, b)])
    rank.cache_clear()
    return counts, sha256(raw).hexdigest(), pivots
