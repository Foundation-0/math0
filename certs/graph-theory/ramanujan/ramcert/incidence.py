"""Exact elimination of the edge equations x_i + x_j = 0."""
from dataclasses import dataclass

from .graphs import check_simple, edges


@dataclass(frozen=True)
class Kernel:
    components: int
    rank: int
    basis: tuple[tuple[int, ...], ...]


def kernel(g):
    """Eliminate one variable along each tree edge, with unit pivots.

    A chord either leaves the free variable alone or contributes a pivot
    of magnitude two. Each surviving variable gives one integer basis vector.
    """
    check_simple(g)
    n = len(g)
    signs = [0]*n
    basis = []
    count = 0
    for root in range(n):
        if signs[root]:
            continue
        count += 1
        signs[root] = 1
        order = [root]
        free = True
        for i in order:
            row = g[i]
            while row:
                bit = row & -row
                row ^= bit
                j = bit.bit_length()-1
                if not signs[j]:
                    signs[j] = -signs[i]
                    order.append(j)
                elif signs[j] == signs[i]:
                    free = False
        if free:
            v = [0]*n
            for i in order:
                v[i] = signs[i]
            basis.append(tuple(v))
    return Kernel(count, n-len(basis), tuple(basis))


def energy(g, x, *, unsigned=True):
    """Quadratic form of the unsigned or oriented incidence Gram matrix."""
    check_simple(g)
    if len(x) != len(g):
        raise ValueError("wrong number of coordinates")
    return sum((x[i] + (x[j] if unsigned else -x[j]))**2 for i, j in edges(g))
