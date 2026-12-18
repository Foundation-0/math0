"""Independent enumeration by minimum-degree extension and modular arithmetic."""

from fractions import Fraction
from functools import cache


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def extensions(graph):
    """Every graph arises by putting back a vertex of minimum degree."""
    n = len(graph)
    least = min(map(int.bit_count, graph))
    low = sum(1 << v for v, row in enumerate(graph) if row.bit_count() == least)
    for neighbours in range(1 << n):
        degree = neighbours.bit_count()
        if degree > least and (degree != least + 1 or neighbours & low != low):
            continue
        child = list(graph)
        for v in indices(neighbours):
            child[v] |= 1 << n
        yield (*child, neighbours)


def relabel(graph):
    # Ties can leave multiple isomorphic copies. We remove only identical graphs.
    codes = [1 << (4 * row.bit_count()) for row in graph]
    keys = [(codes[i], sum(codes[j] for j in indices(row))) for i, row in enumerate(graph)]
    order = sorted(range(len(graph)), key=keys.__getitem__)
    new = [0] * len(graph)
    for i, old in enumerate(order):
        new[old] = 1 << i
    return tuple(sum(new[j] for j in indices(graph[v])) for v in order)


def complement(graph):
    all_bits = (1 << len(graph)) - 1
    return tuple(all_bits ^ row ^ (1 << i) for i, row in enumerate(graph))


def maximal(graph):
    """Update maximal cliques when vertex i enters the induced prefix."""
    rows = [0]
    for i, nbr in enumerate(graph):
        new = set()
        keep = []
        for row in rows:
            part = row & nbr
            new.add(part)
            if part != row:
                keep.append(row)
        bit = 1 << i
        # A clique through i extends a maximal intersection with N(i).
        # Older maximal cliques survive precisely when they contain a nonneighbour of i.
        rows = keep + [t | bit for t in new if not any(t != u and t & u == t for u in new)]
    return rows


# Border a binary matrix A by [1,...,1], subtract this row from the
# doubled lower rows. Hadamard gives |det A| <= 9^(9/2)/2^8 < 77 at
# order eight. Pad smaller matrices by identities first. The same bound
# holds after replacing one column by ones. Thus all feasible positive
# coordinates are exactly recoverable modulo this prime (> 76^2).
PRIME = 65537


@cache
def residue_map():
    return {
        a * pow(b, -1, PRIME) % PRIME: Fraction(a, b)
        for b in range(1, 77)
        for a in range(1, b + 1)
    }


@cache
def equation(n, mask):
    return tuple((mask >> i) & 1 for i in range(n)) + (1,)


def positive_corners(n, rows):
    # Depth-first search over independent tight subsets, reducing each
    # candidate once against its predecessors. No ordering of pivots needed.
    solutions = set()
    table = residue_map()
    equations = [equation(n, row) for row in rows]
    basis = []

    def search(start):
        if len(basis) == n:
            point = [0] * n + [-1]
            for lead, vec in reversed(basis):
                entry = -sum(a * b for a, b in zip(vec, point)) % PRIME
                if entry not in table:
                    return
                point[lead] = entry
            coords = tuple(table[t] for t in point[:-1])
            if coords not in solutions and all(
                sum(coords[i] for i in indices(row)) <= 1 for row in rows
            ):
                solutions.add(coords)
            return
        for j in range(start, len(rows) - n + len(basis) + 1):
            vec = equations[j]
            for lead, old in basis:
                if scale := vec[lead]:
                    vec = tuple((u - scale * v) % PRIME for u, v in zip(vec, old))
            for k in range(n):
                if not vec[k]:
                    continue
                if vec[k] != 1:
                    inverse = pow(vec[k], -1, PRIME)
                    vec = tuple(u * inverse % PRIME for u in vec)
                basis.append((k, vec))
                search(j + 1)
                basis.pop()
                break

    search(0)
    return solutions


@cache
def upper(t):
    # Smallest millionth above or equal to t^(166/143).
    left, right = 0, 10**6
    target = t.numerator**166 * right**143
    factor = t.denominator**166
    while left + 1 < right:
        mid = (left + right) // 2
        if mid**143 * factor >= target:
            right = mid
        else:
            left = mid
    return right


def compute():
    """Return all product profiles of paired positive vertices at orders 2 to 8."""
    if 4**166 >= 5**143:
        raise ArithmeticError("invalid lower exponent")
    parents = {(0,)}
    products = set()
    for n in range(2, 9):
        children = set()
        for parent in parents:
            for graph in extensions(parent):
                if n < 8:
                    children.add(relabel(graph))
                # Swapping graph and complement preserves every product.
                if 2 * sum(map(int.bit_count, graph)) > n * (n - 1):
                    continue
                first = maximal(graph)
                if len(first) < n:
                    continue
                second = maximal(complement(graph))
                if len(second) < n:
                    continue
                if len(first) > len(second):
                    first, second = second, first
                xs = positive_corners(n, first)
                if not xs:
                    continue
                ys = positive_corners(n, second)
                for x in xs:
                    for y in ys:
                        row = tuple(sorted(a * b for a, b in zip(x, y)))
                        if row == (Fraction(1, 4),) * 5:
                            if any(v.bit_count() != 2 for v in graph) or any(
                                t != Fraction(1, 2) for t in x + y
                            ):
                                raise ArithmeticError("unexpected equality")
                        elif sum(map(upper, row)) >= 10**6:
                            raise ArithmeticError("insufficient power bound")
                        products.add(row)
        parents = children
    return [list(map(str, row)) for row in sorted(products)]


def paley_graph():
    from itertools import combinations

    squares = {i * i % 17 for i in range(1, 17)}
    graph = tuple(
        sum(1 << j for j in range(17) if (i - j) % 17 in squares) for i in range(17)
    )
    for side in (graph, complement(graph)):
        if max(map(int.bit_count, maximal(side))) != 3:
            raise ArithmeticError("unexpected Ramsey parameters")
    for six in combinations(range(17), 6):
        mask = sum(1 << i for i in six)
        if all((graph[i] & mask).bit_count() == 2 for i in six):
            raise ArithmeticError("induced 2-regular graph on six vertices")
    for block in range(64):
        if not 2 <= block.bit_count() < 6:
            continue
        for v in indices(63 ^ block):
            neighbours = (1 << ((v + 1) % 6)) | (1 << ((v - 1) % 6))
            if 0 < (neighbours & block).bit_count() < block.bit_count():
                break
        else:
            raise ArithmeticError("nontrivial module in the six-cycle")
    return graph, squares


@cache
def paley_upper(a, b):
    # Round (a/b)^(5/4) upwards by two exact square roots.
    from math import isqrt

    scale = 10**6
    return isqrt(isqrt((scale**4 * a**5) // b**5)) + 1


def paley_check(table):
    """Check all common supports of size at least nine from a supplied face."""
    from collections import Counter, defaultdict
    from math import gcd

    graph, squares = paley_graph()
    if len(table) != 2156 or 9**5 >= 17**4:
        raise ArithmeticError("invalid face size or exponent")
    cliques = [tuple(indices(m)) for m in maximal(graph)]
    positive = []
    for point in table:
        x, d = tuple(point[:-1]), point[-1]
        if (
            len(x) != 17
            or min(x) < 0
            or x[0] + x[1] != d
            or d <= 0
            or gcd(*point) != 1
            or any(sum(x[i] for i in c) > d for c in cliques)
        ):
            raise ArithmeticError("bad point on the face")
        if x[0] and x[1] and x.count(0) <= 8:
            positive.append((x, d))
    if len(positive) != len(set(positive)):
        raise ArithmeticError("duplicate positive point")

    # Pull back coordinates. Inverses of nonsquare multipliers are nonsquares.
    by_support = defaultdict(set)
    for a in set(range(1, 17)) - squares:
        for b in range(17):
            order = [(a * i + b) % 17 for i in range(17)]
            for point, d in positive:
                y = tuple(point[i] for i in order)
                support = tuple(i for i, t in enumerate(y) if t)
                by_support[support].add((y, d))

    counts = Counter()
    for x, d in positive:
        support = tuple(i for i, t in enumerate(x) if t)
        choices = by_support[support]
        for y, e in [((1,) * 17, 3), *choices]:
            if sum(paley_upper(x[i] * y[i], d * e) for i in support) >= 10**6:
                raise ArithmeticError("power sum not separated", x, d, y, e)
            counts[len(support)] += 1
    return [[size, total] for size, total in sorted(counts.items())]
