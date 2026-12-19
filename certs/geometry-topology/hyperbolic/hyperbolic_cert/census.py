"""Enumerate connected diagrams by exact, prefix-pruned one-node extensions."""

from functools import lru_cache
from itertools import combinations, combinations_with_replacement

from .field import K, gram, inertia

ORDERS = (0, 2, 3, 4, 5, 6)


def triangle(p, q, r):
    """Angle-sum classification including arbitrary integer orders. 0 means ideal."""
    from fractions import Fraction
    if any(type(x) is not int or x != 0 and x < 2 for x in (p, q, r)):
        raise ValueError("invalid triangle order")
    total = sum(Fraction(1, x) for x in (p, q, r) if x)
    if total >= 1:
        return 0
    return 1 if p*q*r else 2


def diagram(rank, edges):
    if not 2 <= rank <= 11 or len(edges) != rank*(rank-1)//2:
        raise ValueError("wrong number of edges")
    g = [[1]*rank for _ in range(rank)]
    for (i, j), m in zip(combinations(range(rank), 2), edges, strict=True):
        if m not in ORDERS:
            raise ValueError("unsupported edge order")
        g[i][j] = g[j][i] = m
    return tuple(map(tuple, g))


def edges(g):
    return tuple(g[i][j] for i, j in combinations(range(len(g)), 2))


def delete(g, i):
    return tuple(row[:i]+row[i+1:] for row in g[:i]+g[i+1:])


def connected(g):
    seen = {0}
    stack = [0]
    while stack:
        for j, m in enumerate(g[stack.pop()]):
            if j not in seen and m != 2:
                seen.add(j)
                stack.append(j)
    return len(g) == len(seen)


def canonical(g):
    """Canonical edge string by colour refinement and individualisation."""
    n = len(g)

    def search(cells):
        while True:
            refined = []
            for cell in cells:
                groups = {}
                for i in cell:
                    profile = tuple(tuple(sorted(g[i][j] for j in c)) for c in cells)
                    groups.setdefault(profile, []).append(i)
                refined.extend(tuple(groups[key]) for key in sorted(groups))
            if len(cells) == len(refined):
                break
            cells = refined
        if len(cells) == n:
            return tuple(g[i][j] for (i,), (j,) in combinations(cells, 2))
        _, k = min((len(c), k) for k, c in enumerate(cells) if len(c) > 1)
        return min(search(cells[:k] + [(i,), tuple(j for j in cells[k] if j != i)]
                          + cells[k+1:]) for i in cells[k])
    return search([tuple(range(n))])


@lru_cache(4096)
def signature(g):
    return inertia(gram(g))


def classification(g):
    """Kind 1 compact, 2 cusped. Return the bit set of ideal vertex deletions."""
    r = len(g)
    if signature(g) != (r-1, 1, 0) or not connected(g):
        return 0, 0
    mask = 0
    for i in range(r):
        sub = delete(g, i)
        s = signature(sub)
        if s == (r-2, 0, 1) and connected(sub):
            mask |= 1 << i
        elif s != (r-1, 0, 0):
            return 0, 0
    return (2 if mask else 1), mask


def extensions(parent):
    """Border a connected PSD matrix. Discard impossible partial borders early."""
    k = len(parent)
    alphabet = ORDERS if k <= 2 else ORDERS[1:]
    prefixes = [tuple(row[:i] for row in parent[:i]) for i in range(k+1)]

    def visit(row):
        i = len(row)
        for label in alphabet:
            more = row + (label,)
            if i+1 == k and all(x == 2 for x in more):
                continue
            g = tuple(old+(x,) for old, x in zip(prefixes[i+1], more)) + (more+(1,),)
            if i+1 == k:
                yield g
            else:
                _, neg, null = signature(g)
                # An affine component plus one neighbour is already indefinite.
                if not neg and (not null or i+2 == k):
                    yield from visit(more)
    yield from visit(())


@lru_cache(1)
def census():
    """Return representatives of all simplices and connected PSD parent counts."""
    parents = {(): ((1,),)}
    simplices, levels = {}, []
    for r in range(2, 12):
        positive = {}
        for parent in parents.values():
            for g in extensions(parent):
                if not signature(g)[1]:
                    positive.setdefault(canonical(g), g)
                elif r >= 3:
                    kind, _ = classification(g)
                    if kind:
                        simplices.setdefault((r, canonical(g)), (kind, g))
        parents = positive
        levels.append((r, len(parents), sum(signature(g)[2] for g in parents.values())))
    # Compare all angle triples to the matrix result, including the rejected ones.
    for triple in combinations_with_replacement(ORDERS, 3):
        if classification(diagram(3, triple))[0] != triangle(*triple):
            raise ArithmeticError("angle sum mismatch")
    return simplices, tuple(levels)


def check_words(g):
    """Act on the entire simple-root basis, updating the two moving rows."""
    a = gram(g)
    size = len(g)
    unit = tuple(tuple(K.one if i == j else K.zero for j in range(size))
                 for i in range(size))
    for i, j in combinations(range(size), 2):
        m = g[i][j]
        rows = list(unit)
        weights = {p: [(q, K.add(x, x)) for q, x in enumerate(a[p]) if x != K.zero]
                   for p in (i, j)}
        for power in range(1, (m or 2)+1):
            for p in (j, i):
                copy = list(rows[p])
                for q, c in weights[p]:
                    for t, x in enumerate(rows[q]):
                        if x != K.zero:
                            copy[t] = K.sub(copy[t], K.mul(c, x))
                rows[p] = tuple(copy)
            if (tuple(rows) == unit) != (power == m):
                raise ValueError("wrong reflection order")
            if not m and power == 1:
                # A nontrivial square-zero deviation on the invariant 2-plane.
                delta = tuple(tuple(K.sub(rows[p][t], unit[p][t]) for t in (i,j))
                              for p in (i,j))
                if (not any(x != K.zero for row in delta for x in row)
                        or any(K.add(K.mul(x, u), K.mul(y, v)) != K.zero
                               for x, y in delta for u, v in zip(*delta))):
                    raise ValueError("missing infinite-order restriction")
