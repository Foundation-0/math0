"""The direct sum of two MM222 tensors. Exhaustive Borel pair test."""

from itertools import combinations, product
from collections import Counter
from apolar import equations, forest, tree_minor
from functools import cache


def boxes(h):
    for g in product(range(4), repeat=4):
        if sum(g) == h and g[0] >= max(g[1:3]) and min(g[1:3]) >= g[3]:
            yield g


def cross(h):
    for x in combinations(range(16), h):
        if all((a ^ b) in x for a in x for b in (1, 2, 4, 8) if b & a):
            yield x


@cache
def constraints(diag, cross01, cross10, other):
    out = []
    for t, g in enumerate([diag, other]):
        for a, b in equations(2, 2, 2, g):

            def f(x):
                return (4 * t + x[0], 4 * t + x[1])

            out.append((f(a), f(b) if b else None))

    def code(x):
        return x ^ 2

    for t, g in enumerate([cross01, cross10]):
        for a, b in product(range(4), repeat=2):
            if 4 * code(a) + code(b) not in g:
                out.append(((4 * t + a, 4 * (1 - t) + b), None))
    return out


def pair(gs, transpose):
    edges = []
    for x, y in constraints(*gs):
        for j in range(8):

            def idx(t):
                if not t:
                    return 0
                a, b = t[::-1] if transpose else t
                return 1 + 8 * (max(a, j) * (max(a, j) + 1) // 2 + min(a, j)) + b

            edges.append((idx(x), idx(y)))
    return forest(288, edges)


def check(h):
    s = Counter()
    P = []
    for a, b, c in product(range(h + 1), repeat=3):
        d = h - a - b - c
        if d < 0:
            continue
        for g in product(boxes(a), cross(b), cross(c), boxes(d)):
            A, x = pair(g, False)
            B, y = pair(g, True)
            s[min(A, B)] += 1
            if min(A, B) >= h + 8:
                P.append(g)
    return s, P


@cache
def triple_edges(g, t):
    edges = []
    for x, y in constraints(*g):
        for k in range(8):

            def idx(tup):
                if not tup:
                    return 0
                a, b = tup
                return (
                    1
                    + ((64 * a + 8 * b + k, 64 * k + 8 * a + b, 64 * b + 8 * k + a)[t])
                )

            edges.append((idx(x), idx(y)))
    return edges


def triple(gs):
    return forest(512, [e for t, g in enumerate(gs) for e in triple_edges(g, t)])


def groups(g):
    return sum(g[0]), len(g[1]), len(g[2]), sum(g[3])


def contract(n, edges):
    """Reduce to free components, and certify the eliminated rows by a forest."""
    dim, T = forest(n, edges)
    removed = {x for x, y in T}
    roots = [i for i in range(n + 1) if i not in removed]
    lab = [-1] * (n + 1)
    for j, i in enumerate(roots):
        lab[i] = j
    for x, y in T:
        lab[x] = lab[y]
    if min(lab) < 0 or len(roots) != dim + 1 or lab[0]:
        raise ValueError("invalid contraction")
    return lab, tree_minor(n, T)


def certify():
    from minor import require

    s, P = check(4)
    require(len(P) == 2, "r12 survivors")
    border = []
    for gs in product(P, repeat=3):
        n, T = triple(gs)
        require(n < 12, "r12")
        border.append(tree_minor(512, T))
    b = dict(pair_hist=sorted(s.items()), survivors=P, triples=border)
    s, P = check(5)
    L = [g for g in P if groups(g)[0] >= 3]
    M = [g for g in P if groups(g)[1] + groups(g)[3] >= 3]
    R = [g for g in P if groups(g)[2] + groups(g)[3] >= 3]
    require([len(L), len(M), len(R)] == [20, 22, 22], "r13 grids")
    # For each left/middle pair, restrict right equations to the free variables.
    first = []
    last = []
    hist = Counter()
    for g, h in product(L, M):
        lab, minor = contract(512, triple_edges(g, 0) + triple_edges(h, 1))
        first.append(minor)
        d = max(lab)
        for k in R:
            edges = (
                (lab[i], lab[j]) for i, j in triple_edges(k, 2) if lab[i] != lab[j]
            )
            n, T = forest(d, edges)
            require(n < 13, "r13")
            hist[n] += 1
            last.append(tree_minor(d, T))
    a = dict(
        pair_hist=sorted(s.items()),
        grids=[L, M, R],
        initial=first,
        restricted=last,
        triple_hist=sorted(hist.items()),
    )
    return {"border12": b, "ordinary13": a}
