"""Border apolarity for matrix multiplication. Dimension <= 4 on the middle index."""

from functools import cache
from itertools import combinations, product
from collections import Counter


def need(cond, msg):
    if not cond:
        raise ValueError(msg)


def partitions(n):
    if not n:
        yield ()
    else:
        for p in partitions(n - 1):
            for j in range(max(p, default=-1) + 2):
                yield p + (j,)


@cache
def types(v):
    """Tuple of (extra, roots, dim D, rank table of coordinate restrictions,
    equality partition of diagonal entries). Allow extra possibilities in v=4."""
    inds = range(v)
    ds = []
    subsets = [tuple(i for i in inds if m >> i & 1) for m in range(1 << v)]
    for p in partitions(v):
        d = max(p) + 1
        for q in sorted({d, min(2, d)}):
            rr = tuple(min(q, len({p[i] for i in sub})) for sub in subsets)
            ds.append((q, rr, p))
    if v == 4:
        for support in subsets:
            if len(support) >= 3:
                rr = tuple(len(s) - int(set(support) <= set(s)) for s in subsets)
                ds.append((3, rr, tuple(inds)))
    out = []
    roots = [(i, j) for i in inds for j in inds if i != j]
    for m in range(1 << len(roots)):
        R = frozenset(t for l, t in enumerate(roots) if m >> l & 1)
        if any(
            (a, b) not in R
            for i, j in R
            for a, b in (
                [(a, j) for a in range(i) if a != j]
                + [(i, b) for b in range(j + 1, v) if b != i]
            )
        ):
            continue
        for d, rr, p in ds:
            if any((i, j) not in R and p[i] != p[j] for i, j in combinations(inds, 2)):
                continue
            if any(
                p[a] == p[b]
                and (int(a == i) - int(a == j)) != (int(b == i) - int(b == j))
                for i, j in R
                if i > j
                for a, b in combinations(inds, 2)
            ):
                continue
            out.append((len(R) + d - 1, R, d, rr, p))
    return tuple(sorted(out, key=lambda t: (t[0], sorted(t[1]), t[2:])))


def contained(x, y):
    _, R, d, r, p = x
    _, S, e, s, q = y
    if d > e or not R <= S or (d == e and r != s):
        return False
    return all(a <= b and d - a <= e - b for a, b in zip(r, s))


def contribution(v, X, Y, same, swap):
    _, R, d, r, _ = X
    _, S, e, s, _ = Y
    if swap:
        R = {(b, a) for a, b in R}
        S = {(b, a) for a, b in S}
    ans = 0
    for l in range(v):
        a = sum(j == l for i, j in R)
        b = sum(j == l for i, j in S)
        ans += a * (a + 1) // 2 if same else a * b
    for a in range(v):
        m = sum(1 << j for j in range(v) if j != a and (a, j) not in S)
        n = sum(1 << j for j in range(v) if j != a and (a, j) not in R)
        ans += d - r[m]
        if not same:
            ans += e - s[n] - max(r[m | 1 << a] - r[m], s[n | 1 << a] - s[n])
    return ans


@cache
def tables(v):
    ts = types(v)
    pairs = {
        (i, j) for i, x in enumerate(ts) for j, y in enumerate(ts) if contained(x, y)
    }
    choices = {
        (i, j): [k for k in range(len(ts)) if (k, i) in pairs and (k, j) in pairs]
        for i in range(len(ts))
        for j in range(len(ts))
    }
    c = {
        (i, j, s, t): contribution(v, ts[i], ts[j], s, t)
        for i, j in pairs
        for s in range(1 + (i == j))
        for t in range(2)
    }
    return ts, choices, c


def scan(u, v, w, h):
    ts, opts, c = tables(v)
    grid = [0] * (u * w)
    top = len(ts) - 1
    need(ts[top][0] == v * v - 1, "top")
    count = Counter()
    passed = []

    def fill(idx, left, A, B):
        if left == 0:
            for l in range(idx, u * w):
                i, k = divmod(l, w)
                A += sum(c[0, grid[j * w + k], 0, 0] for j in range(i))
                B += sum(c[0, grid[i * w + j], 0, 1] for j in range(k))
                grid[l] = 0
            count[min(A, B)] += 1
            if min(A, B) >= u * w + h:
                passed.append((tuple(grid), A, B))
            return
        if idx == u * w:
            return
        i, k = divmod(idx, w)
        upper = grid[idx - w] if i else top
        side = grid[idx - 1] if k else top
        for z in opts[upper, side]:
            cost = ts[z][0]
            if cost > left:
                break
            if left > cost * (w - k) + (u - i - 1) * sum(
                ts[grid[idx - k + j]][0] if j < k else cost for j in range(w)
            ):
                continue
            grid[idx] = z
            a = c[z, z, 1, 0] + sum(c[z, grid[j * w + k], 0, 0] for j in range(i))
            b = c[z, z, 1, 1] + sum(c[z, grid[i * w + j], 0, 1] for j in range(k))
            fill(idx + 1, left - cost, A + a, B + b)

    fill(0, h, 0, 0)
    return count, passed


@cache
def equations(u, v, w, grid):
    """Forbidden singleton or coordinate equality on a pair AB.
    A=(i*,j), B=(j*,k). Order dual outer indices in reverse."""
    edges = []
    for i, k in product(range(u), range(w)):
        _, R, d, _, p = types(v)[grid[(u - 1 - i) * w + k]]
        starts = {}
        for j, l in product(range(v), repeat=2):
            a = (i * v + j, l * w + k)
            if j == l:
                if p[j] in starts:
                    edges.append((a, starts[p[j]]))
                else:
                    starts[p[j]] = a
            elif (j, l) not in R:
                edges.append((a, None))
    return edges


def forest(n, edges):
    """Incidence minor after orienting a spanning forest to its roots, 0 grounded."""
    parents = list(range(n + 1))
    graph = [[] for _ in parents]

    def find(v):
        while parents[v] != v:
            parents[v] = parents[parents[v]]
            v = parents[v]
        return v

    size = n
    for a, b in edges:
        i, j = find(a), find(b)
        if i != j:
            size -= 1
            parents[i] = j
            graph[a].append(b)
            graph[b].append(a)
    visited = set()
    tree = []
    for i in range(n + 1):
        if i in visited:
            continue
        visited.add(i)
        q = [i]
        for x in q:
            for y in graph[x]:
                if y not in visited:
                    tree.append((y, x))
                    visited.add(y)
                    q.append(y)
    return size, tree


@cache
def edges111(u, v, w, g, t):
    a, b, c = u * v, v * w, w * u
    edges = []
    for (i, j), y in equations(u, v, w, g):
        for k in range(c):

            def idx(i, j):
                if t == 0:
                    return 1 + (i * b + j) * c + k
                if t == 1:
                    return 1 + (k * a + i) * b + j
                return 1 + (j * c + k) * a + i

            edges.append((idx(i, j), idx(*y) if y else 0))
    return edges


def test111(u, v, w, gs):
    edges = []
    for t, g in enumerate(gs):
        if g is not None:
            edges.extend(edges111(u, v, w, g, t))
        u, v, w = v, w, u
    return forest((u * v * w) ** 2, edges)


def test220(u, v, w, g):
    a = u * v
    b = v * w

    def index(x, y):
        return max(x, y) * (max(x, y) + 1) // 2 + min(x, y)

    m = b * (b + 1) // 2
    edges = []
    for x, y in equations(u, v, w, g):
        for i, j in product(range(a), range(b)):

            def idx(p):
                return 1 + index(i, p[0]) * m + index(j, p[1])

            edges.append((idx(x), idx(y) if y else 0))
    return forest(a * (a + 1) // 2 * m, edges)


def block(v, x, y, same, swap):
    """Generate the actual local 210 or 120 linear equations, v<=3.
    Use 0,1,2 as the representative diagonal generator when all entries differ.
    The coordinate ranks establish independence from this choice."""

    def index(i, j, l):
        z = (max(i, j) * (max(i, j) + 1) // 2 + min(i, j)) if same else i * v + j
        return z * v + l

    n = v * (v * (v + 1) // 2 if same else v * v)
    M = []
    for t, z in enumerate((x, y)):
        _, R, d, _, p = types(v)[z]
        for a in range(v):
            D = []
            for i in range(v):
                for l in range(v):
                    col = index(a, i, l) if t else index(i, a, l)
                    if i == l:
                        D.append(col)
                    elif ((l, i) if swap else (i, l)) not in R:
                        M.append({col: 1})
            for i in range(v):
                if p.index(p[i]) != i:
                    M.append({D[i]: 1, D[p.index(p[i])]: -1})
            if len(set(p)) > d:
                need(v == 3 and d == 2, "representative")
                M.append({D[0]: 1, D[1]: -2, D[2]: 1})
    return M, n


def tree_minor(n, tree):
    """M = I - P, with P strictly lower triangular. Inverse by parent paths."""
    from minor import identity

    at = {}
    M = []
    N = []
    for i, (x, y) in enumerate(tree):
        need(0 < x <= n and x not in at, "vertex")
        row = {i: 1}
        inv = {i: 1}
        if y in at:
            row[at[y]] = -1
            inv.update(N[at[y]])
        M.append(row)
        N.append(inv)
        at[x] = i
    # Check that every omitted vertex is indeed a root.
    need(all(y not in at or at[y] < at[x] for x, y in tree), "cycle")
    identity(M, N, 0)
    return dict(
        det=1,
        size=len(tree),
        edges=tree,
        parent=[at.get(y, -1) for x, y in tree],
        inverse_support=[list(row) for row in N],
    )


def certify():
    from minor import witness

    rec = {}
    bounds = {}
    for v in [2, 3]:
        ts, _, c = tables(v)
        blockdata = {}
        for key in sorted(c):
            M, n = block(v, *key)
            W = witness(M, 0)
            need(W["size"] == n - c[key], "210 local nullity")
            blockdata[".".join(map(str, key))] = W
        rec["blocks" + str(v)] = blockdata
        for u in range(v, 7):
            for w in range(u, 7):
                name = f"{v}{u}{w}"
                h = 1
                while True:
                    hist, P = scan(u, v, w, h)
                    if P:
                        break
                    h += 1
                count, _ = scan(u, v, w, h - 1)
                need(max(count) < u * w + h - 1, "uncertified exclusion")
                bounds[name] = u * w + h
                rec[name] = dict(
                    target=u * w + h - 1,
                    histogram=sorted(count.items()),
                    next_pair_screen=len(P),
                )
    hist, P = scan(3, 3, 3, 7)
    need(
        len(P) == 8
        and all(
            all(types(3)[z][2] == len(set(types(3)[z][-1])) for z in g) for g, a, b in P
        ),
        "surviving types",
    )
    rec["333"].update(target=16, histogram=sorted(hist.items()), survivors=P)
    rec["333"].pop("next_pair_screen")
    mats = []
    for g, a, b in P:
        dim, tree = test220(3, 3, 3, g)
        need(dim >= 16, "unexpected 220 exclusion")
        mats.append(tree_minor(2025, tree))
    rec["220"] = mats
    mats = []
    for ix in product(range(len(P)), repeat=3):
        dim, tree = test111(3, 3, 3, [P[i][0] for i in ix])
        need(dim < 16 and dim + len(tree) == 729, "111")
        mats.append(tree_minor(729, tree))
    rec["111"] = mats
    bounds["333"] = 17
    return bounds, rec
