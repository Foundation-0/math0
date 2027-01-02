#!/usr/bin/env python3
"""Independent exact certificate for Diwan Q2 at k=5 through order 11 and local theorems.

No external input, project imports or solver. The audit proves the all-order reductions.
"""

from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, pairwise, permutations, product
from math import comb, factorial, gcd, prod

F = range(5)


def check(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def pairs(n):
    return combinations(range(n), 2)


def adj(n, E):
    rows = [0] * n
    for a, b in E:
        check(0 <= a < b < n, (n, a, b))
        rows[a] |= 1 << b
        rows[b] |= 1 << a
    return tuple(rows)


def complement(g):
    return tuple(((1 << len(g)) - 1) ^ row ^ (1 << v) for v, row in enumerate(g))


def edges(g):
    return tuple((i, j) for i, j in pairs(len(g)) if g[i] >> j & 1)


def weighted(n, values):
    out = [[] for _ in range(n)]
    for (a, b), w in values.items():
        check(0 <= a < b < n and w in F, (n, a, b, w))
        out[a].append((b, w))
        out[b].append((a, w))
    return tuple(map(tuple, out))


def as_map(W):
    return {(a, b): w for a, row in enumerate(W) for b, w in row if a < b}


def word(items):
    return "".join(map(str, items))


def witness(n, values):
    # Count by visited set, least vertex, endpoint and sum. Both orientations.
    W = weighted(n, values)
    hist = [0] * 5
    for a in range(n):
        D = {(1 << a, a, 0): 1}
        for size in range(1, n - a + 1):
            B = {}
            for (seen, u, r), count in D.items():
                for v, z in W[u]:
                    s = (r + z) % 5
                    if v == a and size >= 3:
                        hist[s] += count
                    if v > a and not seen >> v & 1:
                        key = (seen | (1 << v), v, s)
                        B[key] = B.get(key, 0) + count
            D = B
    check(hist[0] == 0 and all(x % 2 == 0 for x in hist), ("bad witness", values, hist))
    return tuple(x // 2 for x in hist)


def spectra(W, vs, reject_full=False):
    """All path sums between selected ends, using arbitrary internal vertices."""
    n = len(W)
    ans = [[0] * n for _ in W]
    for i, source in enumerate(vs[:-1]):
        row = ans[source]
        targets = vs[i + 1 :]
        goal = sum(1 << b for b in targets)
        todo = [(source, 1 << source, 0)]
        while todo:
            u, seen, r = todo.pop()
            for v, x in W[u]:
                if seen >> v & 1:
                    continue
                t = r + x
                if goal >> v & 1:
                    row[v] |= 1 << (t % 5)
                    if row[v] == 31:
                        if reject_full:
                            return None
                        goal ^= 1 << v
                        if not goal:
                            todo.clear()
                            break
                todo.append((v, seen | (1 << v), t))
        for v in targets:
            ans[v][source] = row[v]
    return ans


# One bit represents a whole candidate vector of incident weights.
@cache
def vector_table(d):
    vec = tuple(product(F, repeat=d))
    table = {}
    for i, j in pairs(d):
        masks = [0] * 5
        for k, v in enumerate(vec):
            masks[-(v[i] + v[j]) % 5] |= 1 << k
        table[i, j] = tuple(sum(masks[x] for x in F if p >> x & 1) for p in range(32))
    return vec, table


def vectors(P, vs):
    vec, table = vector_table(len(vs))
    live = (1 << len(vec)) - 1
    for (i, j), blocked in table.items():
        live &= ~blocked[P[vs[i]][vs[j]]]
        if not live:
            return
    while live:
        yield vec[(live & -live).bit_length() - 1]
        live &= live - 1


def append_vertex(W, vs, vec):
    n = len(W)
    B = list(W)
    for u, x in zip(vs, vec, strict=True):
        B[u] += ((n, x),)
    return tuple(B) + (tuple(zip(vs, vec)),)


def all_extensions(W, vs):
    P = spectra(W, vs, True)
    if P is not None:
        for vec in vectors(P, vs):
            yield append_vertex(W, vs, vec)


def small_complete(n):
    if n == 1:
        yield ((),)
    else:
        for W in small_complete(n - 1):
            for X in all_extensions(W, tuple(range(n - 1))):
                if any(x for row in W for v, x in row) or next((x for v, x in X[-1] if x), 1) == 1:
                    yield X


def classes(ws, perms):
    E = sorted(as_map(ws[0]))
    labels = {tuple(a[e] for e in E) for a in map(as_map, ws)}
    check(len(labels) == len(ws), "duplicate normalized vectors")
    full = {tuple(c * x % 5 for x in w) for c in range(1, 5) for w in labels}
    check(len(full) == 4 * len(ws), "scaling multiplicity")
    orders = [tuple(E.index(tuple(sorted((pi[i], pi[j])))) for i, j in E) for pi in perms]
    ans = []
    while full:
        w = min(full)
        orbit = {tuple((c * w[k]) % 5 for k in idx) for c in range(1, 5) for idx in orders}
        check(orbit <= full and len(orbit) % 4 == 0, "missing translate")
        full.difference_update(orbit)
        ans.append((w, len(orbit) // 4))
    return E, ans


def separation():
    k6 = list(small_complete(6))
    _, c6 = classes(k6, permutations(range(6)))
    check((len(k6), len(c6)) == (990, 11), "K6")
    ws = [X for W in k6 for X in all_extensions(W, tuple(F))]
    check(len(ws) == 220 and all(spectra(W, (5, 6))[5][6] == 31 for W in ws), "K7-e")
    E, reps = classes(ws, (p + q for p in permutations(F) for q in permutations((5, 6))))
    check(len(reps) == 8, "K7-e orbits")
    print("K6", len(k6), len(c6), "K7-e", len(ws), len(reps), "all P56 full")
    bounds = []
    for i, (w, mass) in enumerate(reps):
        values = dict(zip(E, w))
        P = spectra(weighted(7, values), tuple(range(7)))
        bounds.append(7 - P[6].count(31))
        print(
            "K7-e",
            i,
            word(w),
            mass,
            [word(e) for e in pairs(7) if P[e[0]][e[1]] == 31],
            "bound",
            bounds[-1],
            witness(7, values),
        )
    check(bounds == [5] * 6 + [2, 3], "attachments")
    for X in small_complete(5):
        for Y in all_extensions(X, (1, 2, 3, 4)):
            for Z in all_extensions(Y, (0, 1, 2, 3, 5)):
                # Missing 05 and 46. Relabel as 01 and 56.
                pi = (0, 2, 3, 4, 5, 1, 6)
                val = {tuple(sorted((pi[a], pi[b]))): t for (a, b), t in as_map(Z).items()}
                p = spectra(weighted(7, val), (5, 6))[5][6]
                if p.bit_count() == 3:
                    print(
                        "T5",
                        word(val[e] for e in sorted(val)),
                        [x for x in F if p >> x & 1],
                        witness(7, val),
                    )
                    return
    raise ArithmeticError("T5")


@cache
def partitions(total, lo=1):
    if not total:
        return ((),)
    return tuple((k,) + tail for k in range(lo, total + 1) for tail in partitions(total - k, k))


def conjugacy(parts):
    return factorial(sum(parts)) // prod(k**m * factorial(m) for k, m in Counter(parts).items())


@cache
def fix(cycles):
    """Fixed complement count. Triples encode high status, cycle length and residual degree.

    Low-low edges have already been forced. Between cycles of lengths a,b
    there are gcd(a,b) independent edge orbits. On a single high cycle,
    only the antipodal orbit contributes degree one.
    """
    if not cycles:
        return 1
    (eligible, a, d), *rest = cycles
    ans = 0

    def visit(j, need, tail, mult):
        nonlocal ans
        if not need:
            ans += mult * fix(tuple(sorted(tail + rest[j:])))
            return
        if j == len(rest):
            return
        elig, b, r = rest[j]
        g = gcd(a, b)
        top = min(g, need * g // b, r * g // a) if elig or eligible else 0
        for k in range(top + 1):
            visit(j + 1, need - k * b // g, tail + [(elig, b, r - k * a // g)], mult * comb(g, k))

    for anti in range(1 + int(eligible and a % 2 == 0 and d > 0)):
        for other in range(1 + (min((a - 1) // 2, (d - anti) // 2) if eligible else 0)):
            visit(0, d - anti - 2 * other, [], comb((a - 1) // 2, other))
    return ans


def burnside(n, low):
    blocks = list(Counter(low).items()) + [(n - 7, n - len(low))]
    stab = prod(factorial(m) for _, m in blocks)
    total = 0
    identity = 0
    for parts in product(*(partitions(m) for _, m in blocks)):
        cycles = tuple(
            sorted(
                (d == n - 7, a, d if d == n - 7 else d - len(low) + 1)
                for (d, _), block in zip(blocks, parts)
                for a in block
            )
        )
        subtotal = fix(cycles)
        if len(cycles) == n:
            identity = subtotal
        total += prod(map(conjugacy, parts)) * subtotal
    if total % stab:
        raise ArithmeticError("Burnside")
    return total // stab, identity, factorial(n) // stab * identity


def labeled_max_four(n):
    ans = 0
    for seq in combinations_with_replacement(range(5), n):
        if sum(seq) % 2 == 0:
            ans += (
                fix(tuple((True, 1, d) for d in seq))
                * factorial(n)
                // prod(factorial(m) for m in Counter(seq).values())
            )
    return ans


def alltypes(n):
    """Burnside over all permutations and all cycle-constant degree choices in 0..4."""
    total = 0
    for parts in partitions(n):
        count = 0
        blocks = list(Counter(parts).items())
        for caps in product(*(combinations_with_replacement(range(5), r) for k, r in blocks)):
            factor = prod(
                factorial(len(c)) // prod(factorial(m) for m in Counter(c).values()) for c in caps
            )
            count += factor * fix(
                tuple(sorted((True, k, d) for (k, _), ds in zip(blocks, caps) for d in ds))
            )
        total += conjugacy(parts) * count
    if total % factorial(n):
        raise ArithmeticError("alltypes")
    return total // factorial(n)


def profiles(n):
    d = n - 7
    for k in range(d + 1):
        for q in combinations_with_replacement(range(max(0, k - 1), d), k):
            if not (sum(q) + (n - k) * d) % 2:
                yield q


def candidates(n, p):
    """Candidate generation only. Exact coverage is certified independently in global_bound."""
    # Build upper triangle in degree order, nonincreasing within a degree
    # block after swapping the diagonal positions for each comparison.
    d, t = n - 7, len(p)
    deg = p + (d,) * (n - t)
    bits = [1 << (n - 1 - i) for i in range(n)]
    rows = [sum(bits[:t]) - bits[i] for i in range(t)] + [0] * (n - t)

    def fill(i):
        if i == n:
            yield tuple(rows)
            return
        need = deg[i] - rows[i].bit_count()
        if need < 0:
            return
        blocks = []
        for j in range(max(i + 1, t), n):
            if rows[j].bit_count() == d:
                continue
            if blocks and rows[blocks[-1][0]] == rows[j]:
                blocks[-1].append(j)
            else:
                blocks.append([j])

        def distribute(r, left, mask):
            if not left:
                old = rows[i]
                new = old | mask
                if (
                    i
                    and deg[i - 1] == deg[i]
                    and (rows[i - 1] | bits[i]) < ((new & ~bits[i - 1]) | bits[i])
                ):
                    return
                rows[i] = new
                b = mask
                while b:
                    rows[n - (b & -b).bit_length()] |= bits[i]
                    b &= b - 1
                yield from fill(i + 1)
                while mask:
                    rows[n - (mask & -mask).bit_length()] -= bits[i]
                    mask &= mask - 1
                rows[i] = old
                return
            if r == len(blocks):
                return
            yield from distribute(r + 1, left, mask)
            for j in blocks[r]:
                mask |= bits[j]
                left -= 1
                yield from distribute(r + 1, left, mask)
                if not left:
                    break

        yield from distribute(0, need, 0)

    yield from fill(0)


def cert(h):
    """Equitable partition refinement, individualization and leaf multiplicity."""
    # Input bit n-1-i denotes i. The returned adjacency uses bit i for i.
    n = len(h)
    bits = [1 << (n - 1 - i) for i in range(n)]

    def refine(part):
        while True:
            groups = []
            masks = [sum(bits[i] for i in cell) for cell in part]
            for cell in part:
                if len(cell) == 1:
                    groups.append(cell)
                    continue
                buckets = {}
                for i in cell:
                    counts = tuple((h[i] & m).bit_count() for m in masks)
                    buckets.setdefault(counts, []).append(i)
                groups.extend(buckets[k] for k in sorted(buckets))
            if len(groups) == len(part):
                break
            part = groups
        if len(part) == n:
            order = [s[0] for s in part]
            return tuple(
                sum(1 << j for j, v in enumerate(order) if h[u] & bits[v]) for u in order
            ), 1
        _, r = min((len(s), r) for r, s in enumerate(part) if len(s) > 1)
        cell = part[r]
        best = None
        count = 0
        for i in cell:
            if any(j < i and (h[i] & ~bits[j]) == (h[j] & ~bits[i]) for j in cell):
                continue
            mult = sum((h[i] & ~bits[j]) == (h[j] & ~bits[i]) for j in cell)
            others = [v for v in cell if v != i]
            # Twin transpositions fix all other vertices and preserve every cell.
            val, c = refine(part[:r] + [[i], others] + part[r + 1 :])
            c *= mult
            if best is None or val < best:
                best, count = val, c
            elif val == best:
                count += c
        return best, count

    return refine([list(range(n))])


def catalogue(n, p):
    bag = {}
    for h in candidates(n, p):
        val, c = cert(h)
        check(val == adj(n, edges(val)), "bad adjacency")
        check(sorted(x.bit_count() for x in val) == list(p) + [n - 7] * (n - len(p)), "bad degrees")
        low = [i for i, x in enumerate(val) if x.bit_count() < n - 7]
        check(all(val[i] >> j & 1 for i, j in combinations(low, 2)), "not maximal")
        check(c == bag.get(val, c) and factorial(n) % c == 0, "invalid automorphism order")
        bag[val] = c
    return bag


SHIFT5 = tuple(tuple(((a << b) | (a >> (5 - b))) & 31 for a in range(32)) for b in range(5))
PLUS = tuple(tuple(t for t in range(5) if not ((a >> (-t % 5)) & 1)) for a in range(32))


def subgraph(g, seq):
    return tuple(sum(1 << j for j, y in enumerate(seq) if g[x] >> y & 1) for x in seq)


@cache
def pick_order(g):
    key = cert(g[::-1])[0]
    n = len(g)

    def rec(s, used):
        k = len(s)
        if k == n:
            return s
        for v, row in enumerate(g):
            if used >> v & 1 or row.bit_count() != key[k].bit_count():
                continue
            if all((row >> x) & 1 == (key[k] >> i) & 1 for i, x in enumerate(s)):
                p = rec(s + (v,), used | (1 << v))
                if p:
                    return p

    pi = rec((), 0)
    check(subgraph(g, pi) == key, "bad perm")
    return key, pi


# A vector stores path sums from a new vertex into the previous graph.
# The diagonal {0} of P accounts for a single edge.
def arm_choices(P, nb, core, normalize=False):
    def rec(i, st, V, free):
        if i == len(nb):
            yield st, V
            return
        u = nb[i]
        for x in PLUS[V[u]]:
            if free and x > 1:
                break
            R = SHIFT5[x]
            T = tuple(a | R[b] for a, b in zip(V, P[u]))
            if not core or 31 not in T:
                yield from rec(i + 1, st + (x,), T, free and x == 0)

    yield from rec(0, (), (0,) * len(P), normalize)


def star(W, P, nb, A, V):
    """Recompute old-old spectra after appending a vertex to a proper core subset."""
    n = len(W)
    B = list(W)
    for u, x in zip(nb, A):
        B[u] = W[u] + ((n, x),)
    B.append(tuple(zip(nb, A)))
    B = tuple(B)
    Q = [list(p) + [v] for p, v in zip(P, V)]
    Q.append(list(V) + [1])
    for u in range(n - 1):
        rows = Q[u]
        stack = [(u, 1 << u, 0)]
        while stack:
            a, seen, s = stack.pop()
            for b, w in B[a]:
                if (seen >> b) & 1:
                    continue
                t = s + w
                if b > u:
                    rows[b] |= 1 << (t % 5)
                    if rows[b] == 31:
                        return None
                stack.append((b, seen | (1 << b), t))
        for v in range(u + 1, n):
            Q[v][u] = rows[v]
    return B, tuple(map(tuple, Q))


@cache
def viable(h):
    """All scaled zero-free labelings without a full pair. Preserve every vertex role."""
    n = len(h)
    if n == 1:
        return ((((),), ((1,),)),)
    y = min(range(n), key=lambda i: h[i].bit_count())
    mask = tuple(i for i in range(n) if i != y)
    c, pi = pick_order(subgraph(h, mask))
    perm = tuple(mask[i] for i in pi) + (y,)
    nb = tuple(i for i, x in enumerate(perm) if (h[y] >> x) & 1)
    inv = tuple(perm.index(i) for i in range(n))
    out = []
    for W, P in viable(c):
        free = not any(x for row in W for _, x in row)
        for st, V in arm_choices(P, nb, True, free):
            pair = star(W, P, nb, st, V)
            if pair:
                B, Q = pair
                E = tuple(tuple((perm[v], x) for v, x in B[i]) for i in inv)
                matrix = tuple(tuple(Q[i][j] for j in inv) for i in inv)
                out.append((E, matrix))
    return tuple(out)


def decompose(g):
    # outside x,y,z with x-y-z path
    best = None
    for X in combinations(range(len(g)), 3):
        ext = sum(1 << i for i in X)
        y = next((v for v in X if (g[v] & ext).bit_count() == 2), None)
        if y is None:
            continue
        if any((r & ext) == 0 for r in g):
            continue
        A = tuple(u for u in range(len(g)) if u not in X)
        dd = tuple(sorted((g[u] & ~ext).bit_count() for u in A))
        rank = (sum(dd), dd)
        if best is not None and rank < best[:2]:
            continue
        key, pi = pick_order(subgraph(g, A))
        x, z = (v for v in X if v != y)
        cand = rank + (key, tuple(A[v] for v in pi), (x, y, z))
        if best is None or cand > best:
            best = cand
    check(best is not None, "no core")
    _, _, key, A, X = best
    nbs = tuple(tuple(i for i, v in enumerate(A) if g[x] >> v & 1) for x in X)
    return key, nbs, bool(g[X[0]] >> X[2] & 1), A + X


def conn(a, b, nb):
    M = 0
    for j, t in zip(nb, b[0]):
        M |= SHIFT5[t][a[1][j]]
    return PLUS[M]


def solve(g, counters):
    """The exterior is a connected dominating triple. Only then require no full core pair."""
    h, nb, triangle, pi = decompose(g)
    k = len(h)
    check(sorted(pi) == list(range(k + 3)), "permutation")
    reconstructed = list(edges(h)) + [(i, k + j) for j, vs in enumerate(nb) for i in vs]
    reconstructed += [(k, k + 1), (k + 1, k + 2)]
    if triangle:
        reconstructed.append((k, k + 2))
    check(adj(k + 3, reconstructed) == subgraph(g, pi), "split reconstruction")
    check(set().union(*nb) == set(range(k)), "missing exterior neighbor")
    states = viable(h)
    counters["cores"] += len(states)
    for W, P in states:
        L = [tuple(arm_choices(P, s, False)) for s in nb]
        for x, y, z in product(*L):
            xy = conn(x, y, nb[1])
            if not xy:
                continue
            yz = conn(y, z, nb[2])
            if not yz:
                continue
            xz = conn(x, z, nb[2])
            if not xz:
                continue
            for a, b in product(xy, yz):
                if (a + b) % 5 not in xz:
                    continue
                for c in xz if triangle else (None,):
                    if triangle and (
                        (a + b + c) % 5 == 0 or (a + c) % 5 not in yz or (b + c) % 5 not in xy
                    ):
                        continue
                    counters["final"] += 1
                    E = [list(row) for row in W] + [[], [], []]
                    insertions = [(k, k + 1, a), (k + 1, k + 2, b)]
                    if triangle:
                        insertions.append((k, k + 2, c))
                    for r, arm in enumerate((x, y, z), k):
                        insertions.extend((r, u, v) for u, v in zip(nb[r - k], arm[0]))
                    for i, j, t in insertions:
                        E[i].append((j, t))
                        E[j].append((i, t))
                    if not reject(E):
                        val = {tuple(sorted((pi[i], pi[j]))): x for (i, j), x in as_map(E).items()}
                        check(sorted(val) == list(edges(g)), "lift")
                        witness(len(g), val)
                        return val
    return None


def reject(E):
    """Search at each possible largest exterior vertex. Core-only cycles passed earlier."""
    for u in range(len(E) - 1, len(E) - 4, -1):
        for i, t in E[u]:
            if i > u:
                continue
            stack = [(i, 1 << i, t)]
            while stack:
                a, seen, s = stack.pop()
                for b, w in E[a]:
                    if b == u:
                        if a != i and (s + w) % 5 == 0:
                            return True
                    elif b < u and not ((seen >> b) & 1):
                        stack.append((b, seen | (1 << b), s + w))
    return False


def generate(c):
    """Missing edges. The last two vertices are adjacent terminals.

    A maximum-degree-two graph is a union of paths and cycles. Remove as
    many terminal contacts as possible while retaining the interior degrees.
    """
    d = c - 5

    def multisets(n, start=0):
        if not n:
            yield ()
        for j in range(start, len(forms)):
            k, b = forms[j]
            if k <= n:
                for seq in multisets(n - k, j):
                    yield ((k, b),) + seq

    forms = [
        (k, b) for k in range(1, c + 1) for b in range(1 + (k > 2)) if k == 1 or d == 2 or k == 2
    ]
    for parts in multisets(c):
        q = 0
        f = set()
        for k, b in parts:
            f.update((i, i + 1) for i in range(q, q + k - 1))
            if b:
                f.add((q, q + k - 1))
            q += k
        more = [d - x.bit_count() for x in adj(c, f)]
        vs = [i for i, z in enumerate(more) if z == 1]
        f.update((i, c + j) for i, z in enumerate(more) if z == 2 for j in (0, 1))
        for assignment in product((0, 1), repeat=len(vs)):
            yield adj(c + 2, f | {(i, c + j) for i, j in zip(vs, assignment)})


def global_bound():
    original = {(3, 3, 3, 3), (2, 2, 2), (1, 1), (2, 3, 3), (0,)}
    A = B = visits = finals = 0
    for n in range(7, 12):
        types = mass = 0
        for p in profiles(n):
            count, _, size = burnside(n, p)
            graphset = catalogue(n, p)
            orbit = sum(factorial(n) // a for a in graphset.values())
            check((len(graphset), orbit) == (count, size), ("missing types", n, p))
            stats = Counter()
            for h in sorted(graphset):
                val = solve(complement(h), stats)
                check(val is None, ("counterexample", n, p, h, val))
            print(
                "profile",
                n,
                p,
                count,
                orbit,
                "core visits",
                stats["cores"],
                "final",
                stats["final"],
            )
            types += count
            mass += orbit
            if n == 11:
                visits += stats["cores"]
                finals += stats["final"]
            if n == 11 and p in original:
                A += count
                B += orbit
        print("maximal", n, types, mass)
        if n == 10:
            check((types, mass) == (71, 64971795), "n10")
        if n == 11:
            check((types, mass) == (2516, 62906200521), "n11")
    check((A, B) == (119, 1265342991), "original profiles")
    print("original five", A, B)
    check((visits, finals) == (10208, 1942), "n11 search counts")
    print("n11 visits, final checks, survivors", visits, finals, 0)
    by_order = [labeled_max_four(k) for k in range(12)]
    universal = sum((-1) ** (k + 1) * comb(11, k) * by_order[11 - k] for k in range(1, 12))
    totals = (alltypes(11), by_order[-1], alltypes(10), universal)
    check(totals == (868311, 26566919914276, 108376, 2847216403296), "all graphs")
    print("all n11, then universal n11 (types, labeled)", totals)


def small_graphs():
    """Print edge words in increasing endpoint-pair order with every missing edge skipped."""
    # An independent coverage test by disjoint orbit masses, including isolates.
    names = {
        "4K2": "01 23 45 67",
        "P3+2K2": "01 12 34 56",
        "2P3": "01 12 34 45",
        "K13+K2": "01 02 03 45",
        "K14": "01 02 03 04",
        "P4+K2": "01 12 23 45",
        "P5": "01 12 23 34",
        "C4": "01 12 23 03",
        "K3+K2": "01 12 02 34",
        "paw": "01 12 02 03",
        "chair": "01 02 03 34",
        "subK7": "56 07 17 27 37 47",
        "lobe4": "01 23 47 57 67",
        "2K13": "01 02 03 45 46 47",
        "T4actual": "01 23 45 56 67",
        "T4fixed": "01 23 45 56 67 47",
    }
    no = {"4K2", "P3+2K2", "2P3", "K13+K2", "K14", "subK7", "lobe4", "2K13"}
    seen = set()
    mass = 0
    for name, code in names.items():
        missing = [tuple(map(int, s)) for s in code.split()]
        h = adj(8, missing)
        key, aut = cert(h[::-1])
        index = factorial(8) // aut
        if len(missing) == 4:
            check(key not in seen and factorial(8) % aut == 0, name)
            seen.add(key)
            mass += index
        g = complement(h)
        val = solve(g, Counter())
        check((val is None) == (name in no), ("8-vertex", name, val))
        result = "forced" if val is None else (word(val[e] for e in edges(g)), witness(8, val))
        print("n8", name, code, len(edges(g)), index, result)
    check((len(seen), mass) == (11, comb(28, 4)), "4-edge coverage")
    # A counterexample to unrestricted full-pair pruning.
    E = [(i, j) for j in range(8) for i in range(j) if i >= 2 or j < 6]
    val = dict(zip(E, map(int, "011110110211202111111110"), strict=True))
    h = witness(8, val)
    W = weighted(6, {e: w for e, w in val.items() if e[1] < 6})
    check(spectra(W, (0, 1))[0][1] == 31, "full internal pair")
    print("C4 full-pair control", h)
    for n in (10, 11):
        val = {(i, j): int(i < 4) + int(j < 4) for i, j in pairs(n) if i < 4 or j == i + 1}
        g = adj(n, val)
        check(min(x.bit_count() for x in g) == 5 and len(val) == 5 * n - 15, "join")
        found = solve(g, Counter())
        check(found is not None, "tree control")
        print("tree", n, len(val), witness(n, val), witness(n, found))
        if n == 10:
            check(not can_add(n, val, (4, 9), 0), "add 49 with weight 0")


def lobes():
    for c in (6, 7):
        raw = list(generate(c))
        check(len(raw) == (85 if c == 6 else 296), "lobe enumeration")
        cases = set()
        for h in raw:
            g = complement(h)
            check(all(x.bit_count() >= 6 for x in g[:c]) and (g[c] >> (c + 1) & 1), "lobe")
            cases.add(cert(h[::-1])[0])
        check(len(cases) == (10 if c == 6 else 69), "lobe types")
        by_clique = 0
        for h in sorted(cases):
            g = complement(h)
            if any(
                not any(h[i] >> j & 1 for i, j in combinations(S, 2))
                for S in combinations(range(c + 2), 7)
            ):
                by_clique += 1
                continue
            check(solve(g, Counter()) is None, ("lobe", c, h))
        print("lobe", c + 2, len(raw), len(cases), "K7", by_clique)


def mat_edges(M):
    return {(u, len(M) + j): w for u, row in enumerate(M) for j, w in enumerate(row) if w >= 0}


@cache
def row_images(row, hole):
    m = len(row)
    perms = (p + (4,) for p in permutations(range(4))) if hole else permutations(range(m))
    return tuple(
        tuple(-1 if row[j] < 0 else c * row[j] % 5 for j in p) for p in perms for c in range(1, 5)
    )


def canonical_matrix(M, hole=False):
    # Rows may be sorted after each common column permutation and scaling.
    # The missing entry, when present, stays last in both coordinates.
    if hole:
        return min(
            tuple(sorted(rows[:-1])) + (rows[-1],)
            for B in (M, tuple(zip(*M)))
            for rows in zip(*(row_images(row, True) for row in B))
        )
    return min(tuple(sorted(rows)) for rows in zip(*(row_images(row, False) for row in M)))


def next_rows(M, hole=False):
    n = len(M)
    m = len(M[0])
    vs = tuple(range(n, n + m - int(hole)))
    P = spectra(weighted(n + m, mat_edges(M)), vs, True)
    if P is not None:
        for v in vectors(P, vs):
            yield canonical_matrix(M + (v + ((-1,) if hole else ()),), hole)


def tower():
    cur = {
        canonical_matrix(((a, b), (c, d)))
        for a, b, c, d in product(F, repeat=4)
        if (a + b + c + d) % 5
    }
    sizes = [len(cur)]
    levels = {}
    for r, s in ((3, 2), (3, 3), (4, 3), (4, 4), (5, 4), (6, 4), (7, 4)):
        if r == s:
            cur = {tuple(zip(*M)) for M in cur}
        cur = {B for M in cur for B in next_rows(M)}
        check(all((len(B), len(B[0])) == (r, s) for B in cur), "shape")
        sizes.append(len(cur))
        if s == 4:
            levels[r] = sorted(cur)
    check(sizes == [35, 199, 580, 413, 31, 25, 25, 25], sizes)
    print("bipartite tower from 2x2", sizes)
    # For m>=6 a cycle uses at most four rows. The majority can be copied
    # arbitrarily from level 6. The audit proves exhaustiveness by restriction.
    for m in (5, 6):
        freq = Counter(tuple(sorted(Counter(M).values())) for M in levels[m])
        check(freq == {(m,): 3, (1, m - 1): 15, (1, 1, m - 2): 7}, ("majority", m))
        lifted = {canonical_matrix(M + (Counter(M).most_common(1)[0][0],)) for M in levels[m]}
        check(lifted == set(levels[m + 1]), "majority duplication")
    print("K4,m majority rows, 0/1/2 exceptions", (3, 15, 7))
    complete = set()
    incomplete = set()
    for M in levels[5]:
        complete.update(next_rows(tuple(zip(*M))))
        for j in F:
            B = tuple(zip(*(M[:j] + M[j + 1 :] + (M[j],))))
            incomplete.update(next_rows(B, True))
    check((len(complete), len(incomplete)) == (3, 7), "5x5")
    return levels, sorted(complete), sorted(incomplete)


def options(n, E, vs):
    P = spectra(weighted(n, E), vs)
    return {(u, v): PLUS[P[u][v]] for u, v in combinations(vs, 2)}


def can_add(n, E, e, w):
    # Check just the new cycles. The old graph has already passed.
    s, t = e
    W = weighted(n, E)
    todo = [(s, 1 << s, w)]
    while todo:
        u, seen, c = todo.pop()
        for v, x in W[u]:
            if v == t:
                if (c + x) % 5 == 0:
                    return False
            elif not seen >> v & 1:
                todo.append((v, seen | (1 << v), c + x))
    return True


def insert(n, E, L, allowed):
    if not L:
        yield E
        return
    e = L[0]
    for x in allowed[e]:
        if can_add(n, E, e, x):
            yield from insert(n, E | {e: x}, L[1:], allowed)


def polygons(r, k):
    for S in combinations(range(r), k):
        for p in permutations(S[1:]):
            if p[0] < p[-1]:
                walk = (S[0],) + p + (S[0],)
                yield tuple(tuple(sorted(e)) for e in pairwise(walk))


def four_side(levels):
    """All row triangles and two-edge matchings at 4x6. Check the 4x5 join boundary too."""
    gap = []
    match = []
    forced_zero = []
    triangles = 0
    low_cycles = Counter()
    for i, M in enumerate(levels[5]):
        E = mat_edges(M)
        allowed = options(9, E, range(5))
        smallest = 5 - max(map(len, allowed.values()))
        if smallest < 4:
            gap.append((i, smallest))
        for k in (3, 4, 5):
            for C in polygons(5, k):
                if not all(allowed[e] for e in C):
                    continue
                for val in insert(9, E, C, allowed):
                    low_cycles[k] += 1
                    check(
                        not any(options(9, val, range(5, 9)).values()),
                        ("K45 plus cycle and edge", i, C),
                    )
    check(
        gap == [(0, 3)] and [low_cycles[k] for k in (3, 4, 5)] == [50, 108, 108], (gap, low_cycles)
    )
    for i, M in enumerate(levels[6]):
        E = mat_edges(M)
        allowed = options(10, E, range(6))
        check(max(map(len, allowed.values())) <= 1, "K46 path gap")
        for C in polygons(6, 3):
            if all(allowed[e] for e in C):
                triangles += sum(1 for _ in insert(10, E, C, allowed))
        count = 0
        for e, f in combinations(allowed, 2):
            if len(set(e + f)) == 4 and allowed[e] and allowed[f]:
                count += sum(1 for _ in insert(10, E, (e, f), allowed))
        if count:
            match.append((i, count))
            if {x for L in allowed.values() for x in L} == {0}:
                forced_zero.append(i)
        if i == 0:
            check(M == ((0,) * 4,) + ((1,) * 4,) * 5, "class 0")
            check(all(ws == (int(u == 0),) for (u, v), ws in allowed.items()), "class 0 extensions")
            cycle = (0, 1, 7, 4, 8, 5, 9, 2, 6, 3, 0)
            added = E | {(0, 1): 1, (0, 3): 1}
            check(
                sum(added[tuple(sorted(e))] for e in pairwise(cycle)) == 10,
                "two incident arcs",
            )
            alternative = E | {(0, 10): 1, (0, 11): 1, (1, 10): 0, (1, 11): 0}
            print("T2 parallel paths", witness(12, alternative))
    check(
        triangles == 0
        and [i for i, c in match] == [0, 8, 9, 23, 24]
        and forced_zero == [8, 9, 23, 24],
        ("K46", triangles, match, forced_zero),
    )
    print(
        "K45 gap",
        gap,
        "row cycles (3,4,5)",
        tuple(low_cycles[k] for k in (3, 4, 5)),
        "plus column edge 0",
    )
    print("K46 triangles", triangles, "matchings", match, "only zero", forced_zero)


def five_side(full, missing):
    """Separate the path-spectrum condition from actual simultaneous augmentations."""
    data = {1: {(1, 4): 0, (5, 6): 2}, 3: {(0, 1): 2, (5, 9): 1}, 5: {(0, 4): 0, (5, 6): 0}}
    for punched, matrices in enumerate((full, missing)):
        strong = []
        totals = []
        for i, M in enumerate(matrices):
            E = mat_edges(M)
            D = options(10, E, range(10))
            rows = [(e, x) for e in pairs(5) for x in D[e]]
            cols = [(e, x) for e in combinations(range(5, 10), 2) for x in D[e]]
            if not rows or not cols:
                strong.append(i)
            valid = [
                {e: x, f: y} for e, x in rows for f, y in cols if can_add(10, E | {e: x}, f, y)
            ]
            totals.append(len(valid))
            print(
                "K55-e" if punched else "K55",
                i,
                " ".join(word(r).replace("-1", "*") for r in M),
                len(rows),
                len(cols),
                len(valid),
            )
            if punched and i in data:
                check(data[i] in valid, ("simultaneous", i))
                print("both sides", i, witness(10, E | data[i]))
            if punched and i == 5:
                extra = {(0, 4): 0, (5, 9): 1}
                vals = E | extra
                g = adj(10, vals)
                check(extra in valid and min(r.bit_count() for r in g) == 5, "degree-five example")
                check(
                    len(vals) == 26
                    and all(w == int(5 <= u <= 8) + int(5 <= v <= 8) for (u, v), w in vals.items()),
                    "marked vertices",
                )
                check(
                    all(
                        any(not g[u] >> v & 1 for u in S for v in range(10) if v not in S)
                        for S in combinations(range(10), 5)
                    ),
                    "unexpected K55",
                )
                print("degree-five proper supergraph without K55", witness(10, vals))
            if (punched and i == 2) or (not punched and i == 1):
                exceptional = {0, 8 if punched else 9}
                for e, L in D.items():
                    a, b = e
                    k = len(exceptional.intersection(e))
                    if a < 5 <= b:
                        check(L == (() if k == 1 else (1,)), ("cross", e, L))
                    else:
                        check(L == ((1,) if k else (2,)), ("same", e, L))
            if not punched:
                check(sum(witness(10, E)) == 3940, "K55 cycles")
        if punched:
            check(strong == [0, 4, 6] and totals == [0, 30, 0, 64, 0, 64, 0], (strong, totals))
        else:
            check(strong == [0, 2] and totals == [0, 0, 0], "K55")
            check(
                full[0] == ((0,) * 5,) + ((1,) * 5,) * 4
                and full[2] == ((0, 1, 1, 1, 1),) * 5
                and full[1] == ((0, 0, 0, 0, 1),) + ((1, 1, 1, 1, 0),) * 4,
                "K55 forms",
            )


def main():
    separation()
    levels, full, missing = tower()
    four_side(levels)
    five_side(full, missing)
    small_graphs()
    lobes()
    global_bound()
    print("PASS: all finite certificates, including all ten profiles at order 11")


if __name__ == "__main__":
    main()
