#!/usr/bin/env python3
"""Exact subset, projection and ternary incidence certificates. Standard library only."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from hashlib import sha256
from itertools import combinations, permutations, product
import json
from math import comb, factorial
from pathlib import Path


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def cap(n):
    return n * (n + 1) // 2 - 2


def tree_types(n):
    # Classify every labelled tree by a rooted code minimized over all roots.
    counts, sample = Counter(), {}
    V = range(n)
    for word in product(V, repeat=n-2):
        adj = [[] for _ in V]
        deg = [1 + word.count(i) for i in V]
        edges = []
        for x in word:
            y = deg.index(1)
            edges.append((y, x))
            deg[x] -= 1
            deg[y] -= 1
        edges.append(tuple(i for i in V if deg[i]))
        for x, y in edges:
            adj[x].append(y)
            adj[y].append(x)

        def encode(x, parent):
            return tuple(sorted(encode(y, x) for y in adj[x] if y != parent))

        key = min(encode(x, -1) for x in V)
        counts[key] += 1
        sample[key] = tuple(edges)
    require(sum(counts.values()) == n**(n-2), "tree coverage")
    require(len(sample) == {4: 2, 5: 3, 6: 6, 7: 11}[n], "tree shapes")
    return [(sample[k], counts[k]) for k in sorted(sample)]


def metrics(n, edges):
    D = [[0 if i == j else n for j in range(n)] for i in range(n)]
    for i, j in edges:
        D[i][j] = D[j][i] = 1
    for k, i, j in product(range(n), repeat=3):
        D[i][j] = min(D[i][j], D[i][k] + D[k][j])
    return D


def swaps(n, edges):
    masks = [(1 << x) | (1 << y) for x, y in edges]
    return [[s ^ b for b in masks if (s & b).bit_count() == 1] for s in range(1 << n)]


def action(c):
    table = [0]
    for x in c:
        bit = 1 << x
        table.extend([s | bit for s in table])
    return table


def distances(adj, c):
    # Reverse image-graph search, also valid for oriented generators.
    rev = [[] for _ in adj]
    for s, y in enumerate(action(c)):
        rev[y].append(s)
        for t in adj[s]:
            rev[t].append(s)
    queue = [1 << i for i in range(len(c))]
    dist = [-1] * len(adj)
    for s in queue:
        dist[s] = 0
    for s in queue:
        for t in rev[s]:
            if dist[t] < 0:
                dist[t] = dist[s] + 1
                queue.append(t)
    return dist


def reset(adj, tab):
    full = len(adj)-1
    layer = [full]
    seen = bytearray(full+1)
    seen[full] = 1
    length = 0
    while layer:
        length += 1
        new = []
        for s in layer:
            y = tab[s]
            if not (y & (y-1)):
                return length
            if not seen[y]:
                seen[y] = 1
                new.append(y)
            for t in adj[s]:
                if not seen[t]:
                    seen[t] = 1
                    new.append(t)
        layer = new
    raise ArithmeticError("unreachable")


def merge(n, u, w):
    return tuple(w if i == u else i for i in range(n))


def exact_subset(S, D, u, w):
    if len(S) == 1:
        return 0
    extra = min([1] + [D[x][w] - D[x][u] for x in S])
    return len(S)-1 + sum(D[x][u] for x in S) + extra


def idempotents(n, trees):
    V = range(n)
    by_k = Counter()
    cases = subsets = rotations = 0
    peaks = {}
    for edges, mult in trees:
        D = metrics(n, edges)
        adj = swaps(n, edges)
        for u in V:
            path_end = (sum(u in e for e in edges) == 1 and
                        max(sum(x in e for e in edges) for x in V) <= 2)
            require((sum(D[u]) == comb(n, 2)) == path_end, "transmission equality")
            for w in V:
                k = D[u][w]
                if not k:
                    continue
                cases += 1
                by_k[k] += mult
                c = merge(n, u, w)
                dist = distances(adj, c)
                for s in range(1, 1 << n):
                    S = [i for i in V if (s >> i) & 1]
                    require(dist[s] == exact_subset(S, D, u, w), "survivor formula")
                    subsets += 1
                target = n-1 + sum(D[u]) - k
                require(dist[-1] == target <= cap(n), "full set")
                peaks[k] = max(peaks.get(k, 0), target)
                if k == 1:
                    for r in V:
                        if D[u][r] == 2 and D[w][r] == 1:
                            f = list(V)
                            f[u] = f[w] = r
                            f[r] = w
                            d = distances(adj, f)
                            value = [0 if s.bit_count() < 2 else
                                     s.bit_count()-2 + sum(D[u][i] for i in V if s >> i & 1)
                                     for s in range(1 << n)]
                            require(d[-1] == target, "three-vertex map")
                            require(all(value[s] <= 1+value[t] for s, t in enumerate(action(f))),
                                    "three-vertex drop")
                            rotations += 1
    require(sum(by_k.values()) == n**(n-2)*n*(n-1), "ordered pairs")
    require(all(peaks[k] == cap(n)+1-k for k in range(1, n)), "peaks")
    return dict(trees=n**(n-2), shapes=len(trees), bfs=cases, subsets=subsets,
                labelled_by_distance=dict(by_k), maxima=peaks,
                labelled_nonedge=sum(by_k.values())-by_k[1], three_vertex_cases=rotations)


def graph_types(n):
    V = range(n)
    pairs = list(combinations(V, 2))
    bit = {e: 1 << j for j, e in enumerate(pairs)}
    relabel = [[bit[tuple(sorted((p[x], p[y])))] for x, y in pairs]
               for p in permutations(V)]
    seen = set()
    for mask in range(1 << len(pairs)):
        if mask in seen:
            continue
        idx = [j for j in range(len(pairs)) if mask >> j & 1]
        orbit = {sum(row[j] for j in idx) for row in relabel}
        seen.update(orbit)
        edges = [pairs[j] for j in idx]
        if max(metrics(n, edges)[0]) < n:
            yield edges, len(orbit)
    require(len(seen) == 1 << len(pairs), "graph coverage")


def all_rank_one_defects(n):
    V = range(n)
    # Distinct kernel pairs, then every injection of the n-1 blocks.
    maps = []
    for p, q in combinations(V, 2):
        for v in permutations(V, n-1):
            c = v[:q] + (v[p],) + v[q:]
            maps.append((c, action(c), c[p] in (p, q)))
    require(len(maps) == comb(n, 2)*factorial(n), "rank count")
    graphs = labelled = 0
    hist = Counter()
    nonreturn = Counter()
    for edges, mult in graph_types(n):
        graphs += 1
        labelled += mult
        adj = swaps(n, edges)
        for c, tab, returns in maps:
            rt = reset(adj, tab)
            hist[rt] += 1
            if not returns:
                nonreturn[rt] += 1
    require((graphs, labelled) == {4: (6, 38), 5: (21, 728), 6: (112, 26704)}[n],
            "graph census")
    require(sum(hist.values()) == graphs*len(maps), "rank search")
    require(max(hist) == max(nonreturn) == cap(n), "rank maximum")
    return dict(graphs=labelled, shapes=graphs, per_shape=len(maps), searches=sum(hist.values()),
                maximum=max(hist), histogram=dict(hist), nonreturning=dict(nonreturn))


def obstructions():
    adj = swaps(4, [(0, 1), (1, 2), (2, 3)])
    f = (2, 2, 1, 3)
    d = distances(adj, f)
    require(action(f)[11] == 12 and d[12] == 5 and d[15] == 8, "routing obstruction")
    g = (2, 2, 3, 1)
    def phi(s):
        return s.bit_count()-2 + sum(i for i in range(4) if s >> i & 1)
    t = action(g)[11]
    require(t == 6 and phi(11)-phi(t) == 2, "dual obstruction")
    return dict(routing_map=f, subset=[2, 3], budget=4, exact=d[12], full=d[15],
                drop_map=g, source=[0, 1, 3], image=[1, 2], drop=phi(11)-phi(t))


def all_singular_seven(trees):
    # A collision can be routed by matching two tokens to its inputs.
    n = 7
    V = range(n)
    pairs = list(combinations(V, 2))
    sets = [tuple(i for i in V if s >> i & 1) for s in range(1 << n)]
    pre = [[(i, j) for i in S for j in S if i != j] for S in sets]
    ranges = defaultdict(list)
    for r, R in enumerate(sets):
        if 0 < len(R) < n:
            groups = [[s for s, S in enumerate(sets) if len(S) == j and s & r == s]
                      for j in range(2, len(R)+1)]
            ranges[len(R)].append((R, groups))

    def partitions(t, k):
        if len(t) == n:
            if k < n:
                yield t, k
            return
        for v in range(k+1):
            yield from partitions(t+(v,), max(k, v+1))

    easy = direct = largest = 0
    for edges, _ in trees:
        D = metrics(n, edges)
        adj = swaps(n, edges)
        cost = {(p, q): [min((D[i][p]+D[j][q] for i, j in P), default=0)
                         for P in pre] for p, q in pairs}
        for labels, k in partitions((), 0):
            tables = [cost[p, q] for p, q in pairs if labels[p] == labels[q]]
            route = list(map(min, zip(*tables)))
            for R, groups in ranges[k]:
                bound = k + sum(max(route[s] for s in group) for group in groups)
                if bound <= cap(n):
                    easy += factorial(k)
                else:
                    for v in permutations(R):
                        c = tuple(v[i] for i in labels)
                        direct += 1
                        largest = max(largest, reset(adj, action(c)))
    require(easy + direct == 11*(7**7-factorial(7)), "singular coverage")
    require((easy, direct) == (8935853, 67680) and largest <= 26, "seven-state split")
    path = swaps(n, [(x, x+1) for x in range(n-1)])
    sharp = reset(path, action(merge(n, 0, 1)))
    require(sharp == 26, "path witness")
    return dict(by_routing=easy, by_search=direct, residual_max=largest,
                total=easy+direct, maximum=sharp, rank_six=11*comb(7, 2)*factorial(7))


def cycles(n):
    V = range(n)
    letters = list(combinations(V, 2))
    for a, b, c in combinations(V, 3):
        letters.extend([(a, b, c), (a, c, b)])
    tables = []
    for cyc in letters:
        f = list(V)
        for i, j in zip(cyc, cyc[1:]+cyc[:1]):
            f[i] = j
        tables.append(action(f))
    count = bad = closed_count = 0
    excess = Counter()
    for mask in range(1 << len(letters)):
        idx = [j for j in range(len(letters)) if mask >> j & 1]
        use = [letters[j] for j in idx]
        edges = {tuple(sorted(e)) for c in use for e in combinations(c, 2)}
        D = metrics(n, edges)
        if max(D[0]) == n:
            continue
        closed = all(len(c) == 2 or (c[0], c[2], c[1]) in use for c in use)
        adj = [list({tables[j][s] for j in idx} - {s}) for s in range(1 << n)]
        clique = swaps(n, edges)
        if closed:
            require(all(set(a) == set(b) for a, b in zip(adj, clique)), "clique equality")
        for a, b in edges:
            for u, w in [(a, b), (b, a)]:
                count += 1
                closed_count += int(closed)
                rt = reset(adj, action(merge(n, u, w)))
                gap = rt - (n-2 + sum(D[u]))
                require(gap >= 0 and (not closed or not gap), "directed lower bound")
                excess[gap] += 1
                bad += int(gap > 0)
    require(bad > 0 and closed_count > 0, "orientation matters")
    if n == 3:
        require(distances([[t] for t in action((1, 2, 0))], merge(3, 0, 1))[-1] == 4,
                "triangle")
    return dict(cases=count, inverse_closed=closed_count, strict=bad, gaps=dict(excess))


def kraw(n, j, i):
    return sum((-1)**a * 2**(j-a)*comb(i, a)*comb(n-i, j-a) for a in range(j+1))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def pair(n, primal, dual):
    # Certificate for max sum x subject to B x <= b and x >= 0.
    B = [[-kraw(n, j, i) for i in range(1, n+1)] for j in range(1, n+1)]
    B.append([F(1, 2**i) for i in range(1, n+1)])
    b = [kraw(n, j, 0) for j in range(1, n+1)] + [1]
    x, y = list(map(F, primal)), list(map(F, dual))
    require(min(x) >= 0 and min(y) >= 0 and all(dot(row, x) <= t for row, t in zip(B, b)), "primal")
    require(all(dot(col, y) >= 1 for col in zip(*B)), "dual")
    opt = 1+sum(x)
    require(opt == 1+dot(b, y), "strong duality witness")
    u = [F(comb(n, i)*2**i, 2**n-1) for i in range(1, n+1)]
    require(dot(B[-1], u) == 1, "uniform box")
    for row, t in zip(B[:-1], b[:-1]):
        require(t-dot(row, u) == t*(1-F(1, 2**n-1)) > 0, "all harmonics")
    require(opt > 1+sum(u) > F(3, 2)**n, "uniform witness is suboptimal")
    return dict(optimum=opt, uniform=1+sum(u), primal=x, dual=y)


def rainbow(x, y, z):
    return any(len({a, b, c}) == 3 for a, b, c in zip(x, y, z))


def valid(C):
    return len(set(C)) == len(C) and all(rainbow(*tr) for tr in combinations(C, 3))


def hd(x, y):
    return sum(a != b for a, b in zip(x, y))


@cache
def universe(n):
    words = list(product(range(3), repeat=n))
    pos = {x: i for i, x in enumerate(words)}
    masks = [[sum(1 << i for i, x in enumerate(words) if x[j] == a)
              for a in range(3)] for j in range(n)]
    table = []
    for x in words:
        row = []
        for y in words:
            mask = 0
            for j, (a, b) in enumerate(zip(x, y)):
                if a != b:
                    mask |= masks[j][3-a-b]
            row.append(mask)
        table.append(row)
    return words, pos, table


def codes(n):
    words, _, T = universe(n)

    def visit(ids, pool):
        if ids:
            yield tuple(words[x] for x in ids)
        while pool:
            z = (pool & -pool).bit_length()-1
            pool ^= 1 << z
            rest = pool
            for x in ids:
                rest &= T[x][z]
            yield from visit(ids+[z], rest)

    return list(visit([], (1 << len(words))-1))


@cache
def orders(col):
    counts = [col.count(i) for i in range(3)]
    return [p for p in permutations(range(3))
            if all(counts[i] <= counts[j] or p[i] < p[j] for i, j in product(range(3), repeat=2))]


def normal(C):
    # Only alphabet permutations, coordinate permutations and row sorting.
    # Keep every tie for the smallest sorted prefix.
    def extend(rows, cols):
        if not cols:
            return tuple(sorted(rows))
        options = []
        best = None
        for i, col in enumerate(cols):
            for p in orders(col):
                nxt = tuple(a+(p[b],) for a, b in zip(rows, col))
                key = tuple(sorted(nxt))
                if best is None or key < best:
                    best, options = key, []
                if key == best:
                    options.append((nxt, cols[:i]+cols[i+1:]))
        return min(extend(*opt) for opt in options)

    return extend(((),)*len(C), tuple(zip(*C)))


def enlarge(base, size):
    # Puncture the first coordinate after discarding its smallest class.
    # Reinsert it in all ways. The two surviving classes form a trifferent code.
    n = len(base[0][0])
    words, pos, T = universe(n)
    known = set()
    trials = 0
    for C in base:
        k = size-len(C)
        if k < 1 or k > size//3:
            continue
        ids = [pos[x] for x in C]
        for a in range(k, len(C)//2+1):
            for A in combinations(ids, a):
                if 2*a == len(C) and ids[0] not in A:
                    continue
                D = [i for i in ids if i not in A]
                trials += 1
                mask = (1 << len(words))-1
                for G in (A, D):
                    for x, y in combinations(G, 2):
                        mask &= T[x][y]
                if mask.bit_count() < k:
                    continue

                def visit(J, pool):
                    if len(J) == k:
                        L = tuple((j,)+words[x] for j, G in enumerate((A, D, J)) for x in G)
                        require(valid(L), "triple extension")
                        known.add(normal(L))
                        return
                    while pool.bit_count() >= k-len(J):
                        z = (pool & -pool).bit_length()-1
                        pool ^= 1 << z
                        rest = pool
                        for x in ids+J:
                            rest &= T[x][z]
                        visit(J+[z], rest)

                visit([], mask)
    return sorted(known), trials


def triple_bounds(small):
    good, bad = ("000", "110", "220"), ("000", "110", "101")
    require(valid(good) and not valid(bad) and
            all(hd(x, y) == 2 for C in (good, bad) for x, y in combinations(C, 2)), "same pairs")
    data = {
        3: ([0, 3, 2], ["1/6", 0, 0, 4]),
        4: ([0, 0, 8, 0], ["1/7", 0, 0, 0, "48/7"]),
        5: ([0, 0, "22/5", "36/5", 0], ["1/5", 0, 0, 0, 0, "48/5"]),
        6: ([0, 0, "4/23", "348/23", 0, "48/23"], ["31/138", "5/138", 0, 0, 0, 0, "288/23"])
    }
    three = sorted({normal(C) for C in small if len(C) >= 5})
    require(max(map(len, small)) == 6 and len(three) == 3, "base")
    splits = {}
    four = []
    for m in (7, 8, 9):
        group, trials = enlarge(three, m)
        splits[f"4,{m}"] = [trials, len(group)]
        four.extend(group)
    # A putative 11-set must retain 8..9 words. A 10-set retains 7..9.
    # A putative 14-set must retain exactly 10. Only a witness is needed for 13.
    five, trials = enlarge(four, 10)
    splits["5,10"] = [trials, len(five)]
    for base, n, m in [(four, 5, 11), (five, 6, 14)]:
        group, trials = enlarge(base, m)
        require(trials > 0 and not group, "forbidden size")
        splits[f"{n},{m}"] = [trials, len(group)]
    six, trials = enlarge(five, 13)
    splits["6,13_from_10"] = [trials, len(six)]
    table = {}
    for n, base, m in [(3, three, 6), (4, four, 9), (5, five, 10), (6, six, 13)]:
        C = max(base, key=len)
        require(valid(C) and len(C) == m and all(len(x) == n for x in C), "attainment")
        row = pair(n, *data[n])
        row.update(exact=m, gap=row["optimum"]-m, witness=["".join(map(str, x)) for x in C])
        table[n] = row
    return dict(table=table, splits_and_outputs=splits, equal_distances=[good, bad])


def rows(m):
    if m <= 3:
        return F(m-1, 3), F(m-1, 5)
    return F(1, 2)+F(1, 6*3**(m-3)), F(7, 25)


def bound(n, m):
    r, t = rows(m)
    return (2+r-F(1, 3**n))*F(m-1, m) + F(5, 6)**n*(1+2*t)


def recursion():
    r = F(2, 3)
    steps = []
    for m in range(3, 13):
        require(r == rows(m)[0], "row iteration")
        C = [(0,), (1,), (2,)]
        for _ in range(m-3):
            x = C[0]
            C = [(0,)+x, (1,)+x]+[(2,)+y for y in C[1:]]
        require(valid(C) and sum(F(1, 3**hd(C[0], y)) for y in C[1:]) == r, "sharp row")
        steps.append([m, r, 2*(1+r)])
        r = max(F(4, 9), (1+r)/3)
    require([s[2] for s in steps[:4]] == [F(10, 3), F(28, 9), F(82, 27), F(244, 81)],
            "coefficients")
    require((1+F(1, 2))/3 == F(1, 2) > F(4, 9), "fixed point")
    require(F(1, 5)+F(2, 5)**2/2 == F(7, 25), "cross term row")
    finite = {}
    M = 3
    for n in range(1, 8):
        peak, size = max((bound(n, m), m) for m in range(1, M+1))
        require(peak == F(55, 18) if n == 1 else peak < 3, "finite peak")
        finite[n] = dict(cap=M, majorant=peak, size=size)
        M = 3*M//2
    # For m >= 3, (m-1) <= 15 * 3^(m-3), by induction (m <= 3(m-1)).
    # The H >= 1/m saving absorbs the positive row correction.
    tail = F(5, 2)+F(9, 5)*F(5, 6)**8
    require(2 <= 15 and tail < 3, "tail")
    # Verify the component inequality after clearing denominators.
    for a, b in product(range(32), repeat=2):
        require((4+a+b)*(1+a+b)-4*(1+a)*(1+b) == a+b+(a-b)**2, "bipartite")
    return dict(row_steps=steps, fixed_row=F(1, 2), finite=finite, tail_at_eight=tail,
                optimal_uniform=F(55, 18), asymptotic_upper=F(5, 2))


def embed(C):
    return [sum((x+1) << (2*j) for j, x in enumerate(w)) for w in C]


def triple_collisions(C):
    # Count repeated sums of unordered triples of distinct words, beyond the first.
    W = embed(C)
    counts = Counter(x ^ y ^ z for x, y, z in combinations(W, 3))
    return sum(t-1 for t in counts.values()), sum(comb(t, 2) for t in counts.values())


@cache
def characters(n):
    # Encode the alternating form by swapping the two bits of each frequency block.
    out = []
    for v in product(range(4), repeat=n):
        mask = sum(((x >> 1) | ((x & 1) << 1)) << (2*j) for j, x in enumerate(v))
        out.append((mask, 1 << v.count(0)))
    return out


def projections(C, weights):
    n, m = len(C[0]), len(C)
    words = embed(C)
    A = sum(w*w for w in weights)
    # Direct Fourier numerator times 2^n.
    direct = sum(mult * sum(-a if (x & mask).bit_count() % 2 else a
                            for x, a in zip(words, weights))**4
                 for mask, mult in characters(n))
    expanded = 0
    for I in range(1 << n):
        k = n-I.bit_count()
        mask = sum(3 << (2*j) for j in range(n) if I >> j & 1)
        z = [x & mask for x in words]
        L = Counter(z)
        R = Counter()
        edges = Counter()
        charge = 0
        for i, j in combinations(range(m), 2):
            v = z[i] ^ z[j]
            a, b = weights[i], weights[j]
            R[v] += 2*a*b
            if v:
                edges[v] += 1
            # Twice the proposed ordered-pair coefficient, summed in both orders.
            charge += (2+L[z[i]]+L[z[j]]-2*int(v == 0))*a*a*b*b
        require(sum(l-1 for l in L.values()) <= 2**k, "zero forest")
        forest = Counter()
        for x, y in combinations(L, 2):
            forest[x ^ y] += L[x]+L[y]-1
        require(set(edges) == set(forest) and all(t <= 2**k for t in forest.values()),
                "nonzero forests")
        require(sum(t*t for t in R.values()) <= (1 << k)*charge, "local charge")
        R[0] += A
        expanded += 4**(n-k)*sum(t*t for t in R.values())
    require(direct == expanded, "Parseval")
    value = F(direct, 6**n*A*A)
    require(value <= bound(n, m) <= F(55, 18), "Fourier ratio")
    return value


def moment(small, extra):
    counts = [len(C) for C in small]
    require(counts == [7, 102, 4770], "small code census")
    collisions = [triple_collisions(C) for C in small[-1]]
    repeats, pairs = map(sum, zip(*collisions))
    require(repeats == pairs == 360, "triple sums")
    W = embed(
        [tuple(map(int, w)) for w in ("000", "011", "102", "121", "212", "220")])
    require(W[0] ^ W[4] ^ W[5] == W[1] ^ W[2] ^ W[3], "six words")
    peak = F(0)
    total = 0
    for family in small+[extra]:
        for C in family:
            m = len(C)
            for x in C:
                ds = [hd(x, y) for y in C if x != y]
                require(sum(F(1, 2**d) for d in ds) <= 1, "box row")
                for base, r in zip((3, 5), rows(m)):
                    require(sum(F(1, base**d) for d in ds) <= r, "incidence row")
            for weights in ([1]*m, list(range(1, m+1))):
                peak = max(peak, projections(C, weights))
                total += 2**len(C[0])
    require(peak == projections(((0,), (1,), (2,)), [1, 1, 1]) == F(55, 18), "line")
    return dict(census=counts, repeated_sums=repeats, equal_sum_pairs=pairs,
                projected_tests=total, peak=peak, majorant=recursion())


def main():
    certificate = {}
    for n in range(4, 8):
        trees = tree_types(n)
        certificate[f"trees_{n}"] = idempotents(n, trees)
    certificate["singular_seven"] = all_singular_seven(trees)
    certificate["rank_defect_one"] = {n: all_rank_one_defects(n) for n in range(4, 7)}
    certificate["obstructions"] = obstructions()
    certificate["cycles"] = {n: cycles(n) for n in (3, 4)}
    print("PASS subset distances, singular maps and oriented cycles", flush=True)
    small = [codes(n) for n in (1, 2, 3)]
    T = triple_bounds(small[-1])
    certificate["triples"] = T
    extra = [[tuple(map(int, w)) for w in T["table"][n]["witness"]] for n in (4, 5, 6)]
    certificate["moment"] = moment(small, extra)
    print("PASS pair duals, forbidden triples, projections and row bounds")
    canonical = json.loads(json.dumps(certificate, default=str))
    blob = json.dumps(canonical, sort_keys=True, separators=(",", ":")).encode()
    digest = sha256(blob).hexdigest()
    record = {"payload": canonical, "sha256": digest}
    dest = Path(__file__).with_name("DEPTH_TWO_CERT.json")
    dest.write_bytes((json.dumps(record, sort_keys=True, indent=2)+"\n").encode())
    print("CERT_SHA256", digest)


if __name__ == "__main__":
    main()
