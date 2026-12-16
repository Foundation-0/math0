"""Exact finite certificates for six thresholds. See README.md for the proofs."""

from collections import Counter, deque
from itertools import combinations, permutations, product
from math import comb, factorial, isqrt
from fractions import Fraction as Q
from pathlib import Path
import hashlib, json
from functools import lru_cache


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def tree_forms(n):
    """Canonical rooted parentheses. Forget the root by taking the least string."""

    def signature(tree):
        adj = [[] for _ in range(len(tree) + 1)]
        for i, j in tree:
            adj[i].append(j)
            adj[j].append(i)

        def branch(i, parent):
            return (
                "(" + "".join(sorted(branch(j, i) for j in adj[i] if j != parent)) + ")"
            )

        return min(branch(i, -1) for i in range(len(adj)))

    path = tuple(zip(range(n - 1), range(1, n)))
    trees = [()]
    for size in range(1, n):
        by_key = {}
        for T in trees:
            for v in range(size):
                E = T + ((v, size),)
                by_key[signature(E)] = E
        trees = by_key.values()
    by_key[signature(path)] = path
    return sorted(by_key.values())


def swaps(n, T):
    return [
        tuple(s ^ ((1 << i) | (1 << j)) for i, j in T if ((s >> i) ^ (s >> j)) & 1)
        for s in range(1 << n)
    ]


def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s -= b


def reset(edges, f):
    """Forward level search, caching the image of each half of a subset."""

    def table(xs):
        t = [0]
        for i in xs:
            bit = 1 << i
            t.extend([s | bit for s in t])
        return t

    a, b = table(f[:4]), table(f[4:])
    seen = bytearray(len(edges))
    layer = [len(edges) - 1]
    seen[-1] = 1
    h = 0
    while layer:
        h += 1
        fresh = []
        for s in layer:
            t = a[s & 15] | b[s >> 4]
            if not t & (t - 1):
                return h
            if not seen[t]:
                seen[t] = 1
                fresh.append(t)
            for v in edges[s]:
                if not seen[v]:
                    seen[v] = 1
                    fresh.append(v)
        layer = fresh
    raise ArithmeticError("no reset")


PREFIXES = (
    (1, 1),
    (2, 2, 1),
    (3, 3, 1, 2),
    (3, 3, 2, 1),
    (4, 4, 2, 1, 3),
    (4, 4, 2, 3, 1),
)


def goal(n):
    return n * (n + 1) // 2 - 2


def trees(n):
    """Group by collision, duplicate image and omission, then try a greedy upper word."""
    forms = tree_forms(n)
    V = range(n)
    full = (1 << n) - 1
    groups = {
        (r, w): [
            s
            for s in range(1, full)
            if s >> r & 1 and not s >> w & 1 and s.bit_count() >= 2
        ]
        for r, w in permutations(V, 2)
    }
    counts = Counter()
    winners = []
    fork = []
    for tree in forms:
        E = swaps(n, tree)
        path = tree == tuple(zip(range(n - 1), range(1, n)))
        for i, j in combinations(V, 2):
            p = (1 << i) | (1 << j)
            d = [99] * (full + 1)
            queue = deque()
            for s in range(1, full + 1):
                if s & p == p:
                    d[s] = 0
                    queue.append(s)
            while queue:
                u = queue.popleft()
                for v in E[u]:
                    if d[v] == 99:
                        d[v] = d[u] + 1
                        queue.append(v)
            for (r, w), G in groups.items():
                mx = [0] * n
                for s in G:
                    k = s.bit_count()
                    if d[s] > mx[k]:
                        mx[k] = d[s]
                tag = "path" if path else "branch"
                if sum(mx) + n - 1 < goal(n):
                    counts[tag + "_bound"] += factorial(n - 2)
                    continue
                counts[tag + "_search"] += factorial(n - 2)
                proto = [r] * n
                rem = [v for v in V if v != i and v != j]
                for order in permutations(v for v in V if v != r and v != w):
                    for x, y in zip(rem, order):
                        proto[x] = y
                    # Route actual occupied sets along one shortest preparation.
                    s = full ^ (1 << w)
                    cost = 1
                    for k in range(n - 1, 1, -1):
                        cost += 1 + d[s]
                        if cost + sum(mx[:k]) + k - 2 < goal(n):
                            break
                        if k == 2:
                            h = reset(E, proto)
                            check(h <= goal(n), "reset upper")
                            if h == goal(n):
                                if path:
                                    winners.append(tuple(proto))
                                else:
                                    fork.append((tree, tuple(proto)))
                            break
                        while d[s]:
                            for v in E[s]:
                                if d[v] < d[s]:
                                    s = v
                                    break
                        s ^= p
                        t = 1 << r
                        while s:
                            bit = s & -s
                            t |= 1 << proto[bit.bit_length() - 1]
                            s ^= bit
                        s = t
    check(
        sum(counts.values()) == len(forms) * comb(n, 2) * factorial(n), "tree coverage"
    )
    fixed = set()
    for f in PREFIXES:
        if len(f) <= n:
            g = f + tuple(range(len(f), n))
            fixed.update((g, tuple(n - 1 - i for i in reversed(g))))
    check(fixed <= set(winners), "prefix family")
    check(
        (len(winners), len(fork))
        == {4: (8, 0), 5: (16, 2), 6: (18, 2), 7: (12, 0), 8: (12, 0)}[n],
        "equality census",
    )
    return dict(
        branching=fork,
        shapes=len(forms),
        counts=dict(counts),
        winners=sorted(winners),
        extra=sorted(set(winners) - fixed),
        maximum=goal(n),
    )


def path_proof():
    # Difference constraints with a terminal price at the doubled image.
    tables = {}
    for f in PREFIXES:
        k = len(f)
        E = swaps(k, list(zip(range(k - 1), range(1, k))))
        top = 1 << (k - 1)
        p = [10**5] * (2 * top)
        p[top] = 0
        constraints = []
        for s, N in enumerate(E):
            mask = 0
            for i in bits(s):
                mask |= 1 << f[i]
            constraints.extend((s, t, 1) for t in N + (mask,))
            if s < top:
                constraints.extend([(s, s + top, -k), (s + top, s, k + 2)])
        for _ in p:
            for s, t, c in constraints:
                p[s] = min(p[s], p[t] + c)
        check(all(p[s] <= p[t] + c for s, t, c in constraints), "prefix prices")
        check(p[top] == 0 and p[-1] == goal(k) == reset(E, f), "prefix value")
        tables[",".join(map(str, f))] = p
    # Check a reverse induction obstruction on the last two occupied sites.
    E = swaps(4, [(0, 1), (1, 2), (2, 3)])
    f = (2, 2, 1, 3)
    check(
        all(
            sum(bits(s)) - sum({f[i] for i in bits(s)}) <= 1
            for s in range(16)
            if s & 3 != 3
        ),
        "nonmerge price",
    )
    return dict(potentials=tables, finite=[trees(n) for n in range(4, 9)])


def polygons():
    cases = [
        (
            1,
            [(-81, 0), (-14, 10), (55, -3), (81, -69), (14, -79), (-55, -66)],
            [(125207110312014, -312048656848480), (456666319205128, -443989583799501)],
        ),
        (
            2,
            [(-147, 0), (-29, 24), (81, 17), (147, -75), (29, -99), (-81, -92)],
            [(192551886235430, -295229861943063), (816944304137251, -548165963076762)],
        ),
        (
            1,
            [(-96, 0), (-26, 10), (26, 10), (96, 0), (67, -62), (0, -85), (-67, -62)],
            [(202513244144323, -430383076661240), (628616870411081, -201002389170634)],
        ),
        (
            2,
            [
                (-125, 35),
                (-45, 41),
                (45, 41),
                (125, 35),
                (80, -35),
                (0, -36),
                (-80, -35),
            ],
            [(385261267062863, -67957889734616), (861197277591578, 115806571411885)],
        ),
    ]
    out = []
    cases.extend(
        [
            (
                1,
                [
                    (-118, 0),
                    (-43, 26),
                    (43, 26),
                    (118, 0),
                    (79, -69),
                    (0, -71),
                    (-79, -69),
                ],
                [
                    (0, -124920526540827),
                    (431030160274804, -275686635819034),
                    (705258766435623, -191538354779794),
                ],
            ),
            (
                2,
                [
                    (-145, 0),
                    (-44, 13),
                    (44, 13),
                    (145, 0),
                    (102, -74),
                    (0, -96),
                    (-102, -74),
                ],
                [
                    (0, -365189257255199),
                    (408625722873430, -510197739214217),
                    (914629503521912, -127153899381820),
                ],
            ),
            (
                1,
                [
                    (-132, 0),
                    (-47, 8),
                    (47, 8),
                    (132, 0),
                    (106, -76),
                    (26, -104),
                    (-26, -104),
                    (-106, -76),
                ],
                [
                    (0, -302824886348142),
                    (901625201456824, -241210183233637),
                    (584098649173835, -462550553050554),
                ],
            ),
            (
                2,
                [
                    (-167, 0),
                    (-63, 14),
                    (63, 14),
                    (167, 0),
                    (110, -101),
                    (18, -112),
                    (-18, -112),
                    (-110, -101),
                ],
                [
                    (0, -161547702362409),
                    (629761845214867, -487614267302195),
                    (1137885980119965, -359087833756721),
                ],
            ),
        ]
    )
    rad = Q(1, 10**10)
    for alpha, V, seed in cases:
        points = seed + [
            (-x, V[3][1] * 10**13 - y if len(V) == 6 else y) for x, y in seed if x
        ]
        P = [(Q(x, 100), Q(y, 100)) for x, y in V]
        W = [(Q(x, 10**15), Q(y, 10**15)) for x, y in points]
        for (x, y), (a, b) in combinations(W, 2):
            check(max(abs(x - a), abs(y - b)) > 2 * rad, "overlap")
        for u, v in zip(P, P[1:] + P[:1]):
            a, b = u
            dx, dy = v[0] - a, v[1] - b
            for z in P + W:
                if z in (u, v):
                    continue
                check(
                    dx * (z[1] - b) - dy * (z[0] - a) < -rad * (abs(dx) + abs(dy)),
                    "orientation",
                )
        ratios = []
        floor = []
        for x, y in W:
            s = alpha + 2
            X = Y = A = B = C = E = L = Q(0)
            for a, b in P:
                i, j = a - x, b - y
                r = i * i + j * j
                low = r - 2 * rad * (abs(i) + abs(j))
                check(low > 0, "singularity")
                unit = 10**36
                w = Q(isqrt(unit**2 * r.denominator**s // r.numerator**s), unit)
                check(w * w * r**s <= 1 < (w + Q(1, unit)) ** 2 * r**s, "power")
                X += i * w
                Y += j * w
                A += w * (s * i * i / r - 1)
                B += w * s * i * j / r
                C += w * (s * j * j / r - 1)
                E += (abs(i) + abs(j)) / unit
                L += Q(s + 1, unit) + 2 * rad * s * (s + 5) * max(1, low**-4)
            det = A * C - B * B
            bound = (A - L) * (C - L) - (abs(B) + L) ** 2
            check(A > L and C > L and bound > 0, "Hessian")
            ratio = max(
                abs(u * X + v * Y) + (abs(u) + abs(v)) * (E + 2 * rad * L)
                for u, v in [(C, -B), (-B, A)]
            ) / (rad * det)
            check(0 <= ratio < 1, "inclusion")
            ratios.append(1 + ratio * 10**8 // 1)
            floor.append(bound * 10**8 // 1)
        out.append(
            dict(
                alpha=alpha,
                vertices100=V,
                centres1e15=points,
                ratio_upper1e8=ratios,
                det_lower1e8=floor,
            )
        )
    check(sum(len(r["centres1e15"]) for r in out) == 36, "boxes")
    # Far pole quartic at ordinate one, d=(alpha+2)/2.
    for d, h in product([Q(j, 2) for j in range(3, 16)], (Q(2), Q(180, 31), Q(9))):
        e2 = d / 4
        e3 = -d * (d + 1) / 12
        e4 = d * (d + 1) * (d + 2) / 48
        W = d - 1
        K = (
            2 * (e2 / 4 + 3 * e3 / 2 + e4)
            + W * e2 / h**2
            - (2 * (e2 + 3 * e3) - 4 * e2 * W / h) ** 2 / (4 * W * d)
        )
        q = 2 * d**3 - 11 * d**2 + 4 * d + 2
        check(K == d * q / (48 * W) - d * d / (4 * h), "quartic")
        check(31 * d * W - 15 * q == (6 - d) * (30 * d * d - 16 * d - 5), "factor")
    check(
        (20 * (1 - Q(5, 6) ** 9) - 1) / 64 > Q(1, 5) > Q(1, 3) * Q(9, 10) ** 5,
        "force gap",
    )
    return out


# Polynomials in one variable, low coefficient first.
def plus(*rows):
    return [sum(r[i] for r in rows if len(r) > i) for i in range(max(map(len, rows)))]


def scale(row, k):
    return [a * k for a in row]


def times(r, s):
    out = [0] * (len(r) + len(s) - 1)
    for i, a in enumerate(r):
        for j, b in enumerate(s):
            out[i + j] += a * b
    return out


def bern(p):
    n = len(p) - 1
    return [
        sum(c * Q(comb(k, i), comb(n, i)) for i, c in enumerate(p[: k + 1]))
        for k in range(n + 1)
    ]


def split_coeffs(P):
    a = []
    b = []
    while P:
        a.append(P[0])
        b.append(P[-1])
        P = [(x + y) / 2 for x, y in zip(P, P[1:])]
    return a, b[::-1]


def prove(p, conditions, label):
    # Strict positivity on a closed subset of [0,1].
    def visit(B, C, d):
        if any(max(c) < 0 for c in C) or min(B) > 0:
            return 1, d
        check(d < 32, (label, d, B[0], B[-1]))
        (a, b), *g = map(split_coeffs, [B] + C)
        l, i = visit(a, [u for u, v in g], d + 1)
        r, j = visit(b, [v for u, v in g], d + 1)
        return l + r, max(i, j)

    return visit(bern(p), [bern(q) for q in conditions], 0)


def moment_cuts():
    """Clear denominators and certify all chamber boundaries by subdivision."""
    # x=X/T, y=Y/T on each boundary in the first quadrant.
    counts = Counter()
    depth = 0
    for arc, (X, Y, T) in enumerate(
        [
            ([1, -1], [0], [1]),
            ([0], [0, 1], [1]),
            ([1, 0, -1], [0, 2], [1, 0, 1]),
            ([2, 0, 2], [1, 4], [4, -2, -4]),
            ([2, 0, 2], [1, -4], [4, 2, -4]),
        ]
    ):
        R = [[1]]
        I = [[0]]
        D = [[1]]
        for j in range(8):
            r, i = R[-1], I[-1]
            R.append(plus(times(X, r), scale(times(Y, i), -1)))
            I.append(plus(times(X, i), times(Y, r)))
            D.append(times(D[-1], T))

        def row(V, c):
            return plus(
                *(scale(times(V[j], D[8 - j]), a) for j, a in enumerate(c) if a)
            )

        h = row(R, [137, 0, 72, 0, 40, 0, 64, 0, 128])
        f = row(R, [660, 0, 672, 0, -96, 0, -256])
        g = row(I, [0, 0, 589120081, 0, 490012078, 0, 105820497, 0, -36326439])
        a = row(R, [0, 780805523, 0, 166701786, 0, -208761930, 0, -129258000])
        b = row(I, [0, 396756608, 0, 615377597, 0, 291494651, 0, -18507596])
        disk = plus(D[2], scale(times(X, X), -1), scale(times(Y, Y), -1))
        boundary = plus(scale(R[2], 4), I[2], scale(D[2], -1))
        for cap in (0, 1):
            constraints = [T, X, Y, disk, scale(boundary, 2 * cap - 1)]

            def bound(p, name):
                nonlocal depth
                leaves, level = prove(p, constraints, (arc, cap, name))
                counts[name] += leaves
                depth = max(depth, level)

            unit = 10**9

            # Homogeneous errors multiplied by 1331*unit.
            def error(v, den):
                return scale(
                    plus(scale(D[8], cap * den), scale(v, -1)), 1331 * unit // den
                )

            F = error(f, 1331)
            A, B, G = [error(v, unit) for v in (a, b, g)]

            def budget(k):
                return plus(scale(h, 1331 * unit * k), scale(D[8], 2048 * 1331 * 1000))

            for sign in (1, -1):
                bound(plus(budget(9), scale(F, sign * 2048)), "mass")
                for v in [A, B, G]:
                    bound(plus(budget(13), scale(v, sign * 2048)), "sign")
                for t in (1, -1):
                    bound(
                        plus(
                            budget(26),
                            scale(F, 4096),
                            scale(A, -2048 * sign),
                            scale(B, -2048 * t),
                            scale(G, -2048 * t * sign),
                        ),
                        "coupled",
                    )
    H = Q(137 * 554 - 2 * (72 * 4 + 40 * 16 + 64 * 64 + 128 * 256), 1024)
    F = Q(660 * 554 - 2 * (672 * 4 - 96 * 16 - 256 * 64), 1331)
    eps = Q(554, 10**6)
    check(
        296 < F - Q(9, 2) * H - eps
        and F + Q(9, 2) * H + eps < 300
        and Q(13, 2) * H + eps < 2,
        "count range",
    )
    triples = []
    for m, a, b, g in product(
        [297, 298, 299], range(-1, 2), range(-1, 2), range(-1, 2)
    ):
        if abs(m - F) > Q(9, 2) * H + eps:
            continue
        if any(
            (m + s * a + t * b + s * t * g) % 4 for s, t in product((-1, 1), repeat=2)
        ):
            continue
        score = max(
            s * a + t * b + s * t * g for s, t in product((-1, 1), repeat=2)
        ) - 2 * (m - F)
        check(score > 13 * H + eps, ("survivor", m, a, b, g, score))
        triples.append([m, a, b, g])
    return dict(H=H, F=F, leaves=dict(counts), depth=depth, ruled_out=triples)


def scalar():
    cuts = moment_cuts()
    r = Q(9999, 10000)
    series = [1]
    for k, c in [(74, Q(623, 1000)), (63, -Q(943, 1250))]:
        for _ in range(k):
            series = times(series, [1, -2 * r * c, r * r])[:5]
    p = times(series, [1, -4])[:5]
    f = [1]
    for i in range(1, 5):
        f.append(-sum(z * t for z, t in zip(p[1:], reversed(f))))
    check(times(p, f)[:5] == [1, 0, 0, 0, 0], "inverse")
    gaps = []
    while len(f) > 1:
        gaps.append(f[0] - abs(f[-1]))
        f = [f[0] * u - f[-1] * v for u, v in zip(f, reversed(f))][:-1]
    check(min(gaps) > 0 and 2 * (2 * 137 + 4) + 2 == 558, "interior roots")
    # Residue expansion in the reflected root displacement.
    for t, M in product((Q(1, 4), Q(3, 5), Q(9, 10)), range(1, 24)):
        a = t * t
        A = 1 - a
        e = [0, A, A * (a - (M + 1) * A)]
        N = plus([1, -1], scale(e, M + 1), scale(times(e, e), comb(M + 2, 2)))[:3]
        Z = [1 / A, M - (1 + a) / A, (M + 1) * a + a / A - A * M * (M + 1) / 2]
        check(times(plus(Z, [0, 1]), plus([A], scale(e, a)))[:3] == N, "residue")
    cuts.update(schur=gaps, bounds=[557, 558], next_order_minimum=2 + 2 * 2**10)
    return cuts


@lru_cache(None)
def space(n):
    words = list(product(range(3), repeat=n))
    rows = [
        [sum(1 << i for i, w in enumerate(words) if w[j] == a) for a in range(3)]
        for j in range(n)
    ]
    return words, rows


@lru_cache(80000)
def good(n, x, y):
    """Bit set of words forming a rainbow somewhere with this pair."""
    W, R = space(n)
    m = 0
    for i, (a, b) in enumerate(zip(W[x], W[y])):
        if a != b:
            m |= R[i][3 - a - b]
    return m


def norm(L, n):
    """Reduce only by column permutations and independent symbol permutations."""
    W, R = space(n)
    cols = list(zip(*(W[i] for i in L)))

    def visit(a, js):
        if not js:
            return tuple(sorted(a))
        best = None
        for j in js:
            b = cols[j]
            groups = sorted(
                [tuple(sorted(x for x, y in zip(a, b) if y == i)) for i in range(3)],
                key=lambda t: (len(t), t),
            )
            key = tuple((len(t), t) for t in groups)
            if best is None or key < best:
                best = key
                choices = []
            if key == best:
                choices.append(j)
        val = None
        for j in choices:
            b = cols[j]
            sig = [
                (
                    sum(y == i for y in b),
                    tuple(sorted(x for x, y in zip(a, b) if y == i)),
                )
                for i in range(3)
            ]
            for p in permutations(range(3)):
                if sig[p[0]] <= sig[p[1]] <= sig[p[2]]:
                    perm = (p.index(0), p.index(1), p.index(2))
                    c = tuple(3 * x + perm[y] for x, y in zip(a, b))
                    z = visit(c, tuple(i for i in js if i != j))
                    if val is None or z < val:
                        val = z
        return val

    return visit((0,) * len(L), tuple(range(n)))


def split(B, n, k):
    """Cut complementary splits once. Intersect possible suffixes within each part."""
    r = len(B)
    if r < 2 * k:
        return
    T = [[good(n, x, y) for y in B] for x in B]

    def gen(A, D, i, U):
        if i == r:
            yield A, D, U
            return
        for l, h in [(A, D), (D, A)]:
            if len(l) >= (r - k):
                continue
            u = U
            for j in l:
                u &= T[i][j]
                if not u:
                    break
            if u.bit_count() >= k:
                if l is A:
                    yield from gen(A + (i,), D, i + 1, u)
                else:
                    yield from gen(A, D + (i,), i + 1, u)

    yield from gen((0,), (), 1, (1 << 3**n) - 1)


def base():
    s = set()
    for m in range(4, 7):
        for J in combinations(range(1, 27), m - 1):
            B = (0,) + J
            if all((good(3, i, j) >> l) & 1 for i, j, l in combinations(B, 3)):
                s.add(norm(B, 3))
    return sorted(s)


def compat(B, n):
    N = {}

    def near(i):
        if i not in N:
            mask = (1 << 3**n) - 1
            for j in B:
                mask &= good(n, i, j)
            N[i] = mask
        return N[i]

    return near


def extend(G, n, m):
    out = set()
    W, R = space(n)
    for B in G:
        k = m - len(B)
        if k <= 0:
            continue
        near = compat(B, n)

        def add(J, U):
            if len(J) == k:
                yield J
                return
            while U.bit_count() >= k - len(J):
                b = U & -U
                U -= b
                i = b.bit_length() - 1
                if len(J) + 1 == k:
                    yield J + (i,)
                    continue
                V = U & near(i)
                for j in J:
                    V &= good(n, i, j)
                if V.bit_count() >= k - len(J) - 1:
                    yield from add(J + (i,), V)

        for A, D, S in split(B, n, k):
            for J in add((), S):
                L = (
                    tuple(B[i] for i in A)
                    + tuple(B[i] + 3**n for i in D)
                    + tuple(i + 2 * 3**n for i in J)
                )
                match = sorted((len(A), len(D), k))

                # Pick a most balanced column except at size 15, where we
                # need every code with some part smaller than five.
                def admissible(row):
                    f = sorted(sum((t >> (x % 3**n)) & 1 for x in L) for t in row)
                    return f[0] >= k if n == 6 and m == 15 else f <= match

                if all(map(admissible, R)):
                    out.add(norm(L, n + 1))
    return sorted(out)


def clique_bound(G, n, m):
    hist = Counter()
    for B in G:
        k = m - len(B)
        if k < 1 or 2 * k > len(B):
            continue
        near = compat(B, n)
        for A, D, S in split(B, n, k):

            def partition(order):
                # A new member must conflict with every earlier member.
                groups = []
                for v in order:
                    mask = near(v)
                    for j, H in enumerate(groups):
                        if not H & mask:
                            groups[j] = H | (1 << v)
                            break
                    else:
                        groups.append(1 << v)
                return groups

            J = partition(bits(S))
            if len(J) >= k:
                J = partition(reversed(list(bits(S))))
            if len(J) >= k:
                J = partition(
                    sorted(
                        bits(S), key=lambda v: (near(v) & S).bit_count(), reverse=True
                    )
                )
            check(len(J) < k and sum(J) == S, ("cover", n, m, k, B, A, D))
            hist[f"{k},{len(J)}"] += 1
    return dict(sorted(hist.items()))


def codes():
    G = base()
    sizes = [len(G)]
    results = {}
    for n, lo, hi in ((3, 6, 9), (4, 8, 10), (5, 11, 13), (6, 15, 16)):
        if n > 3:
            results[n + 1] = clique_bound(G, n, {4: 11, 5: 14, 6: 17}[n])
        G = sum((extend(G, n, m) for m in range(lo, hi + 1)), [])
        sizes.append([sum(len(L) == m for L in G) for m in range(lo, hi + 1)])
        if n >= 4:
            results[f"code{n + 1}"] = max(G, key=len)
    results[8] = clique_bound(G, 7, 22)
    B = (
        0,
        40,
        347,
        655,
        938,
        1121,
        1190,
        1273,
        1302,
        1581,
        1764,
        1906,
        1970,
        2071,
        2181,
    )
    D = {5, 6, 7, 8, 10, 11, 14}
    results["code8"] = tuple(x + 3**7 * (i in D) for i, x in enumerate(B)) + tuple(
        2 * 3**7 + i for i in (237, 397, 421, 809, 843)
    )
    for n, m in enumerate([10, 13, 16, 20], 5):
        W = space(n)[0]
        words = [W[i] for i in results[f"code{n}"]]
        check(
            len(words) == m
            and all(
                any(len(set(z)) == 3 for z in zip(*c)) for c in combinations(words, 3)
            ),
            "attainment",
        )
        results[f"code{n}"] = ["".join(map(str, w)) for w in words]
    check(64**2 > 22 * (64 + 2 * 28 * 2), "balanced exception")
    results["base_counts"] = sizes
    results["bounds8"] = [20, 21]
    return results


def fourth():
    pair = []
    for n, X, Y in [
        (5, [0, 0, Q(22, 5), Q(36, 5), 0], [Q(1, 5), 0, 0, 0, 0, Q(48, 5)]),
        (
            6,
            [0, 0, Q(4, 23), Q(348, 23), 0, Q(48, 23)],
            [Q(31, 138), Q(5, 138), 0, 0, 0, 0, Q(288, 23)],
        ),
    ]:
        # Coefficients of the ternary distance enumerator.
        cols = []
        for i in range(n + 1):
            r = [1]
            for j in range(n):
                r = times(r, [1, -1 if j < i else 2])
            cols.append([-u for u in r[1:]] + [Q(1, 2**i)])
        bound = [-v for v in cols[0][:-1]] + [1]

        def dot(u, v):
            return sum(a * b for a, b in zip(u, v))

        check(
            min(X + Y) >= 0
            and all(dot(row, X) <= b for row, b in zip(zip(*cols[1:]), bound)),
            "pair primal",
        )
        check(
            all(dot(c, Y) >= 1 for c in cols[1:]) and dot(bound, Y) == sum(X),
            "pair dual",
        )
        pair.append(1 + sum(X))
    for u, v in product(range(30), repeat=2):
        gap = 2 + Q(u + v, 2) - Q(2 * (1 + u) * (1 + v), 1 + u + v)
        check(
            gap >= Q(int(u > 0) + int(v > 0), 6) + Q(int((u > 0) != (v > 0)), 3),
            "fibre loss",
        )
    h = Q(28, 81)
    for k in range(4):
        row = Q(k, 9) + (1 - Q(k, 4)) * Q(8, 27)
        union = Q(5, 27) if k == 3 else Q(1, 9)
        check(row - union / 3 <= h, "second shell")
    a = Q(7, 18)
    check(
        Q(4, 9) + Q(1, 9) == Q(5, 9)
        and (a + h) / 2 - Q(4, 81) < h
        and a - Q(4, 27) < h,
        "pair savings",
    )
    check(
        2 + h == Q(190, 81) < Q(43, 18) < Q(5, 2) < Q(55, 18)
        and Q(8, 3) * Q(4, 5) < 2 + h,
        "fourth",
    )
    return dict(pair=pair, leading=2 + h)


def scan_primes():
    exceptional = []
    data = {}
    count = old = 0

    def valuation(z, p):
        check(z != 0, "precision")
        v = 0
        while z % p == 0:
            z //= p
            v += 1
        return [v, z % p]

    for p in range(3, 1001, 2):
        if any(p % i == 0 for i in range(2, isqrt(p) + 1)):
            continue
        q = (2 ** (p - 1) - 1) // p
        check(q % p, "empty prefix")
        prefix = [0]
        central = 1
        for i in range(1, p // 2 + 1):
            central = central * 2 * (2 * i - 1) * pow(i, -1, p) % p
            prefix.append((prefix[-1] + central * pow(i * pow(4, i - 1, p), -1, p)) % p)
        count += p - 2
        if p <= 199:
            old = count
        digits = [(prefix[(p - 1) // s] - 8 * q) % p for s in range(3, p + 1)]
        hits = [j for j, d in enumerate(digits, 3) if not d]
        data[p] = [q % p, hits]
        if not hits:
            continue
        coeff = [comb(p, i) * comb(2 * i, i) * (-4) ** (p - i) for i in range(p + 1)]
        mod = p**6
        for s in hits:
            k = (p - 1) // s
            A = 4 + sum(
                coeff[j] * (-1) ** (s * j) * comb(p - 1, s * j) for j in range(k + 1)
            )
            a, unit = valuation(A, p)
            check(2 <= a <= 4, "order")
            # Independently form the truncated product in the digit congruence.
            m = p**3
            P = [1]
            for i in range(1, p):
                P.append(P[-1] * (1 - p * pow(i, -1, m)) % m)
            Z = sum(
                comb(2 * j, j) * pow(j * 4 ** (j - 1), -1, m) * P[s * j] * P[j - 1]
                for j in range(1, k + 1)
            )
            digit = (-8 * q - 4 * p * q * q + (1 + p * q) ** 2 * Z) % m
            check(A % p**4 == p * digit, "digit lift")
            inv = [0] + [
                pow(i if i % p else i // p, -1, mod) for i in range(1, p * s + 1)
            ]
            heights = []
            for h in range(1, a + 1):
                x = p**h - 1
                y = 1
                z = 4 - 2 * comb(x + s, s) + coeff[0]
                for j in range(1, p + 1):
                    for i in range(s * (j - 1) + 1, s * j + 1):
                        y = y * (1 + (p if i % p else 1) * x * inv[i]) % mod
                    z += coeff[j] * y
                check((z - A) % p ** (h + 1) == 0, "polynomial lift")
                heights.append(valuation(z % mod, p))
            exceptional.append([p, s, k, digit, a, unit, heights])
    check(old == 4135 and sum(r[0] <= 199 for r in exceptional) == 26, "original range")
    check(
        all(
            [z[0] for z in L]
            == (
                [3] * a
                if (p, s) == (7, 4)
                else [min(h + 1, a) for h in range(1, a + 1)]
            )
            for p, s, k, d, a, u, L in exceptional
        ),
        "heights",
    )
    return dict(
        pairs=count, primes=len(data), first_digits_and_steps=data, lifts=exceptional
    )


def determinant(matrix):
    a = [list(map(Q, row)) for row in matrix]
    sign = 1
    for i in range(len(a)):
        if not a[i][i]:
            k = next((k for k in range(i + 1, len(a)) if a[k][i]), None)
            if k is None:
                return 0
            a[i], a[k] = a[k], a[i]
            sign = -sign
        sign *= a[i][i]
        for k in range(i + 1, len(a)):
            c = a[k][i] / a[i][i]
            for j in range(i, len(a)):
                a[k][j] -= c * a[i][j]
    return sign


def thresholds():
    total = 0
    Hs = [Q(1, 4), Q(2, 3), Q(1), Q(5, 4), Q(7)]
    for D in range(3, 41):
        for k in range(1, D):
            for H in Hs:
                T = k + (D - k) * H
                s = max(T, T / H)
                m = sum(s * w == T for w in [1] * k + [H] * (D - k))
                check(
                    s * min(1, H) == T and m == (k if H > 1 else D - k if H < 1 else D),
                    "nullity",
                )
                if H != 1:
                    check(
                        3 * s * s
                        - 6 * s * (s + 2)
                        + Q(3 * m, m + 2) * (s + 2) * (s + 4)
                        == 6 * (s + 4) * (m - s) / (m + 2)
                        < 0,
                        "quartic mean",
                    )
                total += 1
    graph = []
    for n in range(3, 14):
        for kind, c, b in [
            ("ring", Q(1, n - 1), n - 1),
            ("star", Q(0), 1),
            ("complete", Q(n - 2, 2), 2 * n ** (n - 3)),
        ]:
            for e in [-1, 0, 1]:
                t = c + Q(e, 2**60)
                M = [[0] * (n - 1) for _ in range(n - 1)]
                for i, j in combinations(range(n), 2):
                    if kind == "ring" and j - i not in (1, n - 1):
                        continue
                    if kind == "star" and i != 0:
                        continue
                    w = -t if (i, j) == (0, 1) else 1
                    M[j - 1][j - 1] += w
                    if i:
                        M[i - 1][i - 1] += w
                        M[i - 1][j - 1] -= w
                        M[j - 1][i - 1] -= w
                check(determinant(M) == b * (c - t), "grounded")
                if e == 0:
                    check(determinant([r[1:] for r in M[1:]]) == b, "interior")
            graph.append([n, kind, c, b])
    return dict(dimensions=[3, 40], H=Hs, block_tests=total, networks=graph)


def main():
    payload = dict(
        Q1=polygons(),
        Q2=scalar(),
        Q3=path_proof(),
        Q4=dict(fourth=fourth(), finite=codes()),
        Q5=scan_primes(),
        Q6=thresholds(),
    )
    data = (json.dumps(payload, indent=2, default=str, allow_nan=False) + "\n").encode()
    dest = Path(__file__).with_name("CERT.json")
    check(dest.read_bytes() == data, "certificate mismatch")
    print("PASS", hashlib.sha256(data).hexdigest())


if __name__ == "__main__":
    main()
