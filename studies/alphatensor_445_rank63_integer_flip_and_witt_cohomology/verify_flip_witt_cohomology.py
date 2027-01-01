#!/usr/bin/env python3
"""Exact replay of matrix multiplication lifts, flip graphs and ternary covers."""

from collections import defaultdict, Counter
from itertools import (
    combinations,
    permutations,
    product,
    chain,
    combinations_with_replacement,
)
from functools import cache
from hashlib import sha256
import multiprocessing as mp
import argparse
import json
from pathlib import Path
from math import prod


class Rejected(Exception):
    """An exact check failed."""


def need(ok, why="failed check"):
    if not ok:
        raise Rejected(why)


def reject_noninteger(token):
    raise Rejected("noninteger JSON token")


def load_certificates(path):
    cert = json.loads(path.read_text(encoding="utf-8"), parse_float=reject_noninteger,
                      parse_constant=reject_noninteger)
    need(type(cert["schema_version"]) is int and cert["schema_version"] == 1,
         "certificate version")
    global DATA, DET, LIFTS, INTEGER_445
    DATA = cert["binary_schemes"]
    DET = cert["dual_supports"]
    LIFTS = cert["orbit_lifts_445"]
    INTEGER_445 = cert["integer_445"]


def xor(L):
    z = 0
    for t in L:
        z ^= t
    return z


def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b


def red(x, B):
    while x:
        a = B.get(x.bit_length())
        if not a:
            break
        x ^= a
    return x


def add(B, x):
    x = red(x, B)
    if x:
        B[x.bit_length()] = x
    return x


def basis(V):
    B = {}
    for x in V:
        add(B, x)
    return B


def col(d, t):
    u, v, w = t
    y = sum(w << (j * d[2]) for j in bits(v))
    return sum(y << (i * d[1] * d[2]) for i in bits(u))


def cols(d, t, mode=None):
    u, v, w = t
    if mode in (0, None):
        y = sum(w << (j * d[2]) for j in bits(v))
        for i in range(d[0]):
            yield y << (i * d[1] * d[2])
    if mode in (1, None):
        y = sum(w << (i * d[1] * d[2]) for i in bits(u))
        for j in range(d[1]):
            yield y << (j * d[2])
    if mode in (2, None):
        y = col(d, (u, v, 1))
        for j in range(d[2]):
            yield y << j


def tangent(d, S):
    return basis(x for t in S for x in cols(d, t))


def planes2(d, T):
    a = b = 0
    for t in T:
        x = col(d, t)
        b ^= a & x
        a ^= x
    return a, b


def det(B, c):
    r = red(c, B)
    if not r:
        return 0
    u = 1 << (r.bit_length() - 1)
    for j, x in sorted(B.items()):
        if (x & u).bit_count() % 2:
            u |= 1 << (j - 1)
    need(
        (u & c).bit_count() % 2
        and all((u & x).bit_count() % 2 == 0 for x in B.values())
    )
    return u


def change(s, j, z):
    return s[:j] + (z,) + s[j + 1 :]


def flip(i, s, t):
    j, k = (i + 1) % 3, (i + 2) % 3
    return change(s, j, s[j] ^ t[j]), change(t, k, s[k] ^ t[k])


def moves(S):
    for i in range(3):
        groups = defaultdict(list)
        for t in S:
            groups[t[i]].append(t)
        for g in groups.values():
            for s, t in permutations(g, 2):
                a, b = flip(i, s, t)
                if all(a) and all(b):
                    yield i, s, t, a, b


def law(d, i, s, t):
    j, k = (i + 1) % 3, (i + 2) % 3
    need(s[i] == t[i])
    a, b = flip(i, s, t)
    h = change(s, j, t[j])
    # Exact signed equality checked by integer multiplicities in the small tests.
    return (
        col(d, h)
        ^ col(d, change(s, j, s[j] & t[j]))
        ^ col(d, change(t, k, s[k] & t[k]))
    )


def small():
    d = 2, 2, 3
    cases = Counter()
    for u, v, w, x, y in product(
        range(1, 4), range(1, 4), range(1, 8), range(1, 4), range(1, 8)
    ):
        s, t = (u, v, w), (u, x, y)
        a, b = flip(0, s, t)
        h = (u, x, w)
        ll = [a, b, (u, v & x, w), (u, v & x, w), (u, x, w & y), (u, x, w & y)]
        rr = [s, t, h, h]
        need(
            Counter(j for z in ll for j in bits(col(d, z)))
            == Counter(j for z in rr for j in bits(col(d, z)))
        )
        need(planes2(d, [s, t])[1] ^ planes2(d, [a, b])[1] == law(d, 0, s, t))
        if not all(a + b):
            continue
        U, V = tangent(d, [s, t]), tangent(d, [a, b])
        for B, pair, other in [(U, (a, b), V), (V, (s, t), U)]:
            need(not red(law(d, 0, s, t), B))
            Q = B.copy()
            for z in cols(d, h, 0):
                add(Q, z)
            need(all(not red(z, Q) for z in other.values()))
        r = bool(red(planes2(d, [s, t])[1], U))
        need(r == bool(red(planes2(d, [a, b])[1], V)))
        cases[r] += 1
    s, t, g = (3, 3, 1), (3, 1, 3), (1, 3, 5)
    a, b = flip(0, s, t)
    for S in [[s, t, g], [a, b, g]]:
        m, c = planes2(d, S)
        B = tangent(d, S)
        D = det(B, c)
        print("bit target", S, m, c, len(B), D)
        need((m, c, len(B), D) ==
             ((679, 73, 11, 4095) if s in S else (679, 8, 12, 0)), "three-term switch")
    # A canonical pair can also stay obstructed.
    d = 1, 3, 3
    for S in [[(1, 3, 3), (1, 5, 5)], flip(0, (1, 3, 3), (1, 5, 5))]:
        need(red(planes2(d, S)[1], tangent(d, S)))
    # Arbitrary target E111+E122+2*(E211+E221) (indices one-based).
    d = 2, 2, 2
    s, t = (1, 1, 1), (1, 2, 2)
    target_entries = Counter(q for term in (s, t) for q in bits(col(d, term)))
    for q in bits(col(d, (2, 3, 1))):
        target_entries[q] += 2
    old, new = [(s, t), flip(0, s, t)]
    carries = []
    for pair in (old, new):
        entries = Counter(q for term in pair for q in bits(col(d, term)))
        delta = [entries[q] - target_entries[q] for q in range(prod(d))]
        need(all(x % 2 == 0 for x in delta), "two-term target parity")
        carries.append(sum((x // 2 % 2) << q for q, x in enumerate(delta)))
    before, after = carries
    need(red(before, tangent(d, old)) and not red(after, tangent(d, new)),
         "two-term target carry membership")
    need(before ^ after == law(d, 0, s, t), "two-term carry increment")
    need(cases == {False: 756}, "ordered two-term census")
    print("ordered nondegenerate pairs", sorted(cases.items()))


def target(tag):
    m, n, k = map(int, tag)
    d = m * n, n * k, k * m
    return d, sum(
        1 << (((i * n + j) * d[1] + j * k + h) * d[2] + h * m + i)
        for i, j, h in product(range(m), range(n), range(k))
    )


def integer(d, M, W):
    a, b, c = d
    E = [0] * (a * b * c)
    for t in W:
        need(tuple(map(len, t)) == d and all(type(x) is int for g in t for x in g),
             "integer factor shape and types")
        for (i, x), (j, y), (k, z) in product(
            *[[(h, x) for h, x in enumerate(g) if x] for g in t]
        ):
            E[(i * b + j) * c + k] += x * y * z
    for j in bits(M):
        E[j] -= 1
    need(all(x % 4 == 0 for x in E), "integer identity modulo 4")
    need(all(x % 8 == 0 for x in E), "integer identity modulo 8")
    need(all(x % 16 == 0 for x in E), "integer identity modulo 16")
    need(all(x == 0 for x in E), "integer tensor identity")


def parity(W):
    return tuple(
        tuple(sum((a % 2) << j for j, a in enumerate(g)) for g in t) for t in W
    )


def signed(d, M, T, C):
    V = [x for t in T for x in cols(d, t)]
    B = {}
    mask = [(v >> j) & 1 for t in T for i, v in enumerate(t) for j in range(d[i])]
    for i, (x, b) in enumerate(zip(V, mask)):
        if not b:
            continue
        y = 1 << i
        while x:
            j = x.bit_length()
            if j not in B:
                B[j] = x, y
                break
            a, z = B[j]
            x ^= a
            y ^= z
    y = 0
    while C:
        a, z = B[C.bit_length()]
        C ^= a
        y ^= z
    it = iter([b - 2 * (y >> i & 1) for i, b in enumerate(mask)])
    integer(d, M, [[[next(it) for _ in range(n)] for n in d] for t in T])


def audit(tag, T):
    d, M = target(tag)
    need(all(len(t) == 3 and all(type(x) is int and 0 < x < (1 << n)
                                for n, x in zip(d, t)) for t in T), "binary factor masks")
    m, C = planes2(d, T)
    need(m == M)
    if tag not in DET:
        signed(d, M, T, C)
        return
    need(not list(reductions(T)))
    B = tangent(d, T)
    support = DET[tag]
    need(all(type(i) is int and 0 <= i < prod(d) for i in support)
         and sorted(set(support)) == support, "dual support")
    D = sum(1 << i for i in support)
    need((D & C).bit_count() % 2, "dual carry pairing")
    rows = {i: 0 for i in bits(D)}
    for j, z in enumerate(x for t in T for x in cols(d, t)):
        need((z & D).bit_count() % 2 == 0, "dual tangent pairing")
        for i in bits(z & D):
            rows[i] |= 1 << j
    need(len(basis(rows.values())) == D.bit_count() - 1, "dual inclusion minimality")
    ranks = []
    for k, n in enumerate(d):
        X = [0] * n
        for i in bits(D):
            q, r = divmod(i, d[2])
            p, q = divmod(q, d[1])
            X[(p, q, r)[k]] |= 1 << ((q * d[2] + r, p * d[2] + r, p * d[1] + q)[k])
        ranks.append(len(basis(X)))
    print(tag, len(T), C.bit_count(), len(B), "circuit", D.bit_count(), ranks)
    expected = {
        "444": (47, 396, 2117, 148, [13, 14, 13]),
        "445": (63, 477, 3269, 181, [16, 18, 17]),
        "555": (96, 980, 6836, 235, [23, 21, 21]),
    }
    need((len(T), C.bit_count(), len(B), D.bit_count(), ranks) == expected[tag],
         "dual certificate counts")
    return d, M, C, B


def kmplus(s, t, i, j):
    k = 3 - i - j
    a, b, c = list(s), list(t), list(s)
    a[j] ^= t[j]
    b[i] ^= s[i]
    c[j] = t[j]
    c[k] ^= t[k]
    return tuple(a), tuple(b), tuple(c)


def plusses(T):
    for s, t in combinations(T, 2):
        if all(a != b for a, b in zip(s, t)):
            for i, j in permutations(range(3), 2):
                yield s, t, kmplus(s, t, i, j)


def reduce2(a, b):
    return tuple(x if x == y else x ^ y for x, y in zip(a, b))


def reductions(S):
    for i in range(3):
        g = {}
        for s in S:
            key = s[:i] + s[i + 1 :]
            for prev in g.get(key, ()):
                yield prev, s, reduce2(prev, s)
            g.setdefault(key, []).append(s)


def radius(tag, T, d, M, C, B):
    # Nonmembership after a linear projection proves nonmembership.
    A = []
    for i in range(prod(d)):
        if i + 1 in B:
            A.append(xor(A[h] for h in bits(B[i + 1] ^ (1 << i))))
        else:
            A.append(int.from_bytes(sha256(str(i).encode()).digest()[:16], "little"))

    def project(x):
        return xor(A[j] for j in bits(x))

    need(all(project(x) == 0 for x in B.values()))
    rhs = project(C)

    @cache
    def block(i, u):
        return list(basis(project(z) for z in cols(d, u, i)).values())

    # Sparse signed difference from seed, one serial number per distinct term.
    idx = {t: i for i, t in enumerate(T)}

    def number(t):
        return idx.setdefault(t, len(idx))

    def update(key, s, t, a, b):
        w = set(key)
        w.symmetric_difference_update((number(s), number(t), number(a), number(b)))
        return tuple(sorted(w))

    seen = {()}
    L = [(frozenset(T), (), ())]
    counts = []
    tests = 0
    hits = []
    Joint = B.copy()
    supports = set()
    expected_shells = {
        "445": [58, 1686, 32546, 466498],
        "555": [66, 2184, 48333, 804821],
    }[tag]

    @cache
    def ruled(i, u):
        Q = Joint.copy()
        for z in cols(d, u, i):
            add(Q, z)
        return bool(red(C, Q))

    for j in range(4):
        nextL = []
        for S, key, path in L:
            R = None
            for i, s, t, a, b in moves(sorted(S)):
                need(a not in S and b not in S and a != b)
                k = update(key, s, t, a, b)
                if k in seen:
                    continue
                seen.add(k)
                u = change(change(s, (i + 1) % 3, t[(i + 1) % 3]), i, 1)
                supports.add((i, u))
                if tag == "555":
                    if j < 3:
                        nextL.append((S - {s, t} | {a, b}, k, path + ((i, u),)))
                        continue
                    if ruled(i, u):
                        continue
                if R is None:
                    R = basis(z for h in path for z in block(*h))
                Q = R.copy()
                for x in block(i, u):
                    add(Q, x)
                if not red(rhs, Q):
                    U = S - {s, t} | {a, b}
                    if not red(planes2(d, U)[1], tangent(d, sorted(U))):
                        hits.append((j + 1, sorted(U)))
                    tests += 1
                if j < 3:
                    nextL.append((S - {s, t} | {a, b}, k, path + ((i, u),)))
        L = nextL
        counts.append(len(seen) - sum(counts) - 1)
        need(counts[-1] == expected_shells[j], "ordinary flip shell size")
        if tag == "555":
            for i, u in sorted(supports):
                for x in cols(d, u, i):
                    add(Joint, x)
            supports.clear()
            need(bool(red(C, Joint)) == (j < 3))
            joint_stats = len(Joint), det(Joint, C).bit_count()
            need(joint_stats == ((8305, 630), (9411, 1289), (10738, 2315), (11655, 0))[j],
                 "555 joint dimension and dual weight")
            print(tag, "joint through", j + 1, *joint_stats)
        print(tag, "shells", counts, "fallback", tests, "hits", len(hits), flush=True)
    need(hits == ([(4, sorted(parity(LIFTS[0])))] if tag == "445" else []))
    need(tests == int(tag == "445"), "full endpoint fallback count")


def orbit(S, i):
    L = [frozenset(S)]
    paths = {L[0]: []}
    for U in L:
        for k, s, t, a, b in moves(sorted(U)):
            if k == i:
                V = U - {s, t} | {a, b}
                need(len(V) == len(S), "shared-factor orbit preserves length")
                if V not in paths:
                    paths[V] = paths[U] + [(i, s, t)]
                    L.append(V)
    need(len(L) == {2: 3, 3: 28, 4: 840}[len(S)])
    return L, paths


def explicit445():
    tag = "445"
    d, M = target(tag)
    X = INTEGER_445
    need(X["shape"] == [4, 4, 5] and
         X["order"] == ["A[i,j] i*4+j", "B[j,h] j*5+h", "C[i,h] h*4+i"],
         "445 output convention")
    steps = X["flip_pairs_mode_2_zero_based"]
    need(steps == [[57, 52], [59, 57], [59, 58], [60, 56]], "445 path positions")
    S = list(map(tuple, DATA[tag]))
    W = X["terms"]
    need(len(W) == 63 and all(any(g) for t in W for g in t), "445 explicit length")
    for s, t in steps:
        need(S[s][2] == S[t][2], "445 shared third factor")
        S[s], S[t] = flip(2, S[s], S[t])
    need(parity(W) == tuple(S), "445 path endpoint parity")
    integer(d, M, W)
    coeffs = Counter(x for t in W for g in t for x in g)
    need(coeffs == {0: 2927, 1: 347, -1: 199, 2: 21, -2: 34},
         "445 explicit coefficient census")


def gl445(T, d, M, C):
    groups = [[52, 57, 58, 59], [44, 49, 56, 60], [16, 17, 24], [29, 35, 41]]
    G = [[T[i] for i in g] for g in groups]
    fixed = [t for t in T if all(t not in g for g in G)]
    need(sum(len(g) * (len(g) - 1) for g in G) == sum(i == 2 for i, *_ in moves(T)))
    O, P = zip(*(orbit(S, 2) for S in G))
    need(prod(map(len, O)) == 553190400, "445 product size")
    B = {}
    for t in T:
        for i in range(3):
            if i != 2 or t in fixed:
                for x in cols(d, t, i):
                    add(B, x)
    good = []
    for j, L in enumerate(O):
        Q = B.copy()
        for k, g in enumerate(G):
            if j != k:
                for t in g:
                    for x in cols(d, t, 2):
                        add(Q, x)
                for i, s, t, a, b in moves(g):
                    for x in cols(d, a, 2):
                        add(Q, x)
        h = []
        for U in L:
            R = Q.copy()
            for t in U:
                for x in cols(d, t, 2):
                    add(R, x)
            if not red(C, R):
                h.append(U)
        good.append(h)
    need(list(map(len, good)) == [3, 9, 28, 1])
    need(prod(map(len, good)) == 756, "445 relaxed product size")
    ans = []
    ranks = Counter()
    lens = Counter()
    for H in product(*good):
        R = B.copy()
        for U in H:
            for t in U:
                for x in cols(d, t, 2):
                    add(R, x)
        if not red(C, R):
            path = sum([P[h][U] for h, U in enumerate(H)], [])
            R0 = fixed + sorted(set().union(*H))
            ans.append((len(path), len(ans), path, R0))
            ranks[len(R)] += 1
            lens[len(path)] += 1
    need(len(ans) == len(LIFTS) == 127)
    costs = Counter()
    for length, j, path, R0 in ans:
        W = LIFTS[j]
        need(parity(W) == tuple(R0))
        integer(d, M, W)
        z = list(chain.from_iterable(chain.from_iterable(W)))
        need(max(map(abs, z)) == 2)
        costs[sum(abs(x) == 2 for x in z)] += 1
    need(list(map(lens.get, range(4, 10))) == [1, 6, 16, 38, 57, 9] and sum(lens.values()) == 127,
         "445 hit distance histogram")
    need([ranks[r] for r in range(3261, 3277)] ==
         [3, 0, 1, 3, 5, 9, 6, 6, 13, 27, 16, 11, 16, 5, 3, 3] and sum(ranks.values()) == 127,
         "445 hit rank histogram")
    need((min(costs), max(costs)) == (18, 55), "445 coefficient bound census")
    print(
        "445 product",
        prod(map(len, O)),
        "hits",
        len(ans),
        "lengths",
        sorted(lens.items()),
        "ranks",
        sorted(ranks.items()),
        "twos",
        min(costs),
        max(costs),
    )
    length, j, path, R0 = min(ans)
    S = list(T)
    log = []
    for i, s, t in path:
        m, c = planes2(d, S)
        need(m == M)
        R = tangent(d, S)
        log.append((S.index(s), S.index(t), len(R), bool(red(c, R))))
        S[S.index(s)], S[S.index(t)] = flip(i, s, t)
    need(sorted(S) == sorted(R0))
    final_rank = len(tangent(d, S))
    need([r for _, _, r, _ in log] + [final_rank] == [3269, 3270, 3270, 3266, 3263],
         "445 shortest path ranks")
    print("445 shortest in product", j, log, final_rank)
    need(all(z[-1] for z in log))
    need(j == 0 and length == 4)
    W = LIFTS[j]
    u = list(parity(W))
    ordered = [W[u.index(x)] for x in S]
    need(parity(ordered) == tuple(S))
    X = {
        "shape": [4, 4, 5],
        "order": ["A[i,j] i*4+j", "B[j,h] j*5+h", "C[i,h] h*4+i"],
        "flip_pairs_mode_2_zero_based": [[a, b] for a, b, *_ in log],
        "terms": ordered,
    }
    need(X == INTEGER_445, "445 explicit lift matches orbit witness")
    print("445 explicit lift checked in seed order")
    return j


def direct(T, d, M, C, B, tag):
    H = Counter()
    Q = B.copy()
    # Omit the two blocks replaced by a flip. Reuse all other mode blocks.
    V = {(i, t): tuple(cols(d, t, i)) for t in T for i in range(3)}
    obs = {}
    for i, s, t, a, b in moves(T):
        if (i, t, s) in obs:
            R = obs[i, t, s].copy()
        else:
            R = basis(x for k, u in V if k != i or u not in (s, t) for x in V[k, u])
            obs[i, s, t] = R.copy()
        for u in (a, b):
            for x in cols(d, u, i):
                add(R, x)
                add(Q, x)
        m, c = planes2(d, [u for u in T if u not in (s, t)] + [a, b])
        need(m == M and (C ^ c) == law(d, i, s, t) and red(c, R))
        H[i, len(R)] += 1
    print(
        tag,
        "neighbors",
        sum(H.values()),
        sorted(H.items()),
        "joint",
        len(Q),
        det(Q, C).bit_count(),
    )
    mode_counts = tuple(sum(n for (mode, _), n in H.items() if mode == i) for i in range(3))
    expected = {
        "444": ((0, 0, 0), 2117, 255),
        "445": ((18, 4, 36), 4089, 0),
        "555": ((10, 44, 12), 8305, 630),
    }
    need((mode_counts, len(Q), det(Q, C).bit_count()) == expected[tag], "direct neighborhood")
    if tag == "555":
        need(red(C, Q))
        used = set()
        sizes = []
        all_terms = set()
        for i in [1, 2, 0]:
            for x in sorted(set(t[i] for t in T)):
                g = [t for t in T if t[i] == x and t not in used]
                if len(g) > 1:
                    L, _ = orbit(g, i)
                    terms = set().union(*L)
                    need(not (all_terms & terms))
                    all_terms.update(terms)
                    for u in terms:
                        need(all(not red(z, Q) for z in cols(d, u, i)))
                    sizes.append(len(L))
                    used.update(g)
        need(not (all_terms & (set(T) - used)))
        need(Counter(sizes) == {3: 17, 28: 1, 840: 1} and prod(sizes) == 3037376633760,
             "555 disjoint orbit census")
        print("555 disjoint", sorted(Counter(sizes).items()), prod(sizes))
    if tag == "445":
        need(not red(C, Q))


def walk555(T, d, M, C, B):
    S = set(T)
    seen = {frozenset(S)}
    ranks = [len(B)]
    state = 121

    def choose(n):
        nonlocal state
        state = (state * 1664525 + 1013904223) & 4294967295
        return state % n

    # Score candidates exactly for the initial steps.
    for _ in range(16):
        pool = list(moves(sorted(S)))
        choices = []
        while len(choices) < 4:
            i, s, t, a, b = pool.pop(choose(len(pool)))
            U = frozenset(S - {s, t} | {a, b})
            if U in seen:
                continue
            R = tangent(d, sorted(U))
            m, c = planes2(d, U)
            need(m == M and red(c, R))
            choices.append((len(R), U))
        r, S = max(choices, key=lambda z: z[0])
        ranks.append(r)
        seen.add(S)
    print("555 greedy", ranks)

    # A common dual test for each segment, split if necessary.
    def test(S, L):
        if len(L) > 512:
            out = []
            for j in range(0, len(L), 512):
                segment = L[j : j + 512]
                out.extend(test(S, segment))
                for i, s, t, a, b in segment:
                    S = S - {s, t} | {a, b}
            return out
        R = tangent(d, sorted(S))
        m, c = planes2(d, S)
        need(m == M)
        for i, s, t, a, b in L:
            for x in cols(d, a, i):
                add(R, x)
        if red(c, R):
            return [(len(L), len(R))]
        need(len(L) > 1)
        p = len(L) // 2
        U = S
        for i, s, t, a, b in L[:p]:
            U = U - {s, t} | {a, b}
        return test(S, L[:p]) + test(U, L[p:])

    prev = S
    L = []
    for _ in range(8192):
        pool = list(moves(sorted(S)))
        i, s, t, a, b = z = pool[choose(len(pool))]
        S = S - {s, t} | {a, b}
        need(len(S) == len(T))
        L.append(z)
        seen.add(S)
    spans = test(prev, L)
    need(ranks[-1] == 6853 and len(seen) == 8127 and
         len(spans) == 16 and all(length == 512 for length, _ in spans) and
         (spans[0][1], spans[-1][1]) == (9611, 9621), "555 walk census")
    print("555 walk", len(seen), spans)


def full(d, t, i):
    for j in range(d[i - 1]):
        yield from cols(d, change(t, i - 1 if i else 2, 1 << j), (i + 1) % 3)


def protected(d, t, B, C):
    Q = B.copy()
    for i in range(3):
        for x in full(d, t, i):
            add(Q, x)
    need(red(C, Q))
    return Q


def cube(T, d, M, C, B):
    base = frozenset(T)
    need(len(T) == 47 and all(len(set(g)) == len(T) for g in zip(*T)), "444 distinct leg factors")
    for t in T:
        protected(d, t, B, C)
    start = [base - {s, t} | set(q) for s, t, q in plusses(T)]
    need(len(set(start)) == len(start) == 6486)
    need(all(len(S) == 48 for S in start), "444 plus length")
    need(not any(next(reductions(S), None) for S in start))
    seen = set()
    boundary = set()
    hist = Counter()
    certs = 0
    inc = 0
    back = 0

    def certify(L):
        Q = B.copy()
        for i in range(3):
            H = {}
            for a in chain(T, sorted(set().union(*L) - base)):
                if add(H, col(d, change(a, i, 1))) and a not in base:
                    for x in cols(d, a, i):
                        add(Q, x)
        if red(C, Q):
            D = det(Q, C)
            for S in L:
                m, c = planes2(d, S)
                need(m == M and (c & D).bit_count() % 2)
            return 1
        h = len(L) // 2
        need(h)
        return certify(L[:h]) + certify(L[h:])

    for V in start:
        if V in seen:
            continue
        L = [V]
        seen.add(V)
        n = 0
        r = 0
        for S in L:
            for i, a, b, c, e in moves(sorted(S)):
                n += 1
                U = S - {a, b} | {c, e}
                need(len(U) == 48)
                if U in seen:
                    continue
                Z = list(reductions(U))
                if Z:
                    need(len(Z) == 1)
                    x, y, z = Z[0]
                    need(U - {x, y} | {z} == base)
                    r += 1
                    boundary.add(U)
                else:
                    seen.add(U)
                    L.append(U)
        hist[len(L), n, r] += 1
        certs += certify(L)
        inc += n
        back += r
    need(hist == {(6, 24, 12): 946, (42, 216, 36): 13, (270, 1626, 84): 6,
                  (312, 2004, 84): 3, (1317, 10200, 132): 3}, "444 components")
    need((len(seen), inc, back, len(boundary), certs) == (12729, 71880, 12972, 6321, 976),
         "444 irreducible census")
    need(seen.issuperset(start), "444 pluses included in the irreducible census")
    splits = len(T) * 3 * ((1 << 15) - 1)
    need((splits, len(seen) + splits) == (4620147, 4632876), "444 total length-48 census")
    print(
        "444 plus",
        len(start),
        "core",
        len(seen),
        sorted(hist.items()),
        "degrees",
        inc,
        "exit",
        back,
        "boundary",
        len(boundary),
        "splits",
        splits,
        "certificates",
        certs,
    )


def anchor_job(item):
    s, L = item
    d, C, B, cross = anchor_info
    bad = defaultdict(set)

    def certify(Q, L, s):
        R = Q.copy()
        for i, t in L:
            for x in cols(d, t, i):
                add(R, x)
        if red(C, R):
            return
        if len(L) == 1:
            bad[s].add(L[0])
            return
        h = len(L) // 2
        certify(Q, L[:h], s)
        certify(Q, L[h:], s)

    Q = protected(d, s, B, C)
    certify(Q, sorted(cross), s)
    certify(Q, sorted(L - cross), s)
    return s, bad[s]


def changed(J, s, t, q):
    for a in q:
        for i in range(3):
            for b in J[i, a[i]]:
                if b != s and b != t:
                    yield i, a, b
                    yield i, b, a
    for a, b in permutations(q, 2):
        for i in range(3):
            if a[i] == b[i]:
                yield i, a, b


def keys(a):
    x, y, z = a
    return ((0, y, z), (1, x, z), (2, x, y))


def pf(tag, T, d, M, C, B):
    # Record cross blocks enough for all PF incidences. Test batches per anchor.
    base = frozenset(T)
    J = defaultdict(list)
    for u in T:
        for i in range(3):
            J[i, u[i]].append(u)
    H = list(moves(T))
    extra = defaultdict(set)
    bad = defaultdict(set)
    # Dictionary of seed pairs sharing two legs with a proposed term.
    K = {k for u in T for k in keys(u)}
    out = set()
    Pcount = PFcount = PRed = dead = paths = 0
    Pset = set()
    # On a disjoint flip only the two new products can introduce new reductions.
    edit = [(a, b, c, e, keys(c) + keys(e)) for i, a, b, c, e in H]
    for a, b, c, e, ks in edit:
        need(not list(reductions(base - {a, b} | {c, e})))

    def count_reduces(P, a, b, c, e):
        nonlocal paths
        U = P - {a, b} | {c, e}
        need(len(U) == len(P))
        for x, y, z in reductions(U):
            need(x != y)
            paths += 1
            out.add(U - {x, y} | {z})

    def block(i, a, b, s=None, t=None):
        u = change(a, (i + 1) % 3, b[(i + 1) % 3])
        u = change(u, i, 1)
        if s is not None:
            u = tuple(
                x if j == i or x != s[j] ^ t[j] else t[j] for j, x in enumerate(u)
            )
            if any(u[j] == s[j] for j in range(3) if j != i):
                return None
        if (i, *u[:i], *u[i + 1 :]) in K:
            return None
        return (i, u)

    cross = set(block(i, a, b) for i, a, b, c, e in H) - {None}

    def necessary(s, t, q):
        for i, a, b in changed(J, s, t, q):
            c, e = flip(i, a, b)
            if all(c + e):
                z = block(i, a, b, s, t)
                if z:
                    yield z, block(i, a, b)

    for s, t, q in plusses(T):
        P = base - {s, t} | set(q)
        need(len(P) == len(T) + 1)
        Pset.add(P)
        Pcount += 1
        isred = bool(next(reductions(P), None))
        PRed += isred
        keysQ = {k for u in q for k in keys(u)}
        for a, b, c, e, ks in edit:
            if a == s or a == t or b == s or b == t:
                continue
            PFcount += 1
            if isred or not keysQ.isdisjoint(ks):
                count_reduces(P, a, b, c, e)
        for i, a, b in changed(J, s, t, q):
            c, e = flip(i, a, b)
            if not all(c + e):
                dead += 1
                continue
            PFcount += 1
            z = block(i, a, b, s, t)
            if z:
                extra[s].add(z)
            count_reduces(P, a, b, c, e)
    need(Pcount == len(Pset))
    del Pset
    global anchor_info
    anchor_info = d, C, B, cross
    with mp.get_context("fork").Pool(6) as pool:
        bad = {
            s: Z
            for s, Z in pool.imap(anchor_job, [(s, extra[s]) for s in T], chunksize=1)
            if Z
        }
    del anchor_info
    # A failed relaxation is retried without the full slices.
    retries = 0
    for s, t, q in plusses(T):
        if s not in bad:
            continue
        L = (bad[s] & cross) | {
            raw for z, raw in necessary(s, t, q) if z in bad[s] and raw
        }
        if not L:
            continue
        Q = B.copy()
        for a in q:
            for x in cols(d, a):
                add(Q, x)
        for i, a in L:
            R = Q.copy()
            for x in cols(d, a, i):
                add(R, x)
            need(red(C, R))
            retries += 1
    stats = Pcount, PRed, PFcount, dead, paths, len(out), retries
    need(stats == {
        "445": (11544, 78, 718812, 312, 28040, 3748, 292),
        "555": (27162, 84, 1907160, 336, 60320, 4629, 0),
    }[tag], "plus, flip and reduction census")
    print(tag, "P distinct, reducible, PF, zero-producing, PFR, endpoints, retries", *stats)


# Binary cancellations from zero restrictions of the 444 tensor.
def lines():
    D = set()
    for x, y in combinations(range(1, 16), 2):
        h = tuple(sorted((x, y, x ^ y)))
        if h not in D:
            D.add(h)
            yield (
                h[:2],
                tuple(
                    z
                    for z in range(1, 16)
                    if all((z & t).bit_count() % 2 == 0 for t in h)
                )[:2],
            )


def projects():
    T = tuple(map(tuple, DATA["444"]))
    for i in range(3):
        for a, b in lines():
            f = lambda x: sum(
                ((x & (t << (4 * j))).bit_count() % 2) << (2 * j + k)
                for k, t in enumerate(a)
                for j in range(4)
            )
            g = lambda y: sum(
                ((y & (sum(1 << (j + 4 * r) for r in bits(t)))).bit_count() % 2)
                << (4 * k + j)
                for k, t in enumerate(b)
                for j in range(4)
            )
            S = [(f(t[i]), g(t[(i + 1) % 3]), t[(i + 2) % 3]) for t in T]
            yield [t for t in S if all(t)]


def proj2():
    for S in projects():
        for m in [5, 6]:
            for start in range(8):
                for j in range(8):
                    A = [
                        (x, y, z)
                        for x, y, z in S
                        if x & (((1 << m) - 1) << start | ((1 << m) - 1) >> (8 - start))
                        and y & (((1 << m) - 1) << j | ((1 << m) - 1) >> (8 - j))
                    ]
                    if len(A) < 16:
                        continue
                    for k in range(16):
                        n = 5 + (k % 2)
                        U = tuple(
                            (
                                ((x | x << 8) >> start) & ((1 << m) - 1),
                                ((y | y << 8) >> j) & ((1 << m) - 1),
                                ((z | z << 16) >> k) & ((1 << n) - 1),
                            )
                            for x, y, z in A
                            if (z | z << 16) >> k & ((1 << n) - 1)
                        )
                        if 16 <= len(U) <= 27 and tuple(
                            len(basis(z)) for z in zip(*U)
                        ) == (m, m, n):
                            yield U, (m, m, n)


def upper():
    D = Counter()
    for S, d in proj2():
        D[d] += 1
        m, c = planes2(d, S)
        need(not m and not red(c, tangent(d, S)))
    print("zero restrictions", sorted(D.items()))
    need(D == {(5, 5, 5): 13420, (5, 5, 6): 14079,
               (6, 6, 5): 11906, (6, 6, 6): 11082}, "binary contraction census")


def endpoints():
    # Explicit diagonal cancellations for the two primes.
    S = []
    D = 0
    for x in range(1, 8):
        I = [j for j in range(7) if not (x & (j + 1)).bit_count() % 2]
        m = sum(1 << j for j in I)
        S.append((x, m, m))
        S.extend((x, 1 << j, m ^ (1 << j)) for j in I)
    d = 3, 7, 7
    for j in range(7):
        D |= col(d, (j + 1, 1 << j, 1 << j))
    M, C = planes2(d, S)
    need(not M and len(S) == 28 and (C & D).bit_count() % 2)
    need(all(not (x & D).bit_count() % 2 for t in S for x in cols(d, t)))
    switched = Counter()
    for mode, s, t, a, b in moves(S):
        U = [x for x in S if x not in (s, t)] + [a, b]
        need(planes2(d, U)[0] == 0, "binary cancellation flip target")
        switched[mode, len(tangent(d, U))] += 1
    need(switched == {(0, 147): 84, (1, 147): 42}, "binary cancellation flip census")
    labels = [(1, b, -i) for b in [0, -1] for i in range(3)] + [(0, 1, 0), (0, 1, -1)]
    X = []
    for i in range(3):
        X.extend(
            [
                ((i, 0, 1), {i: 1, 3 + i: -1, 6: -1}),
                ((i, 1, 1), {i: -1, 3 + (i - 1) % 3: 1, 7: 1}),
            ]
        )
    X.extend([((0, 1, 0), {0: 1, 1: 1, 2: 1}), ((1, 1, 0), {3: -1, 4: -1, 5: -1})])
    L = []
    for x, a in X:
        L.append(
            (
                x,
                tuple(int(j in a) for j in range(8)),
                tuple(a.get(j, 0) for j in range(8)),
            )
        )
        for i in a:
            L.append(
                (x, unit3(8)[i], tuple(-a.get(j, 0) if i != j else 0 for j in range(8)))
            )
    need(len(L) == 32)
    total = 0
    for i, j, k in product(range(3), range(8), range(8)):
        s = sum(x[i] * y[j] * z[k] for x, y, z in L)
        need(s % 3 == 0)
        if j == k:
            total += s // 3 * labels[j][i]

    def value(x, y, z):
        return sum(
            a * b * sum(t * w for t, w in zip(x, l)) for a, b, l in zip(y, z, labels)
        )

    need(
        total % 3 == 2
        and all(
            value(*change(t, i, e)) % 3 == 0
            for t in L
            for i in range(3)
            for e in unit3(len(t[i]))
        )
    )
    print("endpoints", len(S), (C & D).bit_count() % 2, len(L), total % 3)


def indices(v):
    for i, x in enumerate(v.to_bytes((v.bit_length() + 7) // 8, "little")):
        if x:
            for j in bits(x):
                yield i * 8 + j


def times(v, c):
    return tuple(a * c % 3 for a in v)


def normal(v):
    return times(v, next((a for a in v if a), 1))


def plus(v, w, c=1):
    return tuple((a + c * b) % 3 for a, b in zip(v, w))


@cache
def unit3(n):
    return tuple(tuple(int(j == i) for j in range(n)) for i in range(n))


@cache
def points3(n):
    return tuple(
        sorted(
            (v for v in product(range(3), repeat=n) if any(v) and normal(v) == v),
            key=lambda v: v[::-1],
        )
    )


def left3(n, r):
    pts = points3(n)
    ids = {v: i for i, v in enumerate(pts)}
    U = unit3(n)
    ui = tuple(ids[u] for u in U)
    group = []
    for i in range(n):
        j = (i + 1) % n
        group.append(
            tuple(ids[normal(v[:i] + (2 * v[i] % 3,) + v[i + 1 :])] for v in pts)
        )
        group.append(
            tuple(
                ids[
                    normal(
                        tuple(
                            v[j] if a == i else v[i] if a == j else v[a]
                            for a in range(n)
                        )
                    )
                ]
                for v in pts
            )
        )
    exch = defaultdict(list)
    for x, v in enumerate(pts):
        for i, c in enumerate(v):
            if c and v not in U:
                # put v into position i and express the old unit and others in that basis
                w = plus(U[i], v, -1)
                g = tuple(ids[normal(plus(y, w, c * y[i]))] for y in pts)
                need(g[x] == ui[i] and len(set(g)) == len(pts), "exchange")
                exch[x].append((g, ui[i]))
    lookup = {}
    for q in combinations_with_replacement(range(len(pts)), r - n):
        if q in lookup:
            continue
        ref = tuple(sorted(q + ui))
        todo = [q]
        lookup[q] = ref
        while todo:
            h = todo.pop()

            def mark(s):
                key = tuple(sorted(s))
                if key not in lookup:
                    lookup[key] = ref
                    todo.append(key)

            for g in group:
                mark(g[t] for t in h)
            for x in set(h):
                for g, i in exch[x]:
                    tmp = list(h)
                    tmp.remove(x)
                    mark([g[i]] + [g[t] for t in tmp])
        yield ref, lookup


def right3(n, r):
    def rec(d, lab, V, free):
        if len(V) == r:
            yield V, free
            return
        if d < n:
            yield from rec(d + 1, lab + (d,), V + (unit3(n)[d],), free)
        if n - d >= r - len(V):
            return
        for x in points3(d):
            used = {}
            for t, c in zip(lab, x):
                if c:
                    used.setdefault(t, c)
            if 2 in used.values():
                continue
            l = next(iter(used))
            yield from rec(
                d,
                tuple(l if t in used else t for t in lab),
                V + (x + (0,) * (n - d),),
                free + (len(V),),
            )

    yield from rec(0, (), (), ())


def powers3(n):
    v = 1
    for i in range(n):
        yield v
        v *= 3


@cache
def extend(n, prefix, v):
    e = unit3(n)[next(j for j in range(n) if len(prefix) == 3**j)]
    return prefix + tuple(
        (plus(u, v, c), plus(w, e, c)) for c in (1, 2) for u, w in prefix
    )


def better3(n, y, lookup):
    pts = points3(n)
    ids = {v: i for i, v in enumerate(pts)}
    ref = tuple(sorted(y))
    masks = []
    for x in range(len(pts)):
        mask = 0
        for i in range(len(y)):
            if x == y[i]:
                continue
            prefix = (((0,) * n, (0,) * n),)
            b = dict(prefix)
            extra = []
            d = 0
            for j, h in enumerate(y):
                v = pts[x if i == j else h]
                if v in b:
                    extra.append(ids[normal(b[v])])
                else:
                    prefix = extend(n, prefix, v)
                    b = dict(prefix)
                    d += 1
            if d == n and lookup[tuple(sorted(extra))] < ref:
                mask |= 1 << i
        masks.append(mask)
    return masks


def packed(v):
    pos = neg = 0
    for i, x in enumerate(v):
        if x % 3 == 1:
            pos |= 1 << i
        if x % 3 == 2:
            neg |= 1 << i
    return pos, neg


def insert3(B, h):
    p, m = h
    while p | m:
        i = (p | m).bit_length() - 1
        if m >> i:
            p, m = m, p
        if i not in B:
            B[i] = p, m
            return
        b, a = B[i]
        z = ~(p | m)
        t = ~(a | b)
        p, m = (p & t) | (a & z) | (m & b), (m & t) | (b & z) | (p & a)


def ann3(B, N):
    for i in range(N):
        if i in B:
            continue
        p, m = 1 << i, 0
        for j in sorted(B):
            if j < i:
                continue
            a, b = B[j]
            c = (
                (a & m).bit_count()
                + (b & p).bit_count()
                - (p & a).bit_count()
                - (m & b).bit_count()
            ) % 3
            if c == 1:
                p |= 1 << j
            if c == 2:
                m |= 1 << j
        yield p, m


@cache
def outer3(y, z):
    return tuple(i * j for i in y for j in z)


@cache
def tangent3(y, z):
    return tuple(packed(outer3(e, z)) for e in unit3(len(y))) + tuple(
        packed(outer3(y, e)) for e in unit3(len(z))
    )


def dot3(v, w):
    a, b = v
    p, m = w
    return (
        (p & a).bit_count()
        + (m & b).bit_count()
        - (a & m).bit_count()
        - (b & p).bit_count()
    ) % 3


def represent3(vectors, target):
    """Express target in the given span, taking free coefficients to be zero."""
    rows = [list(row) + [value] for row, value in zip(zip(*vectors), target)]
    used = 0
    pivots = []
    for j in range(len(vectors)):
        pivot = next((i for i in range(used, len(rows)) if rows[i][j] % 3), None)
        if pivot is None:
            continue
        rows[used], rows[pivot] = rows[pivot], rows[used]
        row = [x * rows[used][j] % 3 for x in rows[used]]
        rows[used] = row
        for i in range(used + 1, len(rows)):
            rows[i] = [(x - rows[i][j] * y) % 3 for x, y in zip(rows[i], row)]
        pivots.append(j)
        used += 1
    need(all(row[-1] % 3 == 0 for row in rows[used:]), "mod-9 absorption span")
    coeffs = [0] * len(vectors)
    for j, row in reversed(list(zip(pivots, rows))):
        coeffs[j] = (row[-1] - sum(x * y for x, y in zip(row[:-1], coeffs))) % 3
    return coeffs


def check_adjusted3(Y, Z, E, events):
    """Construct lifted products and third-factor relations modulo nine."""
    a, n = len(Y[0]), len(Z[0])
    cols_per_term = a + n
    r = len(Y)
    positive, negative = 1, 0  # Affine constant has value one.
    for j in sorted(E):
        value = -dot3(E[j], (positive, negative)) % 3
        positive |= int(value == 1) << j
        negative |= int(value == 2) << j
    adjustment = [(positive >> j & 1) - (negative >> j & 1)
                  for j in range(1, 1 + r * cols_per_term)]
    L = [outer3(y, z) for y, z in zip(Y, Z)]

    def adjusted_pair(y, z, shift):
        return outer3(tuple(x + 3 * t for x, t in zip(y, shift[:a])),
                      tuple(x + 3 * t for x, t in zip(z, shift[a:])))

    lifted = [adjusted_pair(y, z, adjustment[i * cols_per_term:(i + 1) * cols_per_term])
              for i, (y, z) in enumerate(zip(Y, Z))]
    for s, x, z in events:
        P = outer3(x, z)
        residual = [sum(q * b for q, b in zip(s, row)) - v for row, v in zip(zip(*lifted), P)]
        need(all(v % 3 == 0 for v in residual), "mod-9 relation divides by three")
        partials = [outer3(e, z) for e in unit3(a)] + [outer3(x, e) for e in unit3(n)]
        delta = represent3(L + partials, [v // 3 for v in residual])
        lifted_point = adjusted_pair(x, z, delta[r:])
        # Adjust the third-factor coefficients on the pure basis to kill the relation.
        coeffs = [q - 3 * v for q, v in zip(s, delta[:r])]
        need(all((sum(q * b for q, b in zip(coeffs, row)) - v) % 9 == 0
                 for row, v in zip(zip(*lifted), lifted_point)), "mod-9 adjusted relation")


def solve3(Y, Z, events, sample=False):
    a, n = len(Y[0]), len(Z[0])
    L = [outer3(y, z) for y, z in zip(Y, Z)]
    T = [tangent3(y, z) for y, z in zip(Y, Z)]
    W = {}
    for v in L:
        insert3(W, packed(v))
    need(len(W) == len(L), "ternary independence")
    equations = []
    points = []
    fail = False
    for s, x in events:
        v = [0] * (a * n)
        for j, t in enumerate(s):
            if t:
                for i, h in enumerate(L[j]):
                    v[i] += t * h
        i = x.index(1)
        z = tuple(h % 3 for h in v[n * i : n * (i + 1)])
        P = outer3(x, z)
        need(any(z) and all((u - h) % 3 == 0 for u, h in zip(v, P)), "ternary purity")
        if sample:
            points.append((s, x, z))
        B = W.copy()
        for g in tangent3(x, z):
            insert3(B, g)
        if len(B) == a * n:
            continue
        k = packed((u - h) // 3 for u, h in zip(v, P))
        for f in ann3(B, a * n):
            c = dot3(k, f)
            if c:
                fail = True
            equations.append((s, f, c))
    if not fail:
        return 0
    E = {}
    for s, f, c in equations:
        row = [c]
        for t, G in zip(s, T):
            if t:
                row.extend(t * dot3(g, f) for g in G)
            else:
                row.extend([0] * (a + n))
        insert3(E, packed(row))
    need(0 not in E, ("ternary obstruction", Y, Z))
    if sample:
        check_adjusted3(Y, Z, E, points)
    return 1


@cache
def echelon(n, k):
    if not k:
        return ((),)
    if n < k:
        return ()
    return tuple(
        [tuple(v + (0,) for v in row) for row in echelon(n - 1, k)]
        + [
            tuple(v + (0,) for v in row) + (x + (1,),)
            for row in echelon(n - 1, k - 1)
            for x in product(range(3), repeat=n - 1)
            if all(not x[max(i for i, t in enumerate(v) if t)] for v in row)
        ]
    )


def planes(R):
    full = (1 << len(R)) - 1

    def vec(row, j, c):
        b = bytes(int(x[j] == c) for x in row)
        return sum(int.from_bytes(b[k::8], "little") << k for k in range(8))

    base = [[(vec(row, j, 1), vec(row, j, 2)) for j in range(5)] for row in zip(*R)]
    work = [full] * 6561
    for j in range(5):

        def visit(r, idx, p, m):
            if r == 8:
                work[idx] &= ~(p | m)
                return
            b, a = base[r][j]
            z = ~(p | m)
            t = ~(a | b)
            visit(r + 1, idx, p, m)
            visit(
                r + 1,
                idx + pow3[r],
                (p & t) | (b & z) | (m & a),
                (m & t) | (a & z) | (p & b),
            )
            visit(
                r + 1,
                idx + 2 * pow3[r],
                (p & t) | (a & z) | (m & b),
                (m & t) | (b & z) | (p & a),
            )

        visit(0, 0, 0, 0)
    return work


pow3 = tuple(powers3(8))


def prep3(a):
    L = list(left3(a, 8))
    for y, g in L:
        c = Counter(y)
        if max(c.values()) < 5:
            Y = tuple(sorted(y, key=lambda x: (-c[x], x)))
            yield tuple(sorted(c.values(), reverse=True)), Y, better3(a, Y, g)


P5 = points3(5)
ix5 = {x: i for i, x in enumerate(P5)}
I5 = bytes(range(121))


def actions5():
    return tuple(
        bytes(ix5[normal(x[:i] + ((x[i] + x[j]) % 3,) + x[i + 1 :])] for x in P5)
        for i in range(5)
        for j in range(5)
        if i != j
    )


@cache
def spaces5(m):
    D = {}
    for H in echelon(5, m):
        v = tuple(
            sorted(
                ix5[
                    normal(
                        tuple(sum(c * y for c, y in zip(v, col)) % 3 for col in zip(*H))
                    )
                ]
                for v in points3(m)
            )
        )
        D[bytes(v)] = tuple(normal(h) for h in H)
    return D


@cache
def subflags(G, m, last):
    if not G:
        return tuple((H, ()) for H in spaces5(m).values())
    seen = set()
    out = []
    for v, H in spaces5(m).items():
        if v in seen:
            continue
        seen.add(v)
        st = set()
        todo = [v]
        tab = {v: I5}
        while todo:
            s = todo.pop()
            for g in G:
                u = bytes(sorted(g[i] for i in s))
                if u not in seen:
                    seen.add(u)
                    if not last:
                        tab[u] = bytes(g[i] for i in tab[s])
                    todo.append(u)
                elif not last and len(st) < 12:
                    h = tab[u]
                    k = bytes(h.index(g[i]) for i in tab[s])
                    if k != I5:
                        st.add(k)
        out.append((H, tuple(sorted(st))))
    return tuple(out)


def flags5(p, square):
    limit = p[0] - 1 if square and p[1] == 1 and p[0] <= 2 else 99

    def rec(G, V, i):
        if i == len(p):
            yield V
            return
        for H, K in subflags(G, p[i], i + 1 == len(p)):
            W = V + H
            if limit == 99 or len(W) - len(set(W)) <= limit:
                yield from rec(K, W, i + 1)

    return rec(actions5(), (), 0)


def clean3(V):
    # list of coefficients of all linear combinations with row directions and signs
    return tuple(sum(v * w % 3 * p for v, w, p in zip(V, s, pow3)) for s in points3(8))


@cache
def ratios(V):
    return clean3(V)


def masksfast(a, y, wh, bad):
    r = len(y)
    ok = wh[0] if a == 3 else full_span
    P = points3(a)
    A = list(zip(*(P[i] for i in y)))
    events = []
    keys = [ratios(v) for v in A]
    neg = {(j, i): ratios(plus(A[j], A[i], -1)) for j in range(a) for i in range(j)}
    pos = {(j, i): ratios(plus(A[j], A[i])) for j in range(a) for i in range(j)}
    for t, s in enumerate(points3(r)):
        use = sum(1 << i for i, w in enumerate(s) if w)
        if use.bit_count() < 2:
            continue
        live = ok
        for i, key in enumerate(keys):
            z = live & wh[key[t]]
            m = live ^ z
            live = z
            if not m:
                continue
            todo = [(m, (0,) * i + (1,))]
            for j in range(i + 1, a):
                q = wh[keys[j][t]], wh[neg[j, i][t]], wh[pos[j, i][t]]
                todo = [
                    (z, b + (k,))
                    for u, b in todo
                    for k, h in enumerate(q)
                    if (z := u & h)
                ]
                if not todo:
                    break
            for m, x in todo:
                if bad[P.index(x)] & use:
                    ok ^= m
                else:
                    events.append((s, x, m))
            if not live:
                break
        ok ^= live
        if not ok:
            return 0, []
    at = [ok] + [0] * 5
    for s, x, m in events:
        for j in range(5, 0, -1):
            at[j] |= at[j - 1] & m
    ok = at[-1]
    edges = [
        ([j for j, t in enumerate(s) if t], v) for s, x, m in events if (v := m & ok)
    ]
    reached = [ok] + [0] * 7
    for _ in range(7):
        old = reached[:]
        for ix, v in edges:
            h = 0
            for i in ix:
                h |= reached[i]
            h &= v
            for i in ix:
                reached[i] |= h
        if reached == old:
            break
    for h in reached:
        ok &= h
    return ok, events


def runrow(args):
    a, y, bad = args
    ok, E = masksfast(a, y, wh, bad)
    ixs = {i: [] for i in indices(ok)}
    for s, x, m in E:
        for i in indices(ok & m):
            ixs[i].append((s, x))
    Y = tuple(points3(a)[i] for i in y)
    adj = 0
    for i, H in ixs.items():
        adj += solve3(Y, R[i], H, sample=not adj)
    return a, len(ixs), adj


def check_ternary_totals(totals):
    need((totals[3], totals[-3]) == (82064, 7240), "ternary (3,5) systems and adjustments")
    need((totals[4], totals[-4]) == (13053, 2087), "ternary (4,5) systems and adjustments")


def run8():
    global R, wh, full_span
    G = defaultdict(list)
    for a in (3, 4):
        for p, y, bad in prep3(a):
            G[p].append((a, y, bad))
    totals = Counter()
    sample_counts = Counter()
    left_counts = Counter()
    for p, rules in sorted(G.items(), reverse=True):
        if p[1] == 1 and p[0] <= 2:
            R = [v for v, f in right3(5, 8) if p[0] == 1 or v[0] != v[1]]
        else:
            R = list(flags5(p, False))
        wh = planes(R)
        # For 4 by 5 retain exactly the lists of right rank five.
        # Count the kernel elements in parallel at every list position.
        count = [0] * 13
        for h in wh:
            i = 0
            while h:
                h, count[i] = h & count[i], h ^ count[i]
                i += 1
        full_span = wh[0]
        for i, h in enumerate(count):
            full_span &= h if 27 >> i & 1 else ~h
        with mp.get_context("fork").Pool(min(9, len(rules))) as pool:
            res = list(pool.imap_unordered(runrow, rules))
        for a in (3, 4):
            section = [(n, m) for k, n, m in res if k == a]
            n = sum(x for x, y in section)
            m = sum(y for x, y in section)
            print(a, p, len(R), len(section), n, m, flush=True)
            totals[a] += n
            totals[-a] += m
            left_counts[a] += len(section)
            sample_counts[a] += sum(k > 0 for _, k in section)
        del R, wh
    print("ternary systems", sorted(totals.items()))
    check_ternary_totals(totals)
    need(left_counts == {3: 73, 4: 167}, "ternary left lists")
    need(all(sample_counts[a] > 0 for a in (3, 4)), "mod-9 adjusted samples")
    print("mod-9 adjusted samples", sorted(sample_counts.items()))


def worker(job):
    import io, contextlib

    stream = io.StringIO()
    with contextlib.redirect_stdout(stream):
        tag, kind = job
        T = tuple(map(tuple, DATA[tag]))
        d, M = target(tag)
        C = planes2(d, T)[1]
        B = tangent(d, T)
        if kind == "upper":
            upper()
        elif kind == "direct":
            direct(T, d, M, C, B, tag)
        elif kind == "cube":
            cube(T, d, M, C, B)
        elif kind == "gl":
            gl445(T, d, M, C)
        elif kind == "walk":
            walk555(T, d, M, C, B)
        elif kind == "radius":
            radius(tag, T, d, M, C, B)
        else:
            need(False)
    return stream.getvalue()


def run_pf():
    for tag in ["445", "555"]:
        T = tuple(map(tuple, DATA[tag]))
        d, M = target(tag)
        pf(tag, T, d, M, planes2(d, T)[1], tangent(d, T))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    load_certificates(args.root.joinpath("CERTIFICATES.json"))
    small()
    endpoints()
    explicit445()
    need(len(DATA) == 20)
    for tag, X in sorted(DATA.items()):
        audit(tag, tuple(map(tuple, X)))
    print("20 trace targets, 17 exact signings")
    jobs = [
        ("444", "upper"),
        ("444", "direct"),
        ("444", "cube"),
        ("445", "direct"),
        ("445", "gl"),
        ("445", "radius"),
        ("555", "direct"),
        ("555", "radius"),
        ("555", "walk"),
    ]
    proc = mp.get_context("fork").Process(target=run_pf)
    proc.start()
    with mp.get_context("fork").Pool(9) as pool:
        series = pool.map_async(worker, jobs)
        proc.join()
        need(proc.exitcode == 0)
        for s in series.get():
            print(s, end="")
    run8()


if __name__ == "__main__":
    main()
