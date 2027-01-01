#!/usr/bin/env python3
"""Exact finite calculations for Witt carry and tensor lifts."""

import argparse
import json
import multiprocessing as mp
import os
from pathlib import Path
import stat
import sys
from collections import Counter, defaultdict
import itertools as it
from itertools import combinations_with_replacement
from itertools import product, combinations, permutations
from functools import cache


class ClaimError(Exception):
    pass


def need(ok, why):
    if not ok:
        raise ClaimError(why)


def bits(n):
    while n:
        b = n & -n
        yield b.bit_length() - 1
        n ^= b


def units(n):
    return tuple(1 << j for j in range(n))


def xor(v):
    x = 0
    for i in v:
        x ^= i
    return x


def span(V):
    a = [0]
    for x in V:
        a.extend([t ^ x for t in a])
    return tuple(a)


def red(x, B):
    while x and x.bit_length() in B:
        x ^= B[x.bit_length()]
    return x


def basis(V):
    B = {}
    for v in V:
        w = red(v, B)
        if w:
            B[w.bit_length()] = w
    return B


@cache
def pair(x, y, n):
    return sum(y << (n * i) for i in bits(x))


def op(d):
    a, b, c = d

    def col(x, y, z):
        return pair(x, pair(y, z, c), b * c)

    @cache
    def derivatives(x, y, z):
        u = pair(y, z, c)
        v = pair(x, z, b * c)
        w = pair(x, pair(y, 1, c), b * c)
        return (
            tuple(u << (b * c * i) for i in range(a))
            + tuple(v << (c * i) for i in range(b))
            + tuple(w << i for i in range(c))
        )

    return col, derivatives


def mm(m, n, p):
    d = m * n, n * p, p * m
    s = tuple(
        (1 << (i * n + j), 1 << (j * p + k), 1 << (k * m + i))
        for i, j, k in product(range(m), range(n), range(p))
    )
    return d, s


def flips(S):
    for i, j in combinations(range(len(S)), 2):
        for k in range(3):
            if S[i][k] != S[j][k]:
                continue
            for a, b in [(i, j), (j, i)]:
                x, y = list(S[a]), list(S[b])
                x[k - 2] ^= y[k - 2]
                y[k - 1] ^= x[k - 1]
                if x[k - 2] and y[k - 1]:
                    z = list(S)
                    z[a], z[b] = tuple(x), tuple(y)
                    yield tuple(sorted(z))


def carry(S, col):
    x = y = 0
    for t in S:
        u = col(*t)
        y ^= x & u
        x ^= u
    return x, y




def separating_form(rows, carry_value, generators):
    remainder = red(carry_value, rows)
    if not remainder:
        return 0
    phi = 1 << (remainder.bit_length() - 1)
    for j in sorted(rows):
        if (rows[j] & phi).bit_count() % 2:
            phi |= 1 << (j - 1)
    need((phi & carry_value).bit_count() % 2 == 1, "dual pairing")
    need(all(not ((phi & g).bit_count() % 2) for g in generators), "dual partial")
    return phi


def analyze(scheme, d, target, target_high=0, standard=()):
    col, der = op(d)
    low, high = carry(scheme, col)
    need(low == target, "fixed target")
    need(all(0 < x < 1 << n for t in scheme for x, n in zip(t, d)), "nonzero factors")
    k = high ^ target_high
    partials = [g for t in scheme for g in der(*t)]
    J = basis(partials)
    fixed = separating_form(J, k, partials)
    answer = dict(dimensions=d, length=len(scheme), carry=k, tangent_rank=len(J),
                  fixed_pairing=int(bool(fixed)), fixed_dual=fixed)
    if standard:
        signs = [col(*t) for t in standard]
        signed = basis([*J.values(), *signs])
        dual = separating_form(signed, k, [*partials, *signs])
        free = basis([*signed.values(), *(g for t in standard for g in der(*t))])
        answer.update(sign_rank=len(signed), sign_dual=dual, sign_pairing=int(bool(dual)),
                      free_rank=len(free), free_lifts=int(not red(k, free)))
    return answer


HISTOGRAM = (8, 28, 41, 55, 68, 69, 57, 41, 15, 2)


def explore(seed, d, target):
    col, der = op(d)
    t = tuple(sorted(seed))
    seen = {t}
    todo = [t]
    edges = 0
    hist = Counter()
    for scheme in todo:
        m, k = carry(scheme, col)
        need(m == target and all(all(t) for t in scheme), "flip target")
        J = basis(g for t in scheme for g in der(*t))
        need(not red(k, J), "obstructed flip vertex")
        hist[len(J)] += 1
        neighbors = set(flips(scheme))
        edges += len(neighbors)
        for v in sorted(neighbors - seen):
            todo.append(v)
            seen.add(v)
    return dict(vertices=len(seen), incidences=edges, histogram=sorted(hist.items()))


def small_failure(name):
    if name == "arbitrary":
        d, scheme, high = (1, 2, 2), [(1, 1, 1)], 8
        want = 3
    elif name == "matrix":
        d, scheme, high = (1, 3, 3), [(1, 3, 3), (1, 6, 6)], 0
        want = 8
    elif name == "rectangular":
        d, scheme, high = (2, 2, 3), [(1, 3, 3), (3, 1, 6)], 0
        want = 10
    else:
        d, scheme, high = (4, 4, 4), [(1, 3, 3), (3, 1, 6), (4, 4, 4), (8, 8, 8)], 0
        need(all(len(basis(v)) == 4 for v in zip(*scheme)), "concise rank four")
        want = 40
    target, _ = carry(scheme, op(d)[0])
    result = analyze(scheme, d, target, high)
    need((result["tangent_rank"], result["fixed_pairing"]) == (want, 1), "minimal obstruction")
    return result


def square_scheme(n, data):
    d, standard = mm(n, n, n)
    target, _ = carry(standard, op(d)[0])
    scheme = [tuple(t) for t in data[f"A{n}"]]
    result = analyze(scheme, d, target, standard=standard if n >= 4 else ())
    if n >= 4:
        expected = {4: (47, 2117, 2135, 3183), 5: (96, 6836, 6856, 10561)}
        need(tuple(result[k] for k in ("length", "tangent_rank", "sign_rank", "free_rank"))
             == expected[n], "square dimensions")
        need(all(result[k] for k in ("fixed_pairing", "sign_pairing", "free_lifts")),
             "square obstructions")
    return result


def flip_components(data):
    d, standard = mm(3, 3, 3)
    target, _ = carry(standard, op(d)[0])
    digit = {"0": 0, "+": 1, "-": -1}
    V = [tuple(digit[z] for z in v) for v in data["LAD"].split()]
    L = tuple(zip(V[::3], V[1::3], V[2::3]))
    need(len(L) == 23 and all(
        sum(x[i] * y[j] * z[k] for x, y, z in L) == ((target >> (81 * i + 9 * j + k)) & 1)
        for i, j, k in product(range(9), repeat=3)), "Laderman integer scheme")
    reduced = [tuple(sum((x % 2) << i for i, x in enumerate(v)) for v in term) for term in L]
    isolated = explore(reduced, d, target)
    component = explore([tuple(t) for t in data["A3"]], d, target)
    need(isolated == dict(vertices=1, incidences=0, histogram=[(545, 1)]), "isolated")
    need((component["vertices"], component["incidences"]) == (384, 3216), "component")
    need(tuple(component["histogram"]) == tuple(zip(range(530, 540), HISTOGRAM)), "flip histogram")
    return [isolated, component]


def rankseven():
    d, s = mm(2, 2, 2)
    H = [xor(pair(y, z, 4) for a, y, z in s if a == x) for x in units(4)]
    B = basis(H)

    def proj(v):
        for j in sorted(B, reverse=True):
            if v >> (j - 1) & 1:
                v ^= B[j]
        return v

    tab = Counter(proj(pair(x, y, 4)) for x, y in product(range(1, 16), repeat=2))
    need(not tab[0] and len(B) == 4, "slices")
    Lp = {x: [] for x in tab}
    for x, y in product(range(1, 16), repeat=2):
        Lp[proj(pair(x, y, 4))].append(pair(x, y, 4))
    A = sorted(tab)
    hits = set()
    for i, x in enumerate(A):
        for y in A[i + 1 :]:
            a = x ^ y
            w = tab[x] + tab[y] + tab[a]
            if w >= 6:
                need(len(basis(p for v in (x, y, a) for p in Lp.get(v, ()))) < 6, "six")
            for z in A:
                if z <= y or z == a:
                    continue
                if w + tab[z] + tab[x ^ z] + tab[y ^ z] + tab[a ^ z] >= 7:
                    hits.add(tuple(sorted((x, y, z, a, x ^ z, y ^ z, a ^ z))))
    ct = 0
    for E in hits:
        P = [p for v in E for p in Lp.get(v, ())]
        if len(basis(P)) < 7:
            continue
        for L in combinations(P, 7):
            J = basis(L)
            if len(J) == 7 and all(not red(h, J) for h in H):
                ct += 1
    need((len(A), len(hits), ct) == (198, 8334, 36), "rank seven count")
    return dict(cosets=len(A), spaces=len(hits), schemes=ct)


def reps222():
    # permutations within axes, unordered slices
    Q = list(permutations(range(3)))
    maps = [
        span([1 << (3 * u[i] + v[j]) for i, j in product(range(3), repeat=2)])
        for u, v in product(Q, repeat=2)
    ]
    least = [min(g[x] for g in maps) for x in range(512)]
    for a in range(512):
        if least[a] != a:
            continue
        H = [g for g in maps if g[a] == a]
        for b in range(a, 512):
            if least[b] < a or any(g[b] < b for g in H):
                continue
            K = [g for g in H if g[b] == b]
            for c in range(b, 512):
                if least[c] < a or any(g[c] < b for g in H) or any(g[c] < c for g in K):
                    continue
                if any(g[b] > c and g[c] == a and g[a] < b for g in maps):
                    continue
                yield a, b, c


def dual222(limit=None):
    D = (4, 4, 4)
    col, der = op(D)
    _, S = mm(2, 2, 2)
    M = carry(S, col)[0]
    # Link i at first index of A and second of C
    N = [2, 4, 15]
    h = [
        sum(
            1 << (16 * (2 * i + j) + 4 * (2 * t + k) + 2 * u + v)
            for i, j, t, k, u, v in product(range(2), repeat=6)
            if x >> (2 * i + v) & 1 and y >> (2 * j + t) & 1 and z >> (2 * k + u) & 1
        )
        for x, y, z in product(N, repeat=3)
    ]
    need(len(basis(h)) == 27 and all((m & M).bit_count() % 2 == 0 for m in h), "links")
    tabs = [span(h[i : i + 9]) for i in range(0, 27, 9)]
    # mask tests: restrictions to partials via lookup table
    T = list(product(range(1, 16), repeat=3))
    cols = [col(*t) for t in T]
    # intersection via slices D(x) ...
    P = [pair(a, b, 4) for a, b in product(range(1, 16), repeat=2)]
    zero = span([sum(1 << i for i, p in enumerate(P) if p & v) for v in units(16)])
    full = (1 << 225) - 1
    sing = [0] * 65536
    for w in range(65536):
        mask = full
        for j in range(4):
            r = w >> (4 * j) & 15
            c = (w >> j) & 4369
            for i in range(4):
                mask &= ~(zero[r << (4 * i)] | zero[c << i])
        sing[w] = mask
    ct = Counter()
    for a, b, c in reps222():
        if limit is not None and ct["reps"] == limit:
            break
        ct["reps"] += 1
        phi = tabs[0][a] ^ tabs[1][b] ^ tabs[2][c]
        if not phi:
            continue
        H = [(phi >> (16 * i)) & 65535 for i in range(4)]
        live = full & ~(zero[H[0]] | zero[H[1]] | zero[H[2]] | zero[H[3]])
        A = [(i, sing[w] & live) for i, w in enumerate(span(H)) if i and sing[w] & live]
        if len(basis(i for i, s in A)) < 4:
            continue
        ct["span"] += 1
        J = {}
        for i, s in A:
            for j in bits(s):
                u = cols[225 * (i - 1) + j]
                q = red((u << 1) | ((phi & u).bit_count() // 2 % 2), J)
                if q:
                    J[q.bit_length()] = q
        if red((M << 1) | ((phi & M).bit_count() // 2 % 2) ^ 1, J) == 0:
            raise ClaimError(("MM222", phi))
        if not red((M << 1) | ((phi & M).bit_count() // 2 % 2), J):
            ct["possible"] += 1
    if limit is None:
        need(ct == dict(reps=671469, span=112767, possible=2521), "MM cover")
    return tuple(ct[k] for k in ("reps", "span", "possible"))


@cache
def iso(n):
    if n == 5:
        return (tuple(range(32)),)  # trivial subgroup suffices
    if n == 0:
        return ((0,),)
    # Automorphisms of the newly added directions.
    return tuple(
        span(v)
        for v in permutations(range(1, 1 << n), n)
        if len(set(span(v))) == 1 << n
    )


def indices(v):
    for i, x in enumerate(v.to_bytes((v.bit_length() + 7) // 8, "little")):
        if x:
            for j in bits(x):
                yield i * 8 + j


def reduce_xor(v):
    w = 0
    for x in v:
        w ^= x
    return w


def thin():
    pts = range(1, 8)
    lines = [tuple(j for j in pts if (x & j).bit_count() % 2 == 0) for x in pts]
    kernel = {s for s in range(128) if reduce_xor(i + 1 for i in bits(s)) == 0}
    functions = {
        sum(((a + (b & x).bit_count()) % 2) << (x - 1) for x in pts)
        for a in (0, 1)
        for b in range(8)
    }
    need(kernel == functions and len(functions) == 16, "affine functions")
    need(
        [
            s
            for s in range(128)
            if all(
                not reduce_xor(j for j in line if s >> (j - 1) & 1) for line in lines
            )
        ]
        == [0, 127],
        "propagation",
    )
    need(
        sum((j & x).bit_count() // 2 for x, line in zip(pts, lines) for j in line) == 9,
        "half dots",
    )
    # If each of three pairs has dependent product support and odd dot,
    # all three left columns must be 111.
    for line in lines:
        need(
            [
                m
                for m in pts
                if m.bit_count() % 2 and not reduce_xor(line[j] for j in bits(m))
            ]
            == [7],
            "three terms",
        )
    U = []
    for x, line in zip(pts, lines):
        e = [1 << (j - 1) for j in line]
        m = sum(e)
        U.append((x, m, m))
        U.extend((x, t, m ^ t) for t in e)
    phi = sum(1 << (49 * i + 8 * (j - 1)) for j in pts for i in bits(j))

    def tensor(x, y, z):
        return pair(x, pair(y, z, 7), 49)

    cols = [tensor(*v) for v in U]
    entries = [sum((c >> i) & 1 for c in cols) for i in range(147)]
    need(len(cols) == 28 and not any(v % 2 for v in entries), "Fano cancellation")
    k = sum((v // 2 % 2) << i for i, v in enumerate(entries))
    need(
        k == reduce_xor(x & y for j, x in enumerate(cols) for y in cols[:j]),
        "pair formula",
    )
    T = basis(
        tensor(*(v[:i] + (e,) + v[i + 1 :]))
        for v in U
        for i, d in enumerate((3, 7, 7))
        for e in units(d)
    )
    need(
        len(T) == 146
        and red(k, T)
        and (phi & k).bit_count() % 2 == 1
        and all((phi & t).bit_count() % 2 == 0 for t in T.values()),
        "Fano certificate",
    )
    perm = {
        j: next(
            h
            for h in pts
            if all(
                (x & j).bit_count() % 2 == (mul(2, x) & h).bit_count() % 2 for x in pts
            )
        )
        for j in pts
    }

    def transport(y):
        return sum(1 << (perm[i + 1] - 1) for i in bits(y))

    need(
        {(mul(2, x), transport(y), transport(z)) for x, y, z in U} == set(U),
        "C7 action",
    )
    # Four products replacing a rank-two slice with a shared first vector.
    G = [(5, 5), (6, 6), (3, 4), (4, 3)]
    need(xor(pair(y, z, 3) for y, z in G) == 17, "compression")
    for b, c, e in product((0, 1), repeat=3):
        f = b * 273 + c * 2 + e * 8
        need(
            all((f & pair(y, z, 3)).bit_count() % 2 == 0 for y, z in G), "new direction"
        )
    return dict(length=len(U), tangent_rank=len(T), pairing=(phi & k).bit_count() % 2)


# Projective pair bases over the ternary field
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


def righttab(n, r):
    rows = list(right3(n, r))
    tab = [bytearray((len(rows) + 7) // 8) for _ in range(3 * list(powers3(r))[-1])]
    for j, (V, free) in enumerate(rows):
        piv = [i for i in range(r) if i not in free]
        for vec in points3(len(free)):
            c = [0] * r
            for i, t in zip(free, vec):
                c[i] = t
                for k, x in zip(piv, V[i]):
                    c[k] -= t * x
            idx = sum((x % 3) * p for p, x in zip(powers3(r), c))
            tab[idx][j // 8] |= 1 << (j % 8)
            idx = sum((-x % 3) * p for p, x in zip(powers3(r), c))
            tab[idx][j // 8] |= 1 << (j % 8)
    wh = [int.from_bytes(t, "little") for t in tab]
    wh[0] = (1 << len(rows)) - 1
    return [v for v, f in rows], wh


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
            b = {(0,) * n: (0,) * n}
            extra = []
            d = 0
            for j, h in enumerate(y):
                v = pts[x if i == j else h]
                if v in b:
                    extra.append(ids[normal(b[v])])
                else:
                    e = unit3(n)[d]
                    d += 1
                    b.update(
                        {
                            plus(u, v, c): plus(w, e, c)
                            for c in (1, 2)
                            for u, w in b.items()
                        }
                    )
            if d == n and lookup[tuple(sorted(extra))] < ref:
                mask |= 1 << i
        masks.append(mask)
    return masks


def masks3(a, y, wh, bad, threshold):
    r = len(y)
    ok = wh[0]
    P = points3(a)
    A = list(zip(*(P[i] for i in y)))
    powers = list(powers3(r))
    events = []
    for s in points3(r):
        use = sum(1 << i for i, t in enumerate(s) if t)
        if use.bit_count() < 2:
            continue
        rows = [[v * w % 3 for v, w in zip(s, col)] for col in A]
        pos = [sum(v * p for v, p in zip(row, powers)) for row in rows]
        z = ok
        for p in pos:
            z &= wh[p]
        ok ^= z
        # ratio from first nonzero row
        live = ok
        for i, t in enumerate(pos):
            m = live & ~wh[t]
            live ^= m
            if not m:
                continue
            todo = [(m, (0,) * i + (1,))]
            for j in range(i + 1, a):
                q = [wh[pos[j]]]
                for c in (-1, 1):
                    q.append(
                        wh[
                            sum(
                                (u + c * v) % 3 * p
                                for u, v, p in zip(rows[j], rows[i], powers)
                            )
                        ]
                    )
                todo = [
                    (u & h, b + (k,)) for u, b in todo for k, h in enumerate(q) if u & h
                ]
                if not todo:
                    break
            for m, x in todo:
                if bad[P.index(x)] & use:
                    ok ^= m
                else:
                    events.append((s, x, m))
    at = [ok] + [0] * threshold
    for s, x, m in events:
        for j in range(threshold, 0, -1):
            at[j] |= at[j - 1] & m
    ok = at[-1]
    reached = [ok] + [0] * (r - 1)
    for _ in range(r - 1):
        for s, x, m in events:
            h = 0
            for j, t in enumerate(s):
                if t:
                    h |= reached[j]
            for j, t in enumerate(s):
                if t:
                    reached[j] |= h & m
    for h in reached:
        ok &= h
    return ok, events


def cases3(a, n, r):
    full = list(left3(a, r))
    R, wh = righttab(n, r)
    for y, lookup in full:
        if max(Counter(y).values()) >= n:
            continue
        bad = better3(a, y, lookup)
        ok, events = masks3(a, y, wh, bad, 3)
        yield tuple(points3(a)[i] for i in y), R, ok, events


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


def solve3(Y, Z, events):
    a, n = len(Y[0]), len(Z[0])
    L = [outer3(y, z) for y, z in zip(Y, Z)]
    T = [tangent3(y, z) for y, z in zip(Y, Z)]
    W = {}
    for v in L:
        insert3(W, packed(v))
    need(len(W) == len(L), "ternary independence")
    equations = []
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
    return 1


def count3(a, n, r):
    size = total = adjust = 0
    for Y, R, ok, events in cases3(a, n, r):
        size += 1
        S = {}
        while ok:
            b = ok & -ok
            S[b.bit_length() - 1] = []
            ok ^= b
        live = sum(1 << i for i in S)
        for s, x, m in events:
            z = m & live
            while z:
                b = z & -z
                S[b.bit_length() - 1].append((s, x))
                z ^= b
        for i, H in S.items():
            need(len(H) >= 3, "ternary count")
            total += 1
            adjust += solve3(Y, R[i], H)
    return size, len(R), total - adjust, adjust


def dot(v, w):
    return sum(a * b for a, b in zip(v, w))


def plane3():
    P = points3(3)
    systems = []
    for x in P:
        line = [j for j, t in enumerate(P) if dot(x, t) % 3 == 0]
        need(len(line) == 4, "plane order")
        vals = []
        for v in points3(4):
            if any(sum(P[j][i] * c for j, c in zip(line, v)) % 3 for i in range(3)):
                continue
            col = [sum(c * dot(x, P[j]) // 3 for j, c in zip(line, v))] + [0] * 39
            for j, c in zip(line, v):
                col[1 + 3 * j : 4 + 3 * j] = [c * t for t in x]
            vals.append(packed(col))
        need(len(vals) == 4, "local projective rows")
        systems.append(vals[:2])
    ct = 0
    for selection in combinations(systems, 7):
        B = {}
        for G in selection:
            for u in G:
                insert3(B, u)
        need(0 not in B, "short ternary stress")
        ct += 1
    return ct


def witness3():
    normals = (
        [(1, 0, -i) for i in range(3)]
        + [(1, -1, -i) for i in range(3)]
        + [(0, 1, -t) for t in range(2)]
    )
    rows = []
    for i in range(3):
        rows.append(((i, 0, 1), {i: 1, 3 + i: -1, 6: -1}))
        rows.append(((i, 1, 1), {i: -1, 3 + (i - 1) % 3: 1, 7: 1}))
    rows.extend(
        [
            ((0, 1, 0), {i: 1 for i in range(3)}),
            ((1, 1, 0), {i + 3: -1 for i in range(3)}),
        ]
    )
    triples = []
    for x, r in rows:
        a = tuple(r.get(i, 0) for i in range(8))
        y = tuple(int(i in r) for i in range(8))
        triples.append((x, y, a))
        for j in r:
            triples.append(
                (x, unit3(8)[j], tuple(-t if i != j else 0 for i, t in enumerate(a)))
            )
    phi = tuple(
        normals[j][i] if j == k else 0
        for i, j, k in product(range(3), range(8), range(8))
    )

    def tensor(x, y, z):
        return outer3(x, outer3(y, z))

    cols = [tensor(*v) for v in triples]
    sums = list(map(sum, zip(*cols)))
    need(len(cols) == 32 and all(s % 3 == 0 for s in sums), "ternary cancellation")
    K = tuple(s // 3 % 3 for s in sums)
    for t, k in zip(zip(*cols), K):
        e = -sum(x * x * y for i, x in enumerate(t) for j, y in enumerate(t) if i != j)
        e += sum(x * y * z for x, y, z in combinations(t, 3))
        need((e - sum(x * x * x for x in t) // 3) % 3 == 0, "ternary carry formula")
    B = {}
    for v in triples:
        for i, d in enumerate((3, 8, 8)):
            for e in unit3(d):
                t = tensor(*(v[:i] + (e,) + v[i + 1 :]))
                need(dot(phi, t) % 3 == 0, "ternary derivative")
                insert3(B, packed(t))
    need(len(B) == 191 and dot(phi, K) % 3 == 2, "ternary detector")
    insert3(B, packed(K))
    need(len(B) == 192, "ternary nonmembership")
    return len(cols), len(B) - 1, dot(phi, K) % 3


TERNARY = {
    (3, 3, 5): (7, 105, 82, 0),
    (3, 3, 6): (14, 1085, 1943, 21),
    (3, 4, 6): (18, 620, 808, 0),
    (3, 4, 7): (34, 17710, 61510, 2677),
    (3, 5, 7): (38, 3297, 5367, 24),
    (4, 4, 7): (49, 17710, 8813, 123),
}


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

    base = [[(vec(row, j, 1), vec(row, j, 2)) for j in range(4)] for row in zip(*R)]
    work = [full] * 6561
    for j in range(4):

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
        if max(c.values()) < 4:
            Y = tuple(sorted(y, key=lambda x: (-c[x], x)))
            yield tuple(sorted(c.values(), reverse=True)), Y, better3(a, Y, g)


P4 = points3(4)
ix4 = {x: i for i, x in enumerate(P4)}
I4 = bytes(range(40))


def actions4():
    return tuple(
        bytes(ix4[normal(x[:i] + ((x[i] + x[j]) % 3,) + x[i + 1 :])] for x in P4)
        for i in range(4)
        for j in range(4)
        if i != j
    )


@cache
def spaces4(m):
    D = {}
    for H in echelon(4, m):
        v = tuple(
            sorted(
                ix4[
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
        return tuple((H, ()) for H in spaces4(m).values())
    seen = set()
    out = []
    for v, H in spaces4(m).items():
        if v in seen:
            continue
        seen.add(v)
        st = set()
        todo = [v]
        tab = {v: I4}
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
                    if k != I4:
                        st.add(k)
        out.append((H, tuple(sorted(st))))
    return tuple(out)


def flags4(p, square):
    limit = p[0] - 1 if square and p[1] == 1 and p[0] <= 2 else 99

    def rec(G, V, i):
        if i == len(p):
            yield V
            return
        for H, K in subflags(G, p[i], i + 1 == len(p)):
            W = V + H
            if limit == 99 or len(W) - len(set(W)) <= limit:
                yield from rec(K, W, i + 1)

    return rec(actions4(), (), 0)


def clean3(V):
    # list of coefficients of all linear combinations with row directions and signs
    return tuple(sum(v * w % 3 * p for v, w, p in zip(V, s, pow3)) for s in points3(8))


@cache
def ratios(V):
    return clean3(V)


def masksfast(a, y, wh, bad):
    r = len(y)
    ok = wh[0]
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
    at = [ok] + [0] * 4
    for s, x, m in events:
        for j in range(4, 0, -1):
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
    y, bad = args
    ok, E = masksfast(mode_dim, y, wh, bad)
    ixs = {i: [] for i in indices(ok)}
    for s, x, m in E:
        for i in indices(ok & m):
            ixs[i].append((s, x))
    Y = tuple(points3(mode_dim)[i] for i in y)
    adj = 0
    for i, H in ixs.items():
        adj += solve3(Y, R[i], H)
    return len(ixs), adj


def run8(a):
    global R, wh, mode_dim
    mode_dim = a
    cts = [0, 0]
    G = defaultdict(list)
    for p, y, bad in prep3(a):
        G[p].append((y, bad))
    for p, rules in sorted(G.items(), reverse=True):
        if p[0] == 1:
            R = [v for v, f in right3(4, 8) if a == 3 or len(set(v)) == 8]
        else:
            R = list(flags4(p, a == 4))
        wh = planes(R)
        with mp.get_context("fork").Pool(min(10, len(rules))) as pool:
            res = list(pool.imap_unordered(runrow, rules))
        cts[0] += sum(i for i, j in res)
        cts[1] += sum(j for i, j in res)
        del R, wh
    return cts


def xlists(n, a):
    seen = set()
    for X in combinations_with_replacement(range(1, 1 << a), n):
        if X in seen or len(basis(X)) < a:
            continue
        if a == 2 and len(set(X)) < 3:
            continue
        for g in iso(a):
            seen.add(tuple(sorted(g[x] for x in X)))
        c = Counter(X)
        yield tuple(sorted(X, key=lambda x: (-c[x], x)))


def ylists(X, b):
    n = len(X)

    def go(d, Y, B):
        j = len(Y)
        if j == n:
            if d == b:
                yield Y
            return
        low = Y[-1] if j and X[j] == X[j - 1] else 1
        if b - d == n - j:
            low = 1 << d
        for y in range(low, (1 << d) + int(d < b)):
            v = red(pair(X[j], y, b), B)
            if v and len(B) >= n - b:
                continue
            if v:
                B[v.bit_length()] = v
            yield from go(max(d, y.bit_length()), Y + (y,), B)
            if v:
                del B[v.bit_length()]

    return go(0, (), {})


def kernel(L):
    B = {}
    C = []
    for i, x in enumerate(L):
        r = 1 << i
        while x and x.bit_length() in B:
            y, s = B[x.bit_length()]
            x ^= y
            r ^= s
        if x:
            B[x.bit_length()] = x, r
        else:
            C.append(r)
    return tuple(C)


def trans(V, n):
    return tuple(sum(((v >> i) & 1) << j for j, v in enumerate(V)) for i in range(n))


def circuits(n, a, b):
    for X in xlists(n, a):
        for Y in ylists(X, b):
            L = [pair(x, y, b) for x, y in zip(X, Y)]
            U = kernel(L)
            Z = trans(U, n)
            if min(Z) == 0:
                continue
            if len(basis(pair(p, z, len(U)) for p, z in zip(L, Z))) < n - 1:
                continue
            yield X, Y, Z


def choices(X, Y, Z):
    n = len(X)
    sets = set()
    for v in [zip(X, Y), zip(X, Z), zip(Y, Z)]:
        d = {}
        for j, t in enumerate(v):
            if t in d:
                sets.add((1 << d[t]) | (1 << j))
            d[t] = j
    for k in range(max(1, n - 6), 4):
        for m in combinations(range(n), k):
            mask = sum(1 << i for i in m)
            if all((mask & s).bit_count() == 1 for s in sets):
                yield m


@cache
def circop(d):
    return op(d)


def checkmark(U):
    X, Y, Z = U
    d = tuple(max(v).bit_length() for v in U)
    col, der = circop(d)
    T = list(zip(*U))
    m, k = carry(T, col)
    need(not m, "circuit")
    B = basis(col(*v) for v in T)
    G = [der(*v) for v in T]
    count = 0
    for M in choices(*U):
        if len(M) < 2:
            continue
        h = k
        if len(M) == 3:
            i, j, l = M
            for r, V in enumerate(U):
                if V[i] ^ V[j] == V[l]:
                    h ^= col(*(T[l][:r] + (V[i] & V[j],) + T[l][r + 1 :]))
        count += 1
        if not red(h, B):
            continue
        A = B.copy()
        for j, g in enumerate(G):
            if j not in M:
                for u in g:
                    while u and u.bit_length() in A:
                        u ^= A[u.bit_length()]
                    if u:
                        A[u.bit_length()] = u
        if red(h, A):
            raise ClaimError((U, M, h))
    return count


def worker(arg):
    return sum(checkmark(U) for U in circuits(*arg))


# Three moving slots in the two irreducible nontrivial C7 modules.
Q = range(3)
F = [1, 2, 4, 3, 6, 7, 5]
N = [0, 3, 5, 6, 7, 8]
edges = list(it.product(*[(2 * i, 2 * i + 1) for i in Q]))


def mask(t):
    return min(t, 7)


def has_type(P):
    for i, j, k in edges:
        m = mask(P[i]) & mask(P[j]) & mask(P[k])
        if not m:
            continue
        num = sum(P[t] == 8 for t in (i, j, k))
        if m.bit_count() < 2 or num > 1 or (num and m != 7):
            return False
    return True


def dim(t):
    return 1 if 0 < t < 7 else 2 if t in (7, 8) else 0


def configs():
    for U in it.combinations_with_replacement(it.product(N, repeat=2), 3):
        P = sum(U, ())
        if P > sum(sorted((y, x) for x, y in U), ()):
            continue
        if not has_type(P):
            continue
        yield P


def mul(a, b):
    return F[(F.index(a) + F.index(b)) % 7] if a and b else 0


@cache
def mat(t):
    if t == 0:
        return ((),)
    if t == 8:
        return tuple(((1, 0, x), (0, 1, y)) for x, y in product(F, repeat=2))
    j = (t & -t).bit_length() - 1
    return tuple(
        (v,) for v in product(*(F if t >> i & 1 else [0] for i in Q)) if v[j] == 1
    )


def feq(i, j, k):
    for a, b, c in product((1, 2, 4), repeat=3):
        if (
            a == 1
            and (
                a * (-1 if i % 2 else 1)
                + b * (-1 if j % 2 else 1)
                + c * (-1 if k % 2 else 1)
            )
            % 7
            == 0
        ):
            yield a, b, c


@cache
def valid(A, B, C, f):
    for u, v, w in product(A, B, C):
        x = 0
        for a, b, c in zip(u, v, w):
            if a and b and c:
                x ^= F[(f[0] * F.index(a) + f[1] * F.index(b) + f[2] * F.index(c)) % 7]
        if x:
            return False
    return True


def mov(P):
    E = [
        (e, f)
        for e in edges
        if mask(P[e[0]]) & mask(P[e[1]]) & mask(P[e[2]])
        for f in feq(*e)
    ]
    order = []
    for _ in range(6):

        def val(i):
            return (
                int(not order and P[i] >= 7),
                sum(1 for e, f in E if i in e and set(e) <= (set(order) | {i})),
                sum(1 for e, f in E if i in e),
                -dim(P[i]),
            )

        order.append(max((i for i in range(6) if i not in order), key=val))
    chk = {i: [] for i in order}
    for e, f in E:
        chk[max(e, key=order.index)].append((*e, f))
    D = [()] * 6

    def go(l, forest):
        if l == 6:
            yield tuple(D)
            return
        i = order[l]
        T = P[i]
        U = mat(T)
        if T:
            links = {k for k in Q if mask(T) >> k & 1}
            if not forest or (len(forest) == 2 and len(links) == 2 and links != forest):
                U = U[:1]
            elif len(forest) == 2 and len(links) == 3:
                z = next(iter(links - forest))
                # fix phase at the extra vertex relative to a vertex in forest
                r = next(iter(forest))
                if T == 7:
                    U = [A for A in U if A[0][z] == A[0][r]]
                else:
                    U = [
                        A
                        for A in U
                        if (A[0][2], A[1][2], 1)[z] == (A[0][2], A[1][2], 1)[r]
                    ]
            forest = forest | links
        for h in U:
            D[i] = h
            if all(valid(D[x], D[y], D[z], f) for x, y, z, f in chk[i]):
                yield from go(l + 1, forest)

    yield from go(0, set())


@cache
def bp(A, B):
    vals = []
    for x, y in product(A, B):
        vals.append(tuple(mul(a, b) for a, b in zip(x, y)))
    return [j for j in range(8) if all(xor(v[i] for i in bits(j)) == 0 for v in vals)]


def fixed(D):
    return tuple(
        tuple(
            basis(
                set(bp(D[2 * i - 4], D[2 * i - 1]))
                & set(bp(D[2 * i - 3], D[2 * i - 2]))
            ).values()
        )
        for i in Q
    )


@cache
def orbrows(A, B, W):
    return tuple(
        sum(1 << j for j, w in enumerate(W) if w >> i & 1)
        | (sum(mul(v[i], F[t]) << (3 * j) for j, v in enumerate(A)) << len(W))
        | (
            sum(mul(v[i], F[-t]) << (3 * j) for j, v in enumerate(B))
            << (len(W) + 3 * len(A))
        )
        for i in Q
        for t in range(7)
    )


def localQ(W):
    return list(
        zip(
            *[
                tuple(sum(1 << j for j, w in enumerate(V) if w >> i & 1) for i in Q)
                for V in W
            ]
        )
    )


allsub = set()
for a, b, c in product(range(8), repeat=3):
    allsub.add(tuple(basis(sorted(span((a, b, c)))).values()))


@cache
def subcode(G):
    return tuple(v for v in allsub if set(v).issubset(span(G)))


@cache
def proj(W, U):
    v = span(W)
    return tuple(
        sum(((v.index(h) >> j) & 1) << i for i, h in enumerate(U))
        for j in range(len(W))
    )


def reduce3(S):
    S = [t for t in S if all(t)]
    for i in Q:
        if len(S) > 1 and len({t[i] for t in S}) == 1:
            j = (i + 1) % 3
            k = (i + 2) % 3
            if len(basis(t[j] for t in S)) > len(basis(t[k] for t in S)):
                j, k = k, j
            L = []
            for t in S:
                if t[j] not in span(L):
                    L.append(t[j])
            out = []
            for l, v in enumerate(L):
                x = list(S[0])
                x[j] = v
                x[k] = xor(t[k] for t in S if (span(L).index(t[j]) >> l) & 1)
                if x[k]:
                    out.append(tuple(x))
            if len(out) < len(S):
                return reduce3(out)
    for i, j in combinations(range(len(S)), 2):
        for r in Q:
            if all(S[i][s] == S[j][s] for s in Q if s != r):
                v = list(S[i])
                v[r] ^= S[j][r]
                return reduce3(
                    [tuple(v)] + [s for l, s in enumerate(S) if l not in (i, j)]
                )
    return S


@cache
def target(W):
    S = reduce3(localQ(W))
    d = tuple(map(len, W))
    col, der = op(d)
    m, k = carry(S, col)
    need(m == carry(localQ(W), col)[0], "reduce")
    mark = [col(*t) for t in S]
    H = basis(
        xor(col(*(t[:j] + (b,) + t[j + 1 :])) for t in S if t[j] & a)
        for j in Q
        for a in units(d[j])
        for b in units(d[j])
    )
    return m, k, mark, H


@cache
def embeds(W, U):
    # map the 3-slot models by chosen lifts
    e = tuple(map(len, U))
    mats = [proj(w, u) for w, u in zip(W, U)]
    col = op(e)[0]
    mat = tuple(col(*t) for t in product(*mats))
    return mat


@cache
def pending(W, k):
    tests = []
    m = target(W)[0]
    for U in product(*(subcode(G) for G in W)):
        M, K, S, H = target(U)
        g = embeds(W, U)
        X = [g[j] for j in bits(m)]
        h = xor(g[j] for j in bits(k)) ^ xor(x & y for x, y in combinations(X, 2))
        need(xor(X) == M, "image")
        if red(h ^ K, H) or any(red(s, H) for s in S):
            tests.append(U)
    return tests


def testcase(D, W):
    rows = [orbrows(D[2 * i], D[2 * i + 1], W[i]) for i in Q]
    dims = tuple(max(r).bit_length() for r in rows)
    T = list(zip(*rows))
    col, der = op(dims)
    m, k = carry(T, col)
    d = tuple(map(len, W))
    M, K, S, H = target(W)
    tab = tuple(col(*t) for t in product(*(units(n) for n in d)))

    def embed(v):
        return xor(tab[j] for j in bits(v))

    need(m == embed(M), "projection")

    def ders(t):
        i = 0
        G = der(*t)
        for r in Q:
            n = 0
            for q in (len(W[r]), 3 * len(D[2 * r]), 3 * len(D[2 * r + 1])):
                if (t[r] >> n) & ((1 << q) - 1):
                    yield from G[i : i + q]
                n += q
                i += q

    J = basis(g for t in T for g in ders(t))
    # liftable fixed part solutions: intersection in echelon form
    B = {}
    null = []
    for i, g in enumerate(tab):
        v = 1 << i
        u = g
        while u:
            l = u.bit_length()
            if l in J:
                u ^= J[l]
            elif l in B:
                w, x = B[l]
                u ^= w
                v ^= x
            else:
                break
        if u:
            B[u.bit_length()] = (u, v)
        else:
            null.append(v)
    v = 0
    while k:
        l = k.bit_length()
        if l in J:
            k ^= J[l]
        elif l in B:
            w, x = B[l]
            k ^= w
            v ^= x
        else:
            raise ClaimError("no fixed")
    return v, tuple(null)


@cache
def hard(W, v, null):
    out = []
    for U in pending(W, v):
        M, K, S, H = target(U)
        g = embeds(W, U)
        X = [g[j] for j in bits(target(W)[0])]

        def ev(w):
            return xor(g[j] for j in bits(w))

        h = ev(v) ^ xor(x & y for x, y in combinations(X, 2))
        A = basis([*H.values(), *(ev(z) for z in null)])
        if red(h ^ K, A) or any(red(s, A) for s in S):
            out.append(U)
    return out


def onefixed():
    count = 0
    for W in product(sorted(allsub), repeat=3):
        d = tuple(map(len, W))
        col, der = op(d)
        T = localQ(W)
        m, k = carry(T, col)
        M, K, S, H = target(W)
        J = basis(g for t in T if all(t) for g in der(*t)[d[0] :])
        need(not red(k ^ K, J) and all(not red(s, J) for s in S), ("fixed", W, T))
        count += 1
    return count


def check7(P):
    count = 0
    for D in mov(P):
        W = fixed(D)
        v, N = testcase(D, W)
        need(not hard(W, v, N), ("projection targets", D, W))
        count += 1
    return count


def run7():
    need(len(allsub) == 16, "slot codes")
    for x in range(8):
        for y in range(8):
            need(mul(x ^ y, 2) == mul(x, 2) ^ mul(y, 2), "field")
    need(all(list(feq(*e)) for e in edges), "weights")
    fixed_count = onefixed()
    need(fixed_count == 4096, "C7 fixed cover")
    cases = [P for P in configs() if all(max(P[2 * i : 2 * i + 2]) for i in Q)]
    with mp.get_context("fork").Pool(5) as pool:
        n = sum(pool.imap_unordered(check7, cases))
    need(len(cases) == 249, "C7 pattern cover")
    need(n == 13986, "C7 moving cover")
    return dict(patterns=len(cases), moving_models=n, fixed_models=fixed_count)


def earlier(k):
    res = count3(*k)
    need(res == TERNARY[k], k)
    return res


def guard(raw, directory):
    raw = os.fspath(raw)
    path = raw if os.path.isabs(raw) else os.path.join(os.getcwd(), raw)
    cursor = "/"
    for part in path.split("/"):
        if not part:
            continue
        cursor = os.path.join(cursor, part)
        mode = os.lstat(cursor).st_mode
        if stat.S_ISLNK(mode):
            raise ValueError("path symlink")
    mode = os.lstat(cursor).st_mode
    if not (stat.S_ISDIR(mode) if directory else stat.S_ISREG(mode)):
        raise ValueError("path type")
    return Path(os.path.normpath(cursor))


def location(raw):
    own = guard(__file__, False)
    root = guard(raw if raw is not None else own.parent, True)
    for key in ("TMPDIR", "TEMP", "TMP"):
        if value := os.environ.get(key):
            if Path(os.path.abspath(value)).is_relative_to(root):
                raise ValueError("temp inside bundle")
            if guard(value, True).is_relative_to(root):
                raise ValueError("temp inside bundle")
    return root, guard(root.joinpath("MANUSCRIPT.md"), False)


def reject_float(token):
    raise ValueError("noninteger JSON token")


def encoded(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n"


def shapes():
    rows = []
    for a in range(3, 14):
        for b in range(a, 14 - a):
            for c in range(b, 14 - a - b):
                for r in range(a + b - 1, min(12 - c, a * b - c) + 1):
                    rows.append((a, b, c, r))
    return rows


def marked_jobs():
    return [(n, a, b) for n in range(5, 10) for a in (2, 3)
            for b in range(a, (n + 1 - a) // 2 + 1)]


def ranked_row(a):
    total, adjusted = run8(a)
    need((total, adjusted) == {3: (27179, 3259), 4: (27871, 5115)}[a], "rank eight census")
    return a, 4, 8, total - adjusted, adjusted


def small_squares(data):
    d, standard = mm(2, 2, 2)
    target, _ = carry(standard, op(d)[0])
    x, y, z = standard[0]
    e = next(i for i in units(d[0]) if i != x)
    split = [(e, y, z), (x ^ e, y, z), *standard[1:]]
    rows = [analyze(scheme, d, target) for scheme in (data["A2"], standard, split)]
    need(all(not r["fixed_pairing"] for r in rows), "small schemes lift")
    return rows


def target_bits():
    d = (2, 2, 2)
    col, derivatives = op(d)
    candidates = tuple(product(range(1, 4), repeat=3))
    checked = 0
    for x, y in combinations(candidates, 2):
        need(not red(col(*x) & col(*y), basis(derivatives(*x) + derivatives(*y))), "two cube")
        checked += 1
    return checked


def full(data):
    jobs = marked_jobs()
    output = dict(binary_endpoint=thin(), ternary_endpoint=witness3(), plane=plane3(), shapes=shapes())
    with mp.get_context("fork").Pool(10) as pool:
        tiny = pool.apply_async(dual222)
        marked = pool.map_async(worker, jobs[::-1])
        lower_rows = pool.map_async(earlier, list(TERNARY))
        output.update(
            rank_seven=rankseven(),
            small_schemes=small_squares(data),
            minimal={name: small_failure(name) for name in ("arbitrary", "matrix", "rectangular", "concise")},
            cube_pairs=target_bits(),
            square_obstructions={str(n): square_scheme(n, data) for n in (4, 5)},
            flip_components=flip_components(data),
        )
        reps, spanned, possible = tiny.get()
        output["universal"] = dict(representatives=reps, spanning=spanned, target_present=possible)
        counts = marked.get()[::-1]
        need(counts == [56, 408, 1498, 2172, 3956, 32016, 5568, 6632, 245118, 130040, 154189],
             "marked circuits")
        output["marked"] = [(*shape, count) for shape, count in zip(jobs, counts)]
        output["ternary_rows"] = [(*k, *row[2:]) for k, row in zip(TERNARY, lower_rows.get())]
    output["order_seven"] = run7()
    output["rank_eight"] = [ranked_row(a) for a in (3, 4)]
    return output


def piece(name, data):
    if name in ("arbitrary", "matrix", "rectangular", "concise"):
        return small_failure(name)
    if name in ("4", "5"):
        return square_scheme(int(name), data)
    if name == "flips":
        return flip_components(data)
    if name == "binary":
        return thin()
    if name == "ternary":
        return witness3()
    if name == "shapes":
        return shapes()
    if name == "marked":
        return worker(marked_jobs()[0])
    if name == "pairs":
        return earlier((3, 3, 6))
    if name == "cube":
        return target_bits()
    if name == "rank-seven":
        return rankseven()
    if name == "small":
        return small_squares(data)
    if name == "plane":
        return plane3()
    if name == "patterns":
        return sum(all(max(P[2 * i : 2 * i + 2]) for i in Q) for P in configs())
    if name == "moving":
        case = next(P for P in configs() if all(max(P[2 * i : 2 * i + 2]) for i in Q))
        return sum(check7(P) for P in (case, next(reversed([P for P in configs() if all(max(P[2 * i : 2 * i + 2]) for i in Q)]))))
    if name == "fixed":
        return onefixed()
    if name == "detector":
        return dual222(4000)
    if name == "rank-eight":
        # A rank-eight repeated-fiber class uses the very same filter and solver as the full census.
        a = 4
        p, y, bad = next((p, y, bad) for p, y, bad in prep3(a) if p == (3, 3, 1, 1))
        global R, wh, mode_dim
        mode_dim = a
        R = list(flags4(p, True))
        wh = planes(R)
        return runrow((y, bad))
    raise ValueError("unknown calculation")


def main():
    sys.set_int_max_str_digits(10000)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root")
    parser.add_argument("--piece")
    args = parser.parse_args()
    try:
        _, cert = location(args.root)
    except (OSError, ValueError):
        print("REJECT path")
        return 12
    raw_inputs = cert.read_text(encoding="utf-8").split("```json\n", 1)[1].split("```", 1)[0]
    inputs = json.loads(raw_inputs, parse_float=reject_float, parse_constant=reject_float)
    try:
        result = piece(args.piece, inputs) if args.piece else full(inputs)
    except ClaimError as issue:
        print(encoded({"rejected": str(issue)}), end="")
        return 42
    print(encoded(result), end="")
    return 0


if __name__ == "__main__":
    sys.exit(main())
