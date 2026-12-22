#!/usr/bin/env python3
"""Exact verifier for REPORT_POSDIFF_R2.md (standard library, exact integers only).

Method (label cone). If |D_+(S)| <= M, name the nonzero values 1..m with m = M - 1. One
coordinate of Z^d turns the labels into a vector v in Z_{>=0}^m, whatever |S| and d are.
A pattern is the matrix c[i][j] = label of (x_i - x_j)_+. For a fixed sign choice the v that
respect a pattern form a cone cut out by v >= 0, v_a = 0, v_c = v_a + v_b. The finite list V
contains every extreme ray of every such cone, so a pattern occurs in some dimension exactly
when the live vectors of V separate all labels. Patterns are grown one point at a time; every
n-point set contains an (n-1)-point set, so the growth misses nothing.

Any failed check raises RuntimeError.
"""
import hashlib
from itertools import combinations, compress, product
from math import gcd


def need(cond, msg):
    if not cond:
        raise RuntimeError("FAILED: " + msg)


def pos(x, y):
    return tuple(a - b if a > b else 0 for a, b in zip(x, y))


def dplus(S):
    return {pos(x, y) for x in S for y in S}


def pts(text):
    return [tuple(int(ch) for ch in w) for w in text.split()]


# ------------------------------------------------------------------ extreme rays
def primitive(r):
    g = 0
    for x in r:
        g = gcd(g, x)
    if g == 0:
        return None
    if next(x for x in r if x) < 0:
        g = -g
    return tuple(x // g for x in r)


def lead(r):
    return next(i for i, x in enumerate(r) if x)


def sorted_rays(k):
    """All primitive 0 < x_1 < ... < x_k fixed up to scale by k-1 independent
    relations x_c = x_a + x_b (a <= b < c)."""
    rows = []
    for c in range(k):
        for a in range(c):
            for b in range(a, c):
                r = [0] * k
                r[a] += 1
                r[b] += 1
                r[c] -= 1
                rows.append(primitive(r))
    level = {()}
    for _ in range(k - 1):
        new = set()
        for flat in level:
            for r in rows:
                for b in flat:
                    p = lead(b)
                    if r[p]:
                        r = tuple(x * b[p] - y * r[p] for x, y in zip(r, b))
                r = primitive(r)
                if r is None:
                    continue
                p = lead(r)
                grown = [r]
                for b in flat:
                    if b[p]:
                        b = primitive([x * r[p] - y * b[p] for x, y in zip(b, r)])
                    grown.append(b)
                # in the gaps g_i = x_i - x_(i-1) > 0 every relation needs both signs
                for b in grown:
                    t = 0
                    signs = 0
                    for x in reversed(b):
                        t += x
                        signs |= 1 if t > 0 else 2 if t < 0 else 0
                    if signs != 3:
                        break
                else:
                    new.add(tuple(sorted(grown)))
        level = new
    out = set()
    for flat in level:
        leads = {lead(b) for b in flat}
        free = [i for i in range(k) if i not in leads]
        need(len(free) == 1, "flat is not a line")
        f = free[0]
        scale = 1
        for b in flat:
            y = abs(b[lead(b)])
            scale = scale // gcd(scale, y) * y
        v = [0] * k
        v[f] = scale
        for b in flat:
            v[lead(b)] = -b[f] * scale // b[lead(b)]
        if v[0] > 0 and all(v[i] < v[i + 1] for i in range(k - 1)):
            out.add(primitive(v))
    return sorted(out)


def label_vectors(m, rays):
    """Columns (as bytes) of all vectors on labels 0..m whose distinct positive values are a ray."""
    cols = [bytearray() for _ in range(m + 1)]
    for k in range(1, m + 1):
        block = [bytes((0,) * len(rays[k]))] + [bytes(r[i] for r in rays[k]) for i in range(k)]
        for f in product(range(k + 1), repeat=m):
            if len(set(f) - {0}) == k:
                cols[0] += block[0]
                for i, x in enumerate(f):
                    cols[i + 1] += block[x]
    return [bytes(c) for c in cols]


# ------------------------------------------------------------------ patterns
def canon(n, c):
    """Canonical matrix under point permutations and label renaming."""
    cnt = [0] * (max(c) + 1)
    for x in c:
        cnt[x] += 1
    cnt[0] = 0
    inv = [0] * n
    for _ in range(3):
        raw = [(inv[i], tuple(sorted((inv[j], cnt[c[i * n + j]], cnt[c[j * n + i]])
                                     for j in range(n) if j != i))) for i in range(n)]
        names = {r: t for t, r in enumerate(sorted(set(raw)))}
        inv = [names[r] for r in raw]
    order = sorted(range(n), key=lambda i: inv[i])
    want = [inv[i] for i in order]
    layer = [((), ((0,) + (None,) * (len(cnt) - 1)), 1)]
    code = []
    for k in range(n):
        best = None
        nxt = []
        for seq, names, fresh in layer:
            for t in range(n):
                if inv[t] != want[k] or t in seq:
                    continue
                nm, fr, row = list(names), fresh, []
                for i in seq:
                    for x in (c[t * n + i], c[i * n + t]):
                        if nm[x] is None:
                            nm[x] = fr
                            fr += 1
                        row.append(nm[x])
                if best is None or row < best:
                    best = row
                    nxt = []
                if row == best:
                    nxt.append((seq + (t,), tuple(nm), fr))
        layer = nxt
        code += best
    out = [0] * (n * n)
    it = iter(code)
    for k in range(n):
        for i in range(k):
            out[k * n + i] = next(it)
            out[i * n + k] = next(it)
    return tuple(out)


def pattern_of(S):
    names = {(0,) * len(S[0]): 0}
    return canon(len(S), [names.setdefault(pos(x, y), len(names)) for x in S for y in S])


def extend(n, c, cols, m):
    """All realizable one-point extensions of pattern c, with their live columns."""
    size = len(cols[0])
    lo = int.from_bytes(b"\x7f" * size, "little")
    hi = int.from_bytes(b"\x80" * size, "little")
    v = [int.from_bytes(col, "little") for col in cols]
    nonzero = [(x + lo) & hi for x in v]
    add = [[x + y for y in v] for x in v]
    seps = [((v[a] ^ v[b]) + lo) & hi for a, b in combinations(range(m + 1), 2)]
    used = max(c)
    apart = {(a, b): hi & ~(nonzero[a] & nonzero[b])
             for a in range(m + 1) for b in range(m + 1) if a != b}
    pairs = list(apart)
    recent = [0]

    def separated(live):
        # try the pair that failed last first: this changes speed only
        if not live & seps[recent[0]]:
            return False
        for t, s in enumerate(seps):
            if not live & s:
                recent[0] = t
                return False
        return True

    found = []

    def grow(i, labels, live, top):
        if i == n:
            found.append((tuple(labels), live))
            return
        g, e = c[i], c[i * n]           # x_i - x_0 = v_e - v_g
        a, b = labels[0]                # x_p - x_0 = v_a - v_b
        left, right = add[a][g], add[b][e]
        for r, s in pairs:              # x_p - x_i = v_r - v_s
            t = max(top, r)
            if r > top + 1 or s > t + 1:
                continue
            sub = live & apart[r, s]
            if not sub:
                continue
            sub &= ~(((left + v[s]) ^ (right + v[r])) + lo)
            if separated(sub):
                grow(i + 1, labels + [(r, s)], sub, max(t, s))

    for r, s in pairs:
        t = max(used, r)
        if r <= used + 1 and s <= t + 1 and separated(apart[r, s]):
            grow(1, [(r, s)], apart[r, s], max(t, s))
    for labels, live in found:
        N = n + 1
        new = []
        for i in range(n):
            new += c[i * n:i * n + n]
            new.append(labels[i][1])
        new += [x for x, _ in labels] + [0]
        yield N, tuple(new), live


def classify(M, rays):
    """levels[n] = {canonical pattern: live columns} for n-point sets with at most M values."""
    m = M - 1
    cols = label_vectors(m, rays)
    print("M=%d: %d label vectors" % (M, len(cols[0])))
    levels = {1: {(0,): ((0,), cols)}}
    n = 1
    while levels[n]:
        new = {}
        for c, live_cols in levels[n].values():
            size = len(live_cols[0])
            for N, d, live in extend(n, c, live_cols, m):
                key = canon(N, d)
                if key not in new:
                    pick = live.to_bytes(size, "little")
                    new[key] = (d, [bytes(compress(x, pick)) for x in live_cols])
        n += 1
        levels[n] = new
        hist = {}
        for key in new:
            hist[max(key) + 1] = hist.get(max(key) + 1, 0) + 1
        print("  n=%d: %d patterns, by number of values: %s"
              % (n, len(new), ", ".join("%d:%d" % kv for kv in sorted(hist.items())) or "none"))
    return levels


# ------------------------------------------------------------------ driver
WITNESS = {
    7: "10 20 01 11 21 02 12",
    8: "30 11 20 21 12 31 02 01",
    9: "30 20 31 11 21 22 13 12 03",
    10: "22 02 13 31 12 21 03 30 20 11",
    11: "23 30 32 34 24 42 31 22 40 33 41",
}
UPPER = {7: 6, 8: 7, 9: 8, 10: 8, 11: 9}


def anatomy(S):
    """(number of nonzero differences >= 0, values that come only from incomparable pairs)."""
    zero = (0,) * len(S[0])
    diffs = {tuple(a - b for a, b in zip(x, y)) for x in S for y in S}
    comparable = {d for d in diffs if d != zero and min(d) >= 0}
    return len(comparable), len(dplus(S) - comparable - {zero})


def band(L):
    """Three middle antidiagonals of the square [0, L]^2."""
    return [(a, b) for a in range(L + 1) for b in range(L + 1) if abs(a + b - L) <= 1]


def main():
    rays = {k: sorted_rays(k) for k in range(1, 7)}
    print("sorted rays by support:", [len(rays[k]) for k in rays])
    # extend() adds three entries in a 7-bit lane
    need(3 * max(max(r) for k in rays for r in rays[k]) < 128, "byte lanes too small")

    six = classify(6, rays)
    seven = classify(7, rays)
    need(sorted(six) == list(range(1, 9)) and not six[8], "8 points with 6 values")
    need(sorted(seven) == list(range(1, 10)) and not seven[9], "9 points with 7 values")
    for n in six:
        small = {key for key in seven[n] if max(key) + 1 <= 6}
        need(set(six[n]) == small, "the two classifications disagree")
    digest = hashlib.sha256(repr([sorted(seven[n]) for n in sorted(seven)]).encode()).hexdigest()
    print("classification digest:", digest)
    lower = {n: min(max(key) + 1 for key in seven[n]) for n in range(1, 9)}
    lower[9] = lower[10] = 8            # no 9-point pattern has 7 values; h is nondecreasing

    sets = {n: [(i,) for i in range(n)] for n in range(1, 7)}
    sets.update({n: pts(WITNESS[n]) for n in WITNESS})
    for n in sorted(sets):
        S = sets[n]
        M = len(dplus(S))
        c, g = anatomy(S)
        need(len(set(S)) == n and M == UPPER.get(n, n), "witness")
        need(M == 1 + c + g, "value count identity")
        if n <= 10:
            need(lower[n] == M, "bounds do not meet")
            print("h(%d) = %d   witness: %d comparable + %d incomparable-only + zero" % (n, M, c, g))
        else:
            print("h(%d) <= %d  (upper bound only in this script)" % (n, M))

    need(set(seven[7]) >= set(six[7]) == {pattern_of(sets[7])}, "7-point minimizer pattern")
    need(len(seven[8]) == 3 and pattern_of(sets[8]) in seven[8], "8-point minimizer patterns")
    print("minimizer patterns: n=7: 1, n=8: 3")

    for L in range(2, 13):
        S = band(L)
        need(len(S) == 3 * L + 1 and len(dplus(S)) == 2 * L + 2, "three-layer band")
    need(pattern_of(band(2)) == pattern_of(sets[7]), "band L=2 is the 7-point minimizer")
    need(set(band(3)) == set(sets[10]), "band L=3 is the 10-point witness")
    print("three-layer band: 3L+1 points, 2L+2 values, checked for L = 2..12")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
