#!/usr/bin/env python3
"""Exact verifier: every graph on N vertices with odd girth >= 11 has D_2(G) <= F0 * N^2.

The bound F0 is read from five_colour_odd_girth_11_certificate.json (target 1/121).
Four-point lift; pair colours 0..4 (five colours); vertices carry the
side of a minimum cut, modulo the global swap. Only int and Fraction are used. No float, no assert.
Any failed check raises RuntimeError. The soundness lemma is stated in the docstring above.

For a four-point pattern h let phi_F(h) be the sum over its 24 orderings (p0,p1,x,y) of
  sum_j lam_j (P[cut j puts x, y on one side | roots]*[xy edge] - F)      cut rows,   lam_j >= 0
  + g_type ([xy monochromatic edge]/2 - F)                            minimum-cut equalities
  + h_key  ([p0 y monochromatic edge] - 2F)                           stationarity equalities
  + Q_type[flag x, flag y] + Q_0[flag(p0 p1), flag(x y)]              squares,    Q >= 0
At F = max_w D_2 / N^2 the expectation of phi_F is >= 0. The verifier checks phi_{F0} <= 0 and
phi_{1/4} < 0 for every pattern; phi is affine in F, so phi_F < 0 on (F0, 1/4], a contradiction.
"""
import copy
import hashlib
import itertools
import json
import os
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
CERT = os.path.join(HERE, "five_colour_odd_girth_11_certificate.json")
NCOL = 5
GIRTH = 11
PERMS = list(itertools.permutations(range(4)))
PAIRS = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]


def need(ok, msg):
    if not ok:
        raise RuntimeError("FAILED: " + msg)


def is_int(x):
    return type(x) is int


def rules():
    """Forbidden colour triples, derived from walks. Colour i in 1..4: shortest positive-length walk
    has length i. Colour 0: no such walk of length <= 4."""
    bad = set()
    for a, b, c in itertools.product(range(NCOL), repeat=3):
        if b and c:
            w = b + c
            if a == 0:
                hit = w < NCOL                              # a walk of length <= 4 exists
            else:
                hit = ((a + w) % 2 == 1 and a + w < GIRTH) or w < a   # short odd closed walk / minimality
            if hit:
                bad.add(tuple(sorted((a, b, c))))
    return bad


def patterns(bad):
    """Orbits of labelled, coloured four-point patterns under S_4 and the global label swap."""
    seen = set()
    reps = []
    for col in itertools.product(range(NCOL), repeat=6):
        a = [[0] * 4 for _ in range(4)]
        for (i, j), c in zip(PAIRS, col):
            a[i][j] = a[j][i] = c
        if any(tuple(sorted((a[i][j], a[i][k], a[j][k]))) in bad for i, j, k in itertools.combinations(range(4), 3)):
            continue
        for lab in itertools.product((0, 1), repeat=3):
            l = (0,) + lab
            if (l, col) in seen:
                continue
            reps.append((l, a))
            for p in PERMS:
                seen.add((tuple(l[i] ^ l[p[0]] for i in p), tuple(a[p[i]][p[j]] for i, j in PAIRS)))
    return reps


def point_flags(c01, bad):
    return [(l, u, v) for l in (0, 1) for u in range(NCOL) for v in range(NCOL)
            if tuple(sorted((c01, u, v))) not in bad]


def pair_flags():
    return [(a, b, c) for a, b in ((0, 0), (0, 1), (1, 1)) for c in range(NCOL)]


def pos_def(M, name):
    """All leading minors positive, by fraction-free elimination (equivalently LDL^T with D > 0)."""
    n = len(M)
    A = [list(r) for r in M]
    for i in range(n):
        need(len(A[i]) == n and all(is_int(x) for x in A[i]), name + " integer square")
        for j in range(i):
            need(A[i][j] == A[j][i], name + " symmetric")
    prev = 1
    for k in range(n):
        need(A[k][k] > 0, name + " pivot %d positive" % (k + 1))
        for i in range(k + 1, n):
            for j in range(i, n):
                q, r = divmod(A[i][j] * A[k][k] - A[k][i] * A[k][j], prev)
                need(r == 0, name + " exact division")
                A[i][j] = q
        prev = A[k][k]
    return n


def tables(c, bad, psd=True):
    """Structural validation, PSD checks, and lookup tables. All numbers are integers over c['den']."""
    need(c["colours"] == NCOL and c["points"] == 4 and c["odd_girth"] == GIRTH, "header")
    need(is_int(c["den"]) and c["den"] > 0, "denominator")
    types = [(l, u) for l in (0, 1) for u in range(NCOL)]
    fl = {t: {f: i for i, f in enumerate(point_flags(t[1], bad))} for t in types}
    fl0 = {f: i for i, f in enumerate(pair_flags())}
    size = {t: len(fl[t]) for t in types}
    size["pair"] = len(fl0)
    T = {t: {"Q": None, "lam": 0, "G": [[0] * size[t] for _ in range(size[t])], "g": 0} for t in types}
    Q0 = None
    dims = []
    pivots = 0
    seen = set()
    for blk in c["blocks"]:
        t = "pair" if blk["type"] == "pair" else tuple(blk["type"])
        need(t in size and t not in seen, "block type")
        seen.add(t)
        R, P = blk["R"], blk["P"]
        m, r = size[t], len(P)
        need(len(R) == m and all(len(x) == r and all(is_int(y) for y in x) for x in R), "R shape")
        P = [[P[max(i, j)][min(i, j)] for j in range(r)] for i in range(r)]
        if psd:
            pivots += pos_def(P, "block %s" % (t,))
        dims.append((m, r))
        RP = [[sum(x * P[i][k] for i, x in enumerate(row) if x) for k in range(r)] for row in R]
        M = [[sum(x * u for x, u in zip(row, ru) if x) for row in R] for ru in RP]
        if t == "pair":
            Q0 = M
        else:
            T[t]["Q"] = M
    need(len(seen) == len(size), "all blocks present")
    rows = set()
    for v, t, s in c["cuts"]:
        t = tuple(t)
        need(t in T and is_int(v) and v > 0, "cut multiplier positive")
        need(len(s) == size[t] and all(is_int(x) and x in (0, 1, 2) for x in s), "cut states")
        need((t, tuple(s)) not in rows, "repeated cut")
        rows.add((t, tuple(s)))
        T[t]["lam"] += v
        G = T[t]["G"]
        for i, x in enumerate(s):
            for j, y in enumerate(s):
                G[i][j] += v * (x * y + (2 - x) * (2 - y))       # 8 * (1/2) * P[same side]
    need(len(rows) > 0, "at least one cut")
    for t, v in c["mincut"]:
        need(tuple(t) in T and is_int(v), "min-cut multiplier")
        T[tuple(t)]["g"] += v
    H = {}
    for k, v in c["stationarity"]:
        k = tuple(k)
        need(len(k) == 3 and k == max(k, (k[1], k[0], k[2])) and k not in H and is_int(v), "stationarity key")
        H[k] = v
    return {"T": T, "fl": fl, "Q0": Q0, "fl0": fl0, "H": H, "dims": dims, "pivots": pivots, "cuts": len(rows)}


def phi(tb, l, a):
    """(A, B) with 8 * den * phi_F = A - F * B, summed over the 24 orderings."""
    A = B = 0
    for p0, p1, x, y in PERMS:
        t = (l[p0] ^ l[p1], a[p0][p1])
        r = tb["T"][t]
        f = tb["fl"][t]
        i = f[(l[x] ^ l[p0], a[p0][x], a[p1][x])]
        j = f[(l[y] ^ l[p0], a[p0][y], a[p1][y])]
        A += 8 * r["Q"][i][j]
        if a[x][y] == 1:
            A += r["G"][i][j]
            if l[x] == l[y]:
                A += 4 * r["g"]
        B += 8 * (r["lam"] + r["g"])
        for s in (0, 1):                                       # both global label orientations
            u = tuple(sorted((l[p0] ^ s, l[p1] ^ s))) + (a[p0][p1],)
            v = tuple(sorted((l[x] ^ s, l[y] ^ s))) + (a[x][y],)
            A += 8 * tb["Q0"][tb["fl0"][u]][tb["fl0"][v]]
        k = (a[p0][p1], a[p0][x], a[p1][x])
        h = tb["H"].get(max(k, (k[1], k[0], k[2])), 0)
        if a[p0][y] == 1 and l[p0] == l[y]:
            A += 8 * h
        B += 16 * h
    return A, B


def canon(l, a):
    return max((tuple(l[i] ^ l[p[0]] for i in p), tuple(a[p[i]][p[j]] for i, j in PAIRS)) for p in PERMS)


def cycle_patterns():
    """Patterns with positive density in the balanced C_11 blow-up with a minimum cut. The minimum cuts
    have one monochromatic class pair {s-1, s}; the class s may be split arbitrarily between the sides."""
    f = [2, 1, 2, 3, 4, 0, 0, 4, 3, 2, 1]
    raw = set()
    for v in itertools.product(range(11), repeat=3):
        v = (0,) + v
        col = tuple(f[(v[i] - v[j]) % 11] for i, j in PAIRS)
        for s in range(11):
            for bits in itertools.product((0, 1), repeat=4):
                l = [((x - s) % 11) % 2 ^ (b if x == s else 0) for x, b in zip(v, bits)]
                raw.add((tuple(x ^ l[0] for x in l), col))
    out = set()
    for l, col in raw:
        a = [[0] * 4 for _ in range(4)]
        for (i, j), c in zip(PAIRS, col):
            a[i][j] = a[j][i] = c
        out.add(canon(l, a))
    return out


def verify(c, psd=True):
    bad = rules()
    tb = tables(c, bad, psd)
    F0 = Fraction(c["bound"])
    need(0 < F0 < Fraction(1, 4), "bound range")
    reps = patterns(bad)
    need(len(reps) == 1359, "1359 pattern orbits")
    cyc = cycle_patterns()
    zero = set()
    worst = None
    for l, a in reps:
        A, B = phi(tb, l, a)
        s0 = F0.denominator * A - F0.numerator * B
        need(s0 <= 0, "slack >= 0 at F0")
        need(4 * A - B < 0, "strict slack at F = 1/4")
        if s0 == 0:
            zero.add(canon(l, a))
        else:
            worst = s0 if worst is None else max(worst, s0)
    if F0 == Fraction(1, 121):
        need(cyc <= zero, "C_11 patterns are tight")
    need(F0 >= Fraction(1, 121), "bound does not contradict the C_11 blow-up")
    return tb, len(reps), len(zero), len(cyc), F0


def c11_exact():
    """D_2(C_11) = 1 by exhaustion."""
    best = 11
    for x in range(1 << 10):
        best = min(best, sum(1 for i in range(11) if (x >> i) & 1 == (x >> ((i + 1) % 11)) & 1))
    need(best == 1, "D_2(C_11) = 1")


def tampers(c):
    """Each corrupted certificate must be rejected with RuntimeError."""
    def t1(d): d["blocks"][0]["P"][0][0] = -d["blocks"][0]["P"][0][0]
    def t2(d): d["blocks"][3]["P"][2][1] += 10 * d["den"]
    def t3(d): d["cuts"][0][0] = -d["cuts"][0][0]
    def t4(d): d["cuts"][0][0] += 1
    def t5(d): d["bound"] = "1/122"
    def t6(d): d["mincut"][0][1] += 1
    def t7(d): d["stationarity"][0][1] += d["den"]
    def t8(d): d["blocks"].pop()
    def t9(d): d["cuts"][0][2][0] = 3
    def t10(d):                                                # break one kernel vector of the C_11 face
        R = d["blocks"][0]["R"]
        j = next(j for j in range(len(R[0])) if sum(1 for r in R if r[j]) > 1)
        next(r for r in R if r[j])[j] += 1
    n = 0
    for t in (t1, t2, t3, t4, t5, t6, t7, t8, t9, t10):
        d = copy.deepcopy(c)
        t(d)
        try:
            verify(d)
        except RuntimeError:
            n += 1
            continue
        raise RuntimeError("FAILED: tamper %s accepted" % t.__name__)
    return n


def main():
    with open(CERT, "rb") as fh:
        raw = fh.read()
    c = json.loads(raw)
    tb, orbits, tight, cyc, F0 = verify(c)
    c11_exact()
    print("certificate sha256", hashlib.sha256(raw).hexdigest())
    print("forbidden colour triples", len(rules()))
    print("pattern orbits", orbits, "all slacks >= 0 at F0 and > 0 at F = 1/4")
    print("blocks (size, rank)", tb["dims"], "positive pivots", tb["pivots"])
    print("cut rows", tb["cuts"], "min-cut rows", len(c["mincut"]), "stationarity rows", len(c["stationarity"]))
    print("tight orbits", tight, "| C_11 orbits", cyc, "| D_2(C_11) = 1")
    print("tamper tests rejected", tampers(c))
    print("VERIFIED: odd girth >= 11 implies D_2(G) <= N^2 *", F0)
    return 0


if __name__ == "__main__":
    sys.exit(main())
