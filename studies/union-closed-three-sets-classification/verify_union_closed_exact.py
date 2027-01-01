#!/usr/bin/env python3
"""Verifier for the union-closed 3-set classification. Run from this directory:
    python3 -I -B verify_union_closed_exact.py
int / Fraction only. Nothing found by the engine is trusted:
fibre_pricing.py only PROPOSES proof trees and separating weights; every tree is replayed here by
an independent checker that knows only the definition of a fibre. Run with -I -B, -I -O -B, -I -B -W error.
"""
from fractions import Fraction as Fr
from itertools import permutations, product, combinations
import multiprocessing, os, sys, types

HERE = os.path.dirname(os.path.abspath(__file__))
def load_engine():
    m = types.ModuleType("fibre_pricing"); m.__file__ = "fibre_pricing.py"
    with open(os.path.join(HERE, "fibre_pricing.py"), encoding="utf-8") as f: src = f.read()
    exec(compile(src, "fibre_pricing.py", "exec"), m.__dict__)
    return m
E = load_engine()
CHECKS = 0
def need(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond: raise RuntimeError("CHECK FAILED: " + msg)

HALF = Fr(1, 2)
# system, integer weights, constant c (every fibre has sum w_i f_i >= c|G|), value c/|w|,
# members per period, period as (fibre mask, copies of each automorphic image)
TABLE = [
 ("123", [1, 1, 1], Fr(4, 3), "4/9", 9, [("0x83", 1)]),
 ("123,124", [31, 31, 24, 24], 54, "27/55", 55, [('0x88ff', 1), ('0x9991', 5)]),
 ("123,145", [41, 25, 25, 25, 25], 69, "23/47", 47, [('0x83838383', 1), ('0xffd5d5d5', 1)]),
 ("123,124,134", [6, 4, 4, 4], 9, "1/2", 16, [('0xffff', 1)]),
 ("123,124,125", [3, 3, 2, 2, 2], 6, "1/2", 32, [('0xffffffff', 1)]),
 ("123,124,345", [6, 6, 6, 6, 2], 13, "1/2", 32, [('0xffffffff', 1)]),
 ("123,124,235", [5, 6, 5, 2, 2], 10, "1/2", 32, [('0xffffffff', 1)]),
 ("123,124,156", [65, 55, 40, 40, 24, 24], 124, "1/2", 64, [('0xffffffffffffffff', 1)]),
 ("123,124,456", [111, 111, 74, 127, 68, 68], 278, "278/559", 2236, [('0x8f00000000008f8f', 20), ('0x9991999199919991', 42), ('0xff0000000000ffff', 1), ('0xffff88ff88ff88ff', 16)]),
 ("123,345,256", [4, 6, 6, 4, 6, 4], 15, "1/2", 64, [('0xffffffffffffffff', 1)]),
 ("123,456,367", [102, 102, 195, 102, 102, 195, 140], 466, "233/469", 7504, [('0x91000091000000919100009100000091', 64), ('0xf0f0f0f000000000ffffffffffffffff', 15), ('0xfff0f0f0ffffffffff000000ffffffff', 28)]),
 ("123,145,167", [2, 1, 1, 1, 1, 1, 1], 4, "1/2", 128, [('0xffffffffffffffffffffffffffffffff', 1)]),
 ("123,234,156,456", [4, 3, 3, 4, 3, 3], 10, "1/2", 64, [('0xffffffffffffffff', 1)]),
 ("123,234,456,167", [4, 4, 4, 4, 2, 2, 2], 11, "1/2", 128, [('0xffffffffffffffffffffffffffffffff', 1)]),
 ("123,234,456,567", [2, 3, 3, 4, 3, 3, 2], 10, "1/2", 128, [('0xffffffffffffffffffffffffffffffff', 1)]),
 ("123,234,456,178", [2, 2, 2, 2, 1, 1, 1, 1], 6, "1/2", 256, [('0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff', 1)]),
 ("123,456,367,258", [2, 3, 3, 2, 3, 3, 2, 2], 10, "1/2", 256, [('0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff', 1)]),
 ("123,456,369,789", [1, 1, 2, 1, 1, 2, 1, 1, 2], 6, "1/2", 512, [('0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff', 1)]),
 ("123,234,456,678", [420, 630, 630, 819, 502, 672, 336, 336], 2171, "2171/4345", 2798180, [('0xc383c383000000000000000000000000c383c383c383c383c383c383c383c383', 3036), ('0xc383c383c383c383c383c383c383c383c383c383c383c383c383c383c383c383', 5865), ('0xd5d5d5d5d5d5d5d5d5000000d5d5d5d5d5000000d5d5d5d5d5000000d5d5d5d5', 2268), ('0xff00ffff0000ffffff00ffff0000ffffff00ffff0000ffffff00ffff0000ffff', 1932), ('0xffffc0ffc0ffc0ffffffc0ffc0ffc0ffffffc0ffc0ffc0ffffffc0ffc0ffc0ff', 4186), ('0xffffffffffffffffff000000ffffffffff000000ffffffffff000000ffffffff', 2044)]),
 ("123,456,678,389", [164, 164, 328, 164, 164, 328, 244, 389, 244], 1093, "1093/2189", 3222208, [('0xb3b3b3b3b3b3b3b3b3000000b3b3b3b3b3000000b3b3b3b3b3000000b3b3b3b3b3b3b3b3b3b3b3b3b3000000b3b3b3b3b3000000b3b3b3b3b3000000b3b3b3b3', 1152), ('0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff', 1173), ('0xfffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffffffffffffffffffffffffff000000000000000000000000ffffffffffffffffffffffffffffffff', 2484), ('0xffffffffffffffffff000000ffffffffff000000ffffffffff000000ffffffffffffffffffffffffff000000ffffffffff000000ffffffffff000000ffffffff', 676)]),
]

def sets(text): return [sum(1 << int(ch) - 1 for ch in s) for s in text.split(",")]
def ground(L):
    u = 0
    for l in L: u |= l
    return u
def members(M):
    out = []; a = 0
    while M:
        t = (M & -M).bit_length() - 1; a += t; out.append(a); M >>= t + 1; a += 1
    return out
def popfreq(M, n): return [sum(a >> i & 1 for a in members(M)) for i in range(n)]
def closure(gens):
    s = set(gens)
    while True:
        new = {a | b for a in s for b in s} - s
        if not new: return s
        s |= new
def mask(s): return sum(1 << a for a in s)
def fibre(M, L, n):
    ms = members(M); s = set(ms)
    return bool(ms) and ms[-1] < 1 << n and all(a | b in s for a in ms for b in ms) and all(a | l in s for a in ms for l in L)
def autos(L, n):
    S = set(L); out = []
    for p in permutations(range(n)):
        ok = True
        for l in L:
            if sum(1 << p[i] for i in range(n) if l >> i & 1) not in S: ok = False; break
        if ok: out.append([sum(1 << p[i] for i in range(n) if a >> i & 1) for a in range(1 << n)])
    return out
def image(s, M): return mask(s[a] for a in members(M))

class Join:
    """{g | x : g in M} for families coded as bitmasks."""
    def __init__(self, n):
        self.lo = [mask(a for a in range(1 << n) if not a >> i & 1) for i in range(n)]; self.n = n
    def __call__(self, M, x):
        for i in range(self.n):
            if x >> i & 1:
                low = M & self.lo[i]; M = (M ^ low) | low << (1 << i)
        return M

def replay(L, n, w, c, tree, autom, collect=False):
    """Check a proof tree. Conclusion: every fibre has sum_{A in G}(w(A) - c) >= 0; with collect, also
    returns all fibres of value 0. I = sets known in G, X = sets known not in G."""
    J = Join(n); N = 1 << n; c = Fr(c); d = c.denominator
    val = [(sum(w[i] for i in range(n) if a >> i & 1) - c) * d for a in range(N)]
    need(all(v.denominator == 1 for v in val), "integral values"); val = [int(v) for v in val]
    need(all(val[s[a]] == val[a] for s in autom for a in (1 << i for i in range(n))), "weights invariant")
    need(ground(L) == N - 1, "L covers the base")
    K0 = mask(closure(list(L) + [0])); everything = (1 << N) - 1
    zero = set(); stack = [(tree, 1 << (N - 1), 0, autom)]; nodes = 0
    while stack:
        t, I, X, H = stack.pop(); nodes += 1
        K = I | K0                                        # A in G implies A|g in G for g in K
        if t[0] == 0:
            co = val[:]
            for P, B, q in t[1]:
                need(type(q) is int and q >= 0 and J(K, P) >> B & 1, "implication")
                co[P] += q; co[B] -= q                    # adds q(x_P - x_B) <= 0
            low = sum(co[a] for a in members(I)) + sum(min(co[a], 0) for a in members(everything & ~I & ~X))
            need(low >= (1 if collect else 0), "leaf bound")
        elif t[0] == 2:
            need(collect and t[1] == I and I & X == 0, "leaf fibre")
            need(all(J(K, a) & X for a in members(everything & ~I & ~X)), "everything else excluded")
            s = sum(val[a] for a in members(I)); need(s >= 0, "leaf fibre value")
            if s == 0:
                need(fibre(I, L, n), "tight fibre"); zero |= {image(s, I) for s in autom}
        else:
            need(t[0] == 1 and len(t) == 4, "node kind"); A = t[1]
            need(not (I | X) >> A & 1, "undecided set")
            orb = mask({s[A] for s in H})                 # no A of the orbit in G, or w.l.o.g. this one
            stack.append((t[3], I, X | orb, H))
            stack.append((t[2], I | J(K, A), X, [s for s in H if s[A] == A]))
    return nodes, sorted(zero)

def naive(L, n, w, c):
    """Every fibre, by plain recursion. (count, minimum, tight fibres)"""
    N = 1 << n; val = [sum(w[i] for i in range(n) if a >> i & 1) - c for a in range(N)]
    st = [0, None]; tight = []
    def rec(m, G, mem, s):
        if m < 0:
            if G:
                st[0] += 1
                if st[1] is None or s < st[1]: st[1] = s
                if s == 0: tight.append(G)
            return
        rec(m - 1, G, mem, s)
        for g in mem:
            if not G >> (m | g) & 1: return
        for l in L:
            if m | l != m and not G >> (m | l) & 1: return
        rec(m - 1, G | 1 << m, mem + [m], s + val[m])
    rec(N - 1, 0, [], 0)
    return st[0], st[1], sorted(tight)

def closed_by_fibres(fam, n):
    """Union-closure of {exterior trace: fibre mask}, checked on every pair of exterior traces."""
    J = Join(n); memo = {}
    ex = list(fam)
    for e in ex:
        a = fam[e]
        for f in ex:
            g = fam.get(e | f)
            if g is None: return False
            k = (a, fam[f], g)
            if k not in memo: memo[k] = all(J(k[1], x) & ~g == 0 for x in members(a))
            if not memo[k]: return False
    return True

def family(L, n, per, m):
    seq = [G for G, k in per for _ in range(k)] * m; q = len(seq); U = (1 << q) - 1
    fam = {U ^ 1 << j: G for j, G in enumerate(seq)}
    fam[U] = (1 << (1 << n)) - 1; fam[0] = mask(closure(list(L) + [0]))
    return fam

def expand(rows, autom):
    out = []
    for h, k in rows: out += [(M, k) for M in sorted({image(s, int(h, 16)) for s in autom})]
    return out

def check_dual(L, n, w, v, tot, per):
    need(sum(M.bit_count() * k for M, k in per) == tot, "period size")
    need(all(fibre(M, L, n) for M, _ in per), "period fibres")
    fr = [0] * n
    for M, k in per: fr = [a + k * b for a, b in zip(fr, popfreq(M, n))]
    need(all(Fr(f, tot) == v for f in fr), "period balanced")

def check_system(row, sym=True):
    name, w, c, value, tot, rows = row; L = sets(name); n = ground(L).bit_length(); v = Fr(value)
    need(min(w) > 0 and Fr(c) / sum(w) == v, "value")
    autom = autos(L, n); per = expand(rows, autom)
    check_dual(L, n, w, v, tot, per)                       # upper bound: no constant above v
    O = E.Oracle(L, n)
    nodes, _ = replay(L, n, w, c, O.certificate(w, c, sym=sym), autom if sym else autom[:1])
    msg = "%-16s n=%d v=%-10s c=%s w=%s tree=%d" % (name, n, v, c, w, nodes)
    if n <= 5:
        k, mn, tn = naive(L, n, w, c); need(mn == 0, "naive minimum"); msg += " all_fibres=%d" % k
    if v == HALF:
        return msg + " EQUALS 1/2 (full cube attains it)"
    # sharp families: symbolic for all m, explicit where small
    bot = mask(closure(list(L) + [0])); J = Join(n)
    need(sum(k for _, k in per) >= 2, "two exterior points")
    need(all(J(M, b) & ~M == 0 for M, _ in per for b in members(bot)), "bottom fibre acts")
    ex = 2 ** (n - 1) + max(popfreq(bot, n)); add = 2 ** n + bot.bit_count(); top = v * tot
    need(top.denominator == 1 and Fr(ex, add) > v, "families approach from above")
    msg += " F_m=(%dm+%d)/(%dm+%d)" % (top, ex, tot, add)
    done = 0
    for m in (1, 2, 3):
        if tot * m > 16000: break
        fam = family(L, n, per, m); need(closed_by_fibres(fam, n), "F_m union-closed"); done = m
        need(all(fam[0] >> l & 1 for l in L), "L in F_m")
        need(sum(M.bit_count() for M in fam.values()) == tot * m + add, "F_m size")
        fr = [0] * n
        for M in fam.values(): fr = [a + b for a, b in zip(fr, popfreq(M, n))]
        need(max(fr) == top * m + ex, "F_m frequency")
    # strictness
    _, tight = replay(L, n, w, c, O.certificate(w, c, collect=True, sym=True), autom, collect=True)
    if n <= 5: need(tight == tn, "tight face equals naive tight face")
    need(all(M & 1 for M in tight), "tight fibres contain the empty set")
    for M in tight:
        sub = [G for G in tight if G & ~M == 0]
        u = E.game([[Fr(f, G.bit_count()) for f in popfreq(G, n)] for G in sub])[1]
        need(min(u) >= 0 and sum(u) == 1, "separating weights")
        need(all(sum(a * b for a, b in zip(u, popfreq(G, n))) > v * G.bit_count() for G in sub), "equality impossible")
    return msg + " explicit_m<=%d tight=%d STRICT" % (done, len(tight))

def types_of(k):
    """Systems of k distinct 3-sets up to isomorphism, as canonical Venn region counts."""
    regs = list(range(1, 1 << k)); found = set()
    perms = [[sum(1 << p[i] for i in range(k) if r >> i & 1) for r in range(1 << k)] for p in permutations(range(k))]
    def rec(j, left, cur):
        if j < 0:
            if any(left): return
            for a, b in combinations(range(k), 2):
                if all((r >> a & 1) == (r >> b & 1) for r in cur): return
            found.add(min(tuple(sorted(p[r] for r in cur)) for p in perms)); return
        r = regs[j]; idx = [i for i in range(k) if r >> i & 1]
        for q in range(min(left[i] for i in idx) + 1):
            rec(j - 1, [x - q if i in idx else x for i, x in enumerate(left)], cur + [r] * q)
    rec(len(regs) - 1, [3] * k, [])
    return found
def typ(L):
    k = len(L); cols = [sum(1 << j for j in range(k) if L[j] >> i & 1) for i in range(ground(L).bit_length())]
    cols = [x for x in cols if x]
    return min(tuple(sorted(sum(1 << p[j] for j in range(k) if x >> j & 1) for x in cols)) for p in permutations(range(k)))
def subsystem(t, keep):
    cols = [sum(1 << j for j, i in enumerate(keep) if x >> i & 1) for x in t]
    L = [mask(i for i, x in enumerate(cols) if x >> j & 1) for j in range(len(keep))]
    return typ(L)
def components(t, k):
    comp = [{i} for i in range(k)]
    for x in t:
        hit = [s for s in comp if any(x >> i & 1 for i in s)]
        comp = [s for s in comp if s not in hit] + [set().union(*hit)]
    return comp

def classification():
    known = {(r[0].count(",") + 1, typ(sets(r[0]))): Fr(r[3]) for r in TABLE}; out = []
    for k in (1, 2, 3, 4):
        T = types_of(k); val = {}; how = {"solved": 0, "disjoint": 0, "contains a 1/2 subsystem": 0}
        for t in T:
            cs = components(t, k)
            if (k, t) in known: val[t] = known[k, t]; how["solved"] += 1; continue
            if len(cs) > 1:
                val[t] = max(known[len(s), subsystem(t, sorted(s))] for s in cs); how["disjoint"] += 1; continue
            sub = [known.get((k - 1, subsystem(t, [i for i in range(k) if i != j]))) for j in range(k)]
            need(HALF in sub, "every system classified"); val[t] = HALF; how["contains a 1/2 subsystem"] += 1
        for t in T: known[k, t] = val[t]
        out.append("k=%d: %d types, %s; value 1/2: %d; below: %s" % (k, len(T), how, sum(x == HALF for x in val.values()),
                   " ".join(str(x) for x in sorted(x for x in val.values() if x < HALF))))
        need(k < 3 or sum(how.values()) == len(T) == {3: 12, 4: 66}[k], "type count")
    return "\n".join(out)

def disjoint_check(names):
    """Product fibres show v*(L1 + L2) = max(v*(L1), v*(L2)); direct pricing agrees."""
    a, b = names; R = {r[0]: r for r in TABLE}; ra, rb = R[a], R[b]
    La, Lb = sets(a), sets(b); na = ground(La).bit_length(); nb = ground(Lb).bit_length(); n = na + nb
    L = La + [l << na for l in Lb]; v = max(Fr(ra[3]), Fr(rb[3]))
    pa, pb = expand(ra[5], autos(La, na)), expand(rb[5], autos(Lb, nb)); tot = 0; fr = [0] * n
    for M, k in pa:
        for Q, h in pb:
            G = mask(x | y << na for x in members(M) for y in members(Q))
            need(fibre(G, L, n), "product fibre"); tot += k * h * G.bit_count()
            fr = [s + k * h * f for s, f in zip(fr, popfreq(G, n))]
    need(max(fr) == v * tot, "product balanced"); r = E.solve_lp(L, n); need(r["v"] == v, "direct pricing agrees")
    return "disjoint %s + %s: %s (product fibres and direct pricing on %d points)" % (a, b, v, n)

def controls():
    out = []
    for name, value, w, c, full in (("123,124", Fr(27, 55), [31, 31, 24, 24], 54, 2216), ("123,145", Fr(23, 47), [41, 25, 25, 25, 25], 69, 808154)):
        L = sets(name); n = ground(L).bit_length(); r = E.solve_lp(L, n); need(r["v"] == value, "control value")
        out.append("control %s: %s, priced fibres %d of %d, search nodes %d (final proof %d), rounds %d"
                   % (name, r["v"], r["generated"], full, r["nodes"], r["final_nodes"], r["rounds"]))
        bad = value + Fr(1, 10000); mn, G = E.Oracle(L, n).solve(w, bad * sum(w))
        need(mn < 0 and fibre(G, L, n), "raised target rejected by a fibre")
        gap = sum(a * b for a, b in zip(w, popfreq(G, n))) - bad * sum(w) * G.bit_count(); need(gap < 0, "violation")
        row = next(x for x in TABLE if x[0] == name); per = expand(row[5], autos(L, n)); m = 1
        bot = closure(L + [0]); ex = 2 ** (n - 1) + max(popfreq(mask(bot), n)); add = 2 ** n + len(bot)
        while Fr(value * row[4] * m + ex) >= bad * (row[4] * m + add): m += 1
        fam = family(L, n, per, m); need(closed_by_fibres(fam, n), "counterexample closed")
        size = sum(M.bit_count() for M in fam.values()); fr = [sum(x) for x in zip(*(popfreq(M, n) for M in fam.values()))]
        need(all(l in members(fam[0]) for l in L) and max(fr) < bad * size, "counterexample beats raised target")
        out.append("  target %s + 1/10000 rejected: fibre %s, violation %s; explicit union-closed family F_%d: max frequency %d/%d"
                   % (value, hex(G), gap, m, max(fr), size))
    return "\n".join(out)

def tampers():
    T = {r[0]: r for r in TABLE}; out = []
    def rejected(label, f, where):
        try: f()
        except RuntimeError as e: need(str(e).endswith(where), "%s: wrong rejection %s" % (label, e))
        else: need(False, label + " was accepted")
        out.append("tamper rejected: %s [%s]" % (label, where))
    def run(name, w=None, c=None, edit=None, L=None, collect=False):
        r = T[name]; L0 = sets(name); n = ground(L0).bit_length(); t = E.Oracle(L0, n).certificate(r[1], r[2], collect=collect)
        replay(L or L0, n, w or r[1], r[2] if c is None else c, edit(t) if edit else t, autos(L0, n)[:1], collect)
    def firstleaf(t, g):
        return (0, g(t[1])) if t[0] == 0 else (t[0], t[1], firstleaf(t[2], g), t[3])
    def hit(t):
        if t[0] == 2: return (2, t[1] ^ 1)
        return t if t[0] == 0 else (1, t[1], hit(t[2]), hit(t[3]))
    N6 = "123,124,456"
    rejected("27/55 raised by 1/10000", lambda: run("123,124", c=54 + Fr(110, 10000)), "leaf bound")
    rejected("23/47 raised by 1/10000", lambda: run("123,145", c=69 + Fr(141, 10000)), "leaf bound")
    rejected("278/559 raised to 1/2", lambda: run(N6, c=Fr(559, 2)), "leaf bound")
    rejected("233/469 raised by 1/10000", lambda: run("123,456,367", c=466 + Fr(938, 10000)), "leaf bound")
    rejected("weights perturbed", lambda: run("123,145", w=[37, 26, 26, 26, 26]), "leaf bound")
    rejected("hypothesis 124 dropped", lambda: run("123,124,134", L=[7, 13]), "leaf bound")
    rejected("multipliers doubled", lambda: run("123,145", edit=lambda t: firstleaf(t, lambda f: [(p, b, 2 * q) for p, b, q in f])), "leaf bound")
    rejected("negative multiplier", lambda: run("123,145", edit=lambda t: firstleaf(t, lambda f: [(p, b, -q) for p, b, q in f])), "implication")
    rejected("implication to a wrong set", lambda: run("123,145", edit=lambda t: firstleaf(t, lambda f: [(f[0][0], 1, f[0][2])] + f[1:])), "implication")
    rejected("branch replaced by its sibling", lambda: run("123,145", edit=lambda t: (1, t[1], t[2], t[2])), "implication")
    rejected("branch cut to an empty leaf", lambda: run("123,145", edit=lambda t: (1, t[1], t[2], (0, []))), "leaf bound")
    rejected("tight fibre altered", lambda: run("123,124", collect=True, edit=lambda t: hit(t)), "leaf fibre")
    r = T[N6]; L = sets(N6); per = expand(r[5], autos(L, 6))
    rejected("sharp period with one fibre fewer", lambda: check_dual(L, 6, r[1], Fr(r[3]), r[4] - per[0][0].bit_count(), per[1:] + [(per[0][0], per[0][1] - 1)]), "period balanced")
    return "\n".join(out) + "\ntampers: %d" % len(out)

def brute_pairs():
    """F_1 for the two new triples: closure under union tested on every pair of members directly."""
    out = []
    for r in TABLE:
        if Fr(r[3]) < HALF and r[4] < 3000:
            L = sets(r[0]); n = ground(L).bit_length(); fam = family(L, n, expand(r[5], autos(L, n)), 1)
            F = [a | e << n for e, M in fam.items() for a in members(M)]; s = set(F)
            need(len(s) == len(F) and all(a | b in s for a in F for b in F), "pairwise closure"); out.append("%s |F_1|=%d" % (r[0], len(F)))
    return "pairwise union test: " + "; ".join(out)

def job(j):
    global CHECKS
    CHECKS = 0
    kind, arg = j
    s = {"sys": lambda: check_system(TABLE[arg]), "nosym": lambda: "no-symmetry replay " + check_system(TABLE[arg], sym=False).split(" c=")[0],
         "cls": classification, "dis": lambda: disjoint_check(arg), "ctl": controls, "tmp": tampers, "bru": brute_pairs}[kind]()
    return s, CHECKS

def main():
    jobs = [("ctl", 0), ("cls", 0)] + [("sys", i) for i in range(len(TABLE))]
    jobs += [("nosym", i) for i, r in enumerate(TABLE) if ground(sets(r[0])) < 128 and r[0].count(",") == 2]
    jobs += [("dis", p) for p in (("123", "123"), ("123,124", "123"), ("123,145", "123"))] + [("bru", 0), ("tmp", 0)]
    if "--only" in sys.argv: jobs = [jobs[int(sys.argv[-1])]]
    total = 0
    with multiprocessing.get_context("fork").Pool(min(5, os.cpu_count() or 1)) as pool:
        for s, k in pool.imap(job, jobs, chunksize=1): print(s, flush=True); total += k
    print("checks: %d" % total); print("ALL PASS")

if __name__ == "__main__": main()
