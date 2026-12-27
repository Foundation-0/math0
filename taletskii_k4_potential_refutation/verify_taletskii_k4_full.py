#!/usr/bin/env python3
"""Exact verifier for PROOF_FULL_K4_TALETSKII.md (standard library, integers and Fractions only).

Reads PROOF_FULL_K4_TALETSKII.md and FINDINGS.md from its own directory: the 61-vertex graph, the gadget
edge lists, the tables and the decimal expansions are taken from the text itself."""
import ast
import os
import re
import sys
from fractions import Fraction as F
from itertools import combinations
from math import comb, isqrt

sys.setrecursionlimit(10000)
KINDS = ("math", "document", "source", "control")
CALLS = {k: 0 for k in KINDS}       # evaluated assertions by kind
SITES = {k: set() for k in KINDS}   # distinct source positions of those assertions
PROBE = {"on": False, "true": 0, "false": 0}   # calls made inside injected faults are tallied apart


def need(ok, msg, kind="math"):
    """math: statement about graphs or numbers; document: text agrees with computation;
    source: hygiene of this file; control: an injected fault was rejected for the expected reason."""
    if PROBE["on"]:
        PROBE["true" if ok else "false"] += 1
    else:
        CALLS[kind] += 1
        frame = sys._getframe(1)
        SITES[kind].add((frame.f_code.co_name, frame.f_lineno))
    if not ok:
        raise AssertionError(msg)


def read_text(name):
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), name), encoding="utf-8") as fh:
        return fh.read()


def dec(x, places=8):
    """Truncated decimal string of a nonnegative Fraction, by integer division."""
    x = F(x)
    q = x.numerator * 10 ** places // x.denominator
    s = str(q).rjust(places + 1, "0")
    return s[:-places] + "." + s[-places:]


# ---------------------------------------------------------------- graphs
class Graph:
    def __init__(self, n=0):
        self.nb = [set() for _ in range(n)]

    def new(self, k=1):
        first = len(self.nb)
        self.nb.extend(set() for _ in range(k))
        return list(range(first, first + k))

    def join(self, *pairs):
        for a, b in pairs:
            if a == b or b in self.nb[a] or not (0 <= a < len(self.nb) and 0 <= b < len(self.nb)):
                raise AssertionError("not a simple graph at %r" % ((a, b),))
            self.nb[a].add(b)
            self.nb[b].add(a)

    def edges(self):
        return sorted((a, b) for a in range(len(self.nb)) for b in self.nb[a] if a < b)

    def stats(self, k=4):
        n, e = len(self.nb), len(self.edges())
        return n, e, 2 * e - k * n

    def degrees(self):
        return sorted(len(s) for s in self.nb)

    def connected(self):
        if not self.nb:
            return False
        seen, todo = {0}, [0]
        while todo:
            for u in self.nb[todo.pop()]:
                if u not in seen:
                    seen.add(u)
                    todo.append(u)
        return len(seen) == len(self.nb)


def from_edges(n, edges):
    g = Graph(n)
    g.join(*edges)
    return g


def clique(n):
    return from_edges(n, combinations(range(n), 2))


def circulant(n, steps):
    return from_edges(n, {tuple(sorted((i, (i + s) % n))) for i in range(n) for s in steps})


def bipartite(a, b):
    return from_edges(a + b, [(i, a + j) for i in range(a) for j in range(b)])


# ---------------------------------------------------------------- three counters
def frontier_count(g, caps, force=None):
    """Sets A with |N(v) & A| <= caps[v] for v in A (caps < 0: v not in A). Frontier dynamic programme."""
    n = len(g.nb)
    force = force or {}
    order, placed = [], set()
    while len(order) < n:                      # greedy small-frontier order
        front = {u for v in placed for u in g.nb[v]} - placed
        pool = front if front else set(range(n)) - placed
        v = min(pool, key=lambda x: (len(g.nb[x] - placed), x))
        order.append(v)
        placed.add(v)
    pos = {v: i for i, v in enumerate(order)}
    last = {v: max([pos[v]] + [pos[u] for u in g.nb[v]]) for v in range(n)}
    active, table = [], {(): 1}
    for i, v in enumerate(order):
        idx = [j for j, u in enumerate(active) if u in g.nb[v]]
        grown = active + [v]
        keep = [j for j, u in enumerate(grown) if last[u] > i]
        out = {}
        for st, w in table.items():            # state: -1 absent, otherwise remaining capacity
            options = []
            if force.get(v) is not True:
                options.append(st + (-1,))
            if caps[v] >= 0 and force.get(v) is not False:
                chosen = [j for j in idx if st[j] >= 0]
                if len(chosen) <= caps[v] and all(st[j] > 0 for j in chosen):
                    t = list(st)
                    for j in chosen:
                        t[j] -= 1
                    options.append(tuple(t) + (caps[v] - len(chosen),))
            for t in options:
                key = tuple(t[j] for j in keep)
                out[key] = out.get(key, 0) + w
        active, table = [grown[j] for j in keep], out
    return sum(table.values())


def caps_of(g, k=4):
    return [len(s) - k for s in g.nb]


def DI(g, k=4):
    return frontier_count(g, caps_of(g, k)), frontier_count(g, [0] * len(g.nb))


def branch_independent(masks, live, memo):
    """Independent sets inside live, by component splitting and max-degree branching."""
    if not live:
        return 1
    if live in memo:
        return memo[live]
    comp = live & -live
    while True:
        grow, m = comp, comp
        while m:
            low = m & -m
            grow |= masks[low.bit_length() - 1] & live
            m ^= low
        if grow == comp:
            break
        comp = grow
    if comp != live:
        r = branch_independent(masks, comp, memo) * branch_independent(masks, live ^ comp, memo)
    else:
        best, m = None, live
        while m:
            low = m & -m
            v = low.bit_length() - 1
            d = (masks[v] & live).bit_count()
            if best is None or d > best[0]:
                best = (d, v)
            m ^= low
        rest = live & ~(1 << best[1])
        r = branch_independent(masks, rest, memo) + branch_independent(masks, rest & ~masks[best[1]], memo)
    memo[live] = r
    return r


def branch_DI(g, k=4):
    """Second counter: enumerate selections of vertices with positive cap, branch on the rest."""
    n = len(g.nb)
    masks = [sum(1 << u for u in s) for s in g.nb]
    caps = caps_of(g, k)
    high = [v for v in range(n) if caps[v] > 0]
    zero = sum(1 << v for v in range(n) if caps[v] == 0)
    memo, total = {}, 0
    stack = [(0, 0)]
    while stack:
        j, a = stack.pop()
        if j == len(high):
            free, blocked = zero, 0
            for v in high:
                if a >> v & 1:
                    blocked |= masks[v]
            total += branch_independent(masks, free & ~blocked, memo)
            continue
        stack.append((j + 1, a))
        b = a | 1 << high[j]
        if all((masks[v] & b).bit_count() <= caps[v] for v in high[:j + 1] if b >> v & 1):
            stack.append((j + 1, b))
    return total, branch_independent(masks, (1 << n) - 1, memo)


def definition_DI(g, k=4):
    """Third counter, straight from the definitions: k-dominating sets and independent sets."""
    n = len(g.nb)
    masks = [sum(1 << u for u in s) for s in g.nb]
    dom = ind = 0
    for x in range(1 << n):
        if all(x >> v & 1 or (masks[v] & x).bit_count() >= k for v in range(n)):
            dom += 1
        if all(not x >> v & 1 or not masks[v] & x for v in range(n)):
            ind += 1
    return dom, ind


def phi2(d, i, s):
    """Phi^2 = D^4 / (2^S i^4)."""
    return F(d ** 4 * 2 ** max(0, -s), i ** 4 * 2 ** max(0, s))


def repaired(d, i, s, q=F(14, 5)):
    """D^6 <= q^S i^6 ?"""
    return d ** 6 <= q ** s * i ** 6


# ---------------------------------------------------------------- 1. cliques
def check_cliques():
    print("[1] cliques: n S D4 i Phi^2")
    for n in range(1, 13):
        g = clique(n)
        d, i = definition_DI(g)
        need((d, i) == DI(g) == branch_DI(g), "clique counters disagree")
        closed = 1 if n <= 4 else 2 ** n - 1 - n - comb(n, 2) - comb(n, 3)
        s = n * (n - 5)
        need(d == closed and i == n + 1 and g.stats()[2] == s, "clique formula")
        p = phi2(d, i, s)
        need((p > 1) == (n == 6) and (p == 1) == (n in (1, 5)), "clique classification")
        print("   ", n, s, d, i, p)
    # n >= 9: D4 < 2^n gives Phi^2 < 2^(n(9-n))/(n+1)^4 < 1; spot-check the closed form
    for n in range(9, 61):
        d = 2 ** n - 1 - n - comb(n, 2) - comb(n, 3)
        need(d < 2 ** n and n * (9 - n) <= 0 and phi2(d, n + 1, n * (n - 5)) < 1, "clique tail")


# ---------------------------------------------------------------- 2. the inequality D_k <= i
def near_clique(m, extra=0):
    """K_m minus the edge {0,1}, plus extra vertices."""
    g = Graph(m + extra)
    g.join(*[e for e in combinations(range(m), 2) if e != (0, 1)])
    return g


W10 = [(0, 2), (0, 3), (0, 4), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (2, 3), (2, 4), (2, 6), (2, 8), (2, 9),
       (3, 4), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (6, 7), (6, 8), (7, 9), (8, 9)]


def check_general_k(proof):
    print("[2] k: union K_{k+2}+K_2 (sum(d-k), D_k, i) | connected K_{k+2}-e with two leaves (sum, D_k, i)")
    for k in range(3, 9):
        u = clique(k + 2)
        u.join(tuple(u.new(2)))
        c = near_clique(k + 2, 2)
        c.join((0, k + 2), (1, k + 3))
        row = []
        for g in (u, c):
            d, i = definition_DI(g, k)
            need((d, i) == DI(g, k) == branch_DI(g, k), "general k counters disagree")
            row.append((g.stats(k)[2], d, i))
        q = (k * k + 5 * k + 8) // 2
        need(row[0] == (4 - k, q, 3 * k + 9) and row[1] == (4 - k, q, 4 * k + 9), "general k formula")
        need(not u.connected() and c.connected(), "connectivity")
        need((row[0][1] > row[0][2]) == (k >= 4), "union verdict")
        need((row[1][1] > row[1][2]) == (k >= 6) and (row[1][1] == row[1][2]) == (k == 5), "connected verdict")
        print("   ", k, row[0], "|", row[1])
    for k in range(3, 400):
        q = 1 + (k + 2) + comb(k + 2, 2)
        need(2 * (q - 3 * k - 9) == k * k - k - 10 and 2 * (q - 4 * k - 9) == (k - 5) * (k + 2), "identity")
    need(listed_edges(proof, "(c) The edges are") == W10, "k=5 witness edges", "document")
    g = from_edges(10, W10)
    d, i = definition_DI(g, 5)
    need(g.connected() and g.stats(5) == (10, 25, 0) and (d, i) == (37, 35) == DI(g, 5), "k=5 witness")
    print("    connected k=5 witness: n=10 E=25 average degree 5, D_5=37 > i=35")


# ---------------------------------------------------------------- 3. all graphs on at most 8 vertices
def canonical(n, nb):
    """Canonical adjacency tuple by refinement and individualisation (twins pruned)."""
    best = [None]

    def refine(col):
        while True:
            sig = [(col[v], tuple(sorted(col[u] for u in range(n) if nb[v] >> u & 1))) for v in range(n)]
            rank = {s: r for r, s in enumerate(sorted(set(sig)))}
            new = [rank[s] for s in sig]
            if len(rank) == len(set(col)):
                return new
            col = new

    def descend(col):
        col = refine(col)
        cells = {}
        for v in range(n):
            cells.setdefault(col[v], []).append(v)
        target = next((cells[c] for c in sorted(cells) if len(cells[c]) > 1), None)
        if target is None:
            code = [0] * n
            for v in range(n):
                code[col[v]] = sum(1 << col[u] for u in range(n) if nb[v] >> u & 1)
            code = tuple(code)
            if best[0] is None or code < best[0]:
                best[0] = code
            return
        tried = []
        for v in target:
            if any(nb[v] & ~(1 << t) == nb[t] & ~(1 << v) for t in tried):
                continue
            tried.append(v)
            descend([2 * c + (u != v and c == col[v]) for u, c in enumerate(col)])

    descend([0] * n)
    return best[0]


def fast_DI(n, nb):
    d = i = 0
    caps = [x.bit_count() - 4 for x in nb]
    allowed = [v for v in range(n) if caps[v] >= 0]

    def ind(live):
        if not live:
            return 1
        low = live & -live
        rest = live ^ low
        return ind(rest) + ind(rest & ~nb[low.bit_length() - 1])

    i = ind((1 << n) - 1)
    stack = [(0, 0)]
    while stack:
        j, a = stack.pop()
        if j == len(allowed):
            d += 1
            continue
        stack.append((j + 1, a))
        v = allowed[j]
        if (nb[v] & a).bit_count() <= caps[v]:
            b = a | 1 << v
            if all((nb[u] & b).bit_count() <= caps[u] for u in allowed[:j] if nb[v] >> u & 1 and a >> u & 1):
                stack.append((j + 1, b))
    return d, i


def is_conn(n, nb):
    s = 1
    while True:
        t = s
        for v in range(n):
            if s >> v & 1:
                t |= nb[v]
        if t == s:
            return s == (1 << n) - 1
        s = t


def check_exhaustive():
    print("[3] all graphs up to isomorphism: n, graphs, connected, connected with max degree 7")
    counts = {1: (1, 1), 2: (2, 1), 3: (4, 2), 4: (11, 6), 5: (34, 21), 6: (156, 112), 7: (1044, 853),
              8: (12346, 11117)}
    k6 = canonical(6, [63 ^ (1 << v) for v in range(6)])
    k6k2 = canonical(8, [63 ^ (1 << v) for v in range(6)] + [128, 64])
    level = [(0,)]
    phi_bad, taletskii_bad, repaired_bad, small = [], [], [], []
    top6, top0 = [], []                       # connected: D4/i at S = 6, and at S = 0 off the 4-regular graphs
    for n in range(1, 9):
        if n > 1:
            found = set()
            for old in level:
                top = max(x.bit_count() for x in old)
                for s in range(1 << (n - 1)):
                    size = s.bit_count()      # the new vertex may be taken of maximum degree
                    if size < top or any(s >> v & 1 and old[v].bit_count() + 1 > size for v in range(n - 1)):
                        continue
                    found.add(canonical(n, [old[v] | (s >> v & 1) << (n - 1) for v in range(n - 1)] + [s]))
            level = sorted(found)
        conn = high = 0
        small.extend((n, g) for g in level if n <= 6)
        for g in level:
            degs = [x.bit_count() for x in g]
            s = sum(degs) - 4 * n
            d, i = fast_DI(n, g)
            c = is_conn(n, g)
            regular = all(x == 4 for x in degs)
            if s <= 0:
                if d > i:
                    taletskii_bad.append(g)
                need(d != i or regular, "equality off regular graphs")
            if c:
                conn += 1
                high += max(degs) >= 7
                if s == 6:
                    top6.append((F(d, i), g))
                if s == 0:
                    need(not regular or d == i, "4-regular graphs have D4 = i")
                    if not regular:
                        top0.append((F(d, i), g))
                p = phi2(d, i, s)
                if p > 1:
                    phi_bad.append(g)
                need(p != 1 or regular or n == 1, "Phi=1 case")
                if not repaired(d, i, s):
                    repaired_bad.append(g)
        need((len(level), conn) == counts[n], "isomorphism count %d" % n)
        print("   ", n, len(level), conn, high)
    need(phi_bad == [k6], "connected Phi>1 on n<=8")
    need(taletskii_bad == [k6k2], "D4>i with average degree <=4 on n<=8")
    need(repaired_bad == [k6], "repaired inequality on n<=8")
    print("    connected with Phi>1: only K6. Average degree <=4 with D4>i: only K6+K2.")
    print("    connected with D4^6 > (14/5)^S i^6: only K6")
    top6.sort(reverse=True)
    need(top6[0] == (F(22, 7), k6) and top6[1][0] == F(13, 6), "largest ratios at S=6")
    need(max(top0)[0] == F(22, 25), "largest nonregular ratio at S=0")
    print("    connected, S=6: largest D4/i is 22/7 (K6 only), next 13/6. Connected, S=0, not 4-regular: largest 22/25")
    return small


# ---------------------------------------------------------------- 4. the gadgets and the 61-vertex graph
Q_EDGES = [(0, 1), (0, 2), (0, 5), (1, 3), (1, 4), (2, 3), (2, 4), (5, 3), (5, 4), (6, 2), (6, 3), (6, 4), (6, 5)]
J_EDGES = [(0, 1), (0, 2), (1, 2), (1, 3), (1, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]
K_EDGES = [(a, b) for a, b in combinations(range(4), 2)] + [(a + 4, b + 4) for a, b in combinations(range(4), 2)] \
    + [(0, 4), (1, 5), (2, 6)]


def put(g, m, edges):
    v = g.new(m)
    g.join(*[(v[a], v[b]) for a, b in edges])
    return v


def cluster(g):
    """27 vertices: u, y, leaf, and three times (w, Q). Returns y."""
    u, y, leaf = g.new(3)
    g.join((u, leaf))
    for _ in range(3):
        w = g.new()[0]
        q = put(g, 7, Q_EDGES)
        g.join((u, w), (y, w), (w, q[0]), (w, q[1]))
    return y


def spacer(g, x):
    k = put(g, 8, K_EDGES)
    g.join((x, k[3]))
    return k[7]


def table(m, edges, ports):
    """Independent sets of a gadget by the trace on its ports, by brute force."""
    masks = [0] * m
    for a, b in edges:
        masks[a] |= 1 << b
        masks[b] |= 1 << a
    out = {}
    for x in range(1 << m):
        if all(not x >> v & 1 or not masks[v] & x for v in range(m)):
            key = tuple(x >> p & 1 for p in ports)
            out[key] = out.get(key, 0) + 1
    return out


def adjacency_text(proof):
    """The one fenced block of the manuscript that starts with a vertex label."""
    blocks = [b for b in re.findall(r"^```\n(.*?)^```$", proof, re.M | re.S) if re.match(r"\d+:", b)]
    need(len(blocks) == 1, "exactly one adjacency table", "document")
    return blocks[0]


def parse_adj(text):
    rows = []
    for item in text.split():
        need(re.match(r"\d+:\d+(,\d+)*$", item) is not None, "adjacency entry format", "document")
        a, b = item.split(":")
        rows.append((int(a), [int(x) for x in b.split(",")]))
    n = len(rows)
    need([a for a, _ in rows] == list(range(n)), "each label occurs once, in order", "document")
    need(all(len(set(b)) == len(b) and a not in b and max(b) < n for a, b in rows), "adjacency entries", "document")
    g = from_edges(n, sorted({(min(a, x), max(a, x)) for a, b in rows for x in b}))
    need(all(g.nb[a] == set(b) for a, b in rows), "adjacency list is symmetric", "document")
    return g


def listed_edges(proof, before):
    """Edge list `01 02 ...` that follows the given words in the manuscript."""
    found = re.findall(re.escape(before) + r"\s*`([0-9 ]+)`", proof)
    need(len(found) == 1, "edge list present once", "document")
    return sorted(tuple(sorted((int(e[0]), int(e[1])))) for e in found[0].split())


def double_ended(middle):
    g = Graph()
    ends = (cluster(g), cluster(g))
    if middle == "J":
        j = put(g, 7, J_EDGES)[0]
        g.join((ends[0], j), (ends[1], j))
    else:
        x = ends[0]
        for _ in range(middle):
            x = spacer(g, x)
        g.join((x, ends[1]))
    return g


def big_check(g, want):
    """want = (n, E, S, D4, i); both large-graph counters must reproduce it."""
    need(g.connected() and set(g.degrees()) == {1, 4}, "connected with degrees 1 and 4")
    need(g.stats() == want[:3], "size")
    need(DI(g) == want[3:] and branch_DI(g) == want[3:], "counts")


def check_witness(proof):
    print("[4] connected {1,4} graphs: n E S D4 i, Phi^2>1")
    tq, tj = table(7, Q_EDGES, (0, 1)), table(7, J_EDGES, (0,))
    need(tq == {(0, 0): 8, (1, 0): 5, (0, 1): 5} and tj == {(0,): 11, (1,): 5}, "gadget tables")
    g = Graph()
    y = cluster(g)
    caps4 = [0 if len(s) >= 3 else -1 for s in g.nb]
    vec = [frontier_count(g, c, {y: f}) for c in (caps4, [0] * 27) for f in (False, True)]
    need(vec == [26 ** 3 + 18 ** 3, 2 * 18 ** 3, 2 * 26 ** 3 + 18 ** 3, 3 * 18 ** 3], "cluster vector")
    for name, edges in (("Q", Q_EDGES), ("J", J_EDGES)):
        need(listed_edges(proof, "\\(%s\\), on \\(0,\\dots,6\\): edges" % name) == sorted(tuple(sorted(e)) for e in edges), "gadget edges " + name, "document")
    g = parse_adj(adjacency_text(proof))
    need(g.edges() == double_ended("J").edges(), "manuscript adjacency table equals construction", "document")
    print("    adjacency table read from the manuscript: 61 rows, equal to the construction")
    d, i = 16270169344, 46017455680
    big_check(g, (61, 119, -6, d, i))
    need(d ** 4 * 2 ** 6 > i ** 4 and d < i, "61-vertex verdict")
    print("    61 119 -6", d, i, "True  Phi =", dec(F(8 * d * d, i * i)))
    for m, d, i, bad in ((0, 1093996288, 3113800384, False), (1, 23106244864, 65312478016, True),
                         (2, 481949153280, 1362220637184, True), (3, 10051613484288, 28410695946816, True),
                         (4, 209638035710208, 592537952971584, True)):
        g = double_ended(m)
        n = 54 + 8 * m
        big_check(g, (n, 2 * n - 3, -6, d, i))
        need((d ** 4 * 2 ** 6 > i ** 4) == bad, "chain verdict")
        print("   ", n, 2 * n - 3, -6, d, i, bad)


# ---------------------------------------------------------------- 5. the infinite family
def family(r):
    def arm():
        return spacer(g, cluster(g))
    g = Graph()
    x = arm()
    for _ in range(r):
        q = put(g, 4, list(combinations(range(4), 2)))
        g.join((x, q[0]), (q[1], arm()), (q[2], arm()))
        x = q[3]
    g.join((x, arm()))
    return g


ALPHA = F(100137, 100000)
LOW = F(4308917, 10 ** 6)     # D_{r+1}/D_r >= LOW * C_D^2 for r >= 1
UP = F(4309428, 10 ** 6)      # i_{r+1}/i_r <= UP * C_I^2 for r >= 1


def check_family():
    print("[5] infinite family H_r: n=74r+70, S=-6(r+1)")
    g = Graph()
    b = spacer(g, cluster(g))
    caps4 = [0 if len(s) >= 3 else -1 for s in g.nb]
    arms = []
    for caps in (caps4, [0] * 35):
        arms.append(tuple(frontier_count(g, caps, {b: f}) for f in (False, True)))
    tk = table(8, K_EDGES, (3, 7))
    for (o, i), start in zip(arms, ((23408, 11664), (40984, 17496))):
        need((o, i) == tuple(sum(start) * tk.get((0, z), 0) + start[0] * tk.get((1, z), 0) for z in (0, 1)),
             "arm vector")
    need(arms == [(549568, 163696), (924176, 274904)], "arm values")
    seqs = []
    for o, i in arms:
        c = o + i
        # transfer matrix rebuilt from the port table of K4
        t4 = table(4, list(combinations(range(4), 2)), (0, 1, 2, 3))
        m = [[0, 0], [0, 0]]
        for (p, s1, s2, q), w in t4.items():
            for prev in (0, 1):
                if not (p and prev):
                    m[q][prev] += w * (o if s1 else c) * (o if s2 else c)
        need(m == [[2 * c * c + 2 * o * c, c * c + 2 * o * c], [c * c, c * c]], "transfer matrix")
        tr, det = m[0][0] + m[1][1], m[0][0] * m[1][1] - m[0][1] * m[1][0]
        need(tr == c * (3 * c + 2 * o) and det == c ** 4, "trace and determinant")
        w, vals = (o, i), []
        for _ in range(41):
            vals.append(w[0] * c + w[1] * o)
            w = (m[0][0] * w[0] + m[0][1] * w[1], m[1][0] * w[0] + m[1][1] * w[1])
        need(all(vals[j + 2] == tr * vals[j + 1] - det * vals[j] for j in range(39)), "recurrence")
        seqs.append((c, tr, det, vals))
    (cd, td, dd, dv), (ci, ti, di, iv) = seqs
    for r in range(5):
        g = family(r)
        n = 74 * r + 70
        big_check(g, (n, 145 * r + 137, -6 * (r + 1), dv[r], iv[r]))
        print("    r=%d n=%d D4=%d i=%d Phi=%s" % (r, n, dv[r], iv[r], dec(F(8 ** (r + 1) * dv[r] ** 2, iv[r] ** 2))))
    low, up = LOW * cd ** 2, UP * ci ** 2
    need(low * low - td * low + dd <= 0 and F(dv[2], dv[1]) >= low, "lower ratio bound")
    need(up * up - ti * up + di >= 0 and 2 * up > ti and F(iv[2], iv[1]) <= up, "upper ratio bound")
    need(8 * (low / up) ** 2 >= ALPHA > 1, "growth factor")
    need(8 * F(dv[0], iv[0]) ** 2 > ALPHA and 64 * F(dv[1], iv[1]) ** 2 > ALPHA ** 2, "start")
    for r in range(41):
        need(F(8 ** (r + 1) * dv[r] ** 2, iv[r] ** 2) > ALPHA ** (r + 1), "family bound")
    print("    for r>=1: D ratio >= %s C_D^2, i ratio <= %s C_I^2, so Phi(H_r) > (%s)^(r+1) for all r >= 0" % (LOW, UP, ALPHA))


# ---------------------------------------------------------------- 6. bounds that do hold
class Lcg:
    def __init__(self, seed):
        self.x = seed

    def below(self, m):
        self.x = (self.x * 6364136223846793005 + 1442695040888963407) % 2 ** 64
        return (self.x >> 33) % m


def check_bounds():
    print("[6] bounds for maximum degree <= 4")
    base = F(5, 4)
    for d in range(4):                        # (1+2^-d)^2 >= (5/4)^(4-d)
        need((1 + F(1, 2 ** d)) ** 2 >= base ** (4 - d), "degree constant")
    kappa = F(1970, 1241)
    for k in range(1, 5):
        need(1 + F(2 ** k - 1) / (1 + F(8, 9) ** (4 - k)) >= kappa ** k, "leaf constant")
    need(3 >= kappa ** 2, "K2 component")
    rng, tested, leafy = Lcg(20261226), 0, 0
    for _ in range(400):
        n = 6 + rng.below(9)
        g = Graph(n)
        for _ in range(6 * n):
            a, b = rng.below(n), rng.below(n)
            if a != b and b not in g.nb[a] and len(g.nb[a]) < 4 and len(g.nb[b]) < 4:
                g.join((a, b))
        core = Graph(n)
        core.join(*g.edges())
        for v in range(n):                    # pad to degrees {1,4} with leaves
            while len(core.nb[v]) < 4:
                core.join((v, core.new()[0]))
        d, i = DI(g)
        s = g.stats()[2]
        need(d * d <= base ** s * i * i, "Delta<=4 bound")
        tested += 1
        if len(core.nb) <= 40:
            d, i = DI(core)
            leaves = core.degrees().count(1)
            need(core.stats()[2] == -3 * leaves and d * kappa ** leaves <= i, "{1,4} bound")
            leafy += 1
    print("    D4^2 <= (5/4)^S i^2 on %d random graphs; (1970/1241)^n1 D4 <= i on %d graphs" % (tested, leafy))
    need(tested == 400 and leafy > 100, "sample size")


# ---------------------------------------------------------------- 7. average degree at most 4 and K6-e blocks
def check_blocks():
    print("[7] K6-e blocks and connected S=0 tests")
    need(definition_DI(near_clique(6)) == (14, 8), "isolated K6-e")
    d_tab, i_tab = {}, {}
    for x in range(64):
        a = [v for v in range(6) if x >> v & 1]
        deg = {v: sum(1 for u in a if u != v and {u, v} != {0, 1}) for v in a}
        for blocked in (0, 1, 2):
            if any(v in a for v in range(blocked)):
                continue
            d_tab[blocked] = d_tab.get(blocked, 0) + all(t <= 1 for t in deg.values())
            i_tab[blocked] = i_tab.get(blocked, 0) + all(t == 0 for t in deg.values())
    need(d_tab == {0: 22, 1: 16, 2: 11} and i_tab == {0: 8, 1: 6, 2: 5}, "block table")
    need(all(F(d_tab[j], i_tab[j]) <= F(11, 4) for j in range(3)), "block ceiling")
    need(F(1970, 1241) ** 11 >= F(11, 4) ** 5, "leaf surplus over blocks")
    for m, d, i in ((0, 22288085248, 23572728896), (1, 9818096556800, 10259387427136),
                    (2, 4271027223836160, 4462650792550656), (3, 1857809546942904576, 1941160848521610816)):
        g = Graph()
        ends = [cluster(g), cluster(g)]
        for _ in range(m):
            ends = [spacer(g, x) for x in ends]
        t = put(g, 6, [e for e in combinations(range(6), 2) if e != (0, 1)])
        g.join((ends[0], t[0]), (ends[1], t[1]))
        need(g.connected() and g.stats() == (60 + 16 * m, 120 + 32 * m, 0), "S=0 shape")
        need(set(g.degrees()) == {1, 4, 5} and DI(g) == (d, i) == branch_DI(g) and d < i, "S=0 counts")
        need(d * F(1970, 1241) ** 2 <= F(11, 4) * i, "block bound")
        print("    n=%d S=0 D4=%d < i=%d ratio %s" % (60 + 16 * m, d, i, dec(F(d, i))))
    small = near_clique(6, 2)
    small.join((0, 6), (1, 7))
    nine = near_clique(6, 3)
    nine.join((0, 6), (1, 6), (6, 7), (6, 8))
    for g, want in ((small, (8, 16, 0, 22, 25)), (nine, (9, 18, 0, 33, 37))):
        need(g.connected() and g.stats() + definition_DI(g) == want and DI(g) == want[3:], "small S=0")
        print("    n=%d S=0 D4=%d < i=%d" % (want[0], want[3], want[4]))
    # window for the base q in D4^6 <= q^S i^6
    g = near_clique(6)
    k = put(g, 8, K_EDGES)
    g.join((0, k[3]), (1, k[7]))
    need(g.connected() and g.stats() == (14, 31, 6) and definition_DI(g) == (425, 157) == DI(g), "lower window")


# ---------------------------------------------------------------- 8. attaching a leaf
def with_leaf(g, u):
    h = from_edges(len(g.nb), g.edges())
    x = h.new()[0]
    h.join((u, x))
    return h, x


def check_leaves(small, proof):
    print("[8] attaching a leaf x to u")
    seen = {}
    for n, nb in small:
        g = from_edges(n, [(a, b) for a in range(n) for b in range(a) if nb[a] >> b & 1])
        d0, i0 = definition_DI(g)
        for u in range(n):
            h, x = with_leaf(g, u)
            d1, i1 = definition_DI(h)
            deg = len(g.nb[u])
            gain = frontier_count(h, caps_of(h), {u: True})                # admissible sets of h containing u
            absent = frontier_count(g, [0] * n, {u: False})
            need(h.stats()[2] == g.stats()[2] - 2 and i1 == i0 + absent, "surplus and i under a new leaf")
            need(frontier_count(h, caps_of(h), {x: True}) == 0, "a leaf is in no admissible set")
            if deg <= 2:
                need(d1 == d0, "degree at most 2: D4 unchanged")
            elif deg == 3:
                need(d1 == d0 + gain and gain >= 1, "degree 3: D4 grows by the sets containing u")
            else:
                need(d1 >= d0, "degree at least 4: D4 does not drop")
            seen[deg] = seen.get(deg, 0) + 1
    need(sum(seen.values()) == sum(n for n, _ in small) and seen[3] > 0, "every vertex tested")
    print("    all graphs with n<=6: %d pairs (graph, u), %d with deg u = 3" % (sum(seen.values()), seen[3]))
    need(definition_DI(bipartite(1, 3)) == (1, 9) and definition_DI(bipartite(1, 4)) == (2, 17), "star example")
    g61 = parse_adj(adjacency_text(proof))
    cut = from_edges(60, [(a - (a > 2), b - (b > 2)) for a, b in g61.edges() if 2 not in (a, b)])
    need(DI(cut)[0] == branch_DI(cut)[0] == 11087714176, "G61 without leaf 2")
    kept = frontier_count(g61, caps_of(g61), {0: True})
    need(kept == 5182455168 and 11087714176 + kept == 16270169344, "gain at leaf 2")
    print("    K_{1,3} -> K_{1,4}: D4 1 -> 2, i 9 -> 17; G61 without leaf 2: D4 = 11087714176")

    # exact product over the leaves, from the core G[V4]; and the conditioning of Section 5
    a, b = 26 ** 3, 18 ** 3
    out = {}
    for name, g in (("G61", g61), ("C0", double_ended(0)), ("C1", double_ended(1))):
        n = len(g.nb)
        free = [0] * n
        first, second = [v for v in range(n) if len(g.nb[v]) == 1]
        steps = []
        for gone, leaf in (((first, second), first), ((second,), second)):
            off = {v: False for v in gone}
            u = next(iter(g.nb[leaf]))
            total = frontier_count(g, free, off)
            prob = F(frontier_count(g, free, {**off, u: False}), total)
            y = u + 1                                 # construction order u, y, leaf
            own = range(u, u + 27)
            z = next(v for v in g.nb[y] if v not in own)
            out_all = {**off, **{v: False for v in own}}
            weight = F(frontier_count(g, free, {**out_all, z: False}), frontier_count(g, free, out_all))
            need(prob == (a + b * weight) / (a + b + 2 * b * weight), "cluster formula")
            steps.append((weight, prob, total))
        d, i = DI(g)
        need(steps[0][2] == d, "D4 equals i of the core")
        need((1 + steps[0][1]) * (1 + steps[1][1]) == F(i, d), "product over leaves")
        need(phi2(d, i, -6) == F(2 ** 6) / ((1 + steps[0][1]) * (1 + steps[1][1])) ** 4, "Phi as a product")
        below = [(1 + p) ** 4 < 8 for _, p, _ in steps]          # factor below 2^(3/4)
        need(below == {"G61": [True, False], "C0": [False, False], "C1": [True, True]}[name], "single factors")
        out[name] = steps
        print("    %s: v = %s, %s; P(u absent) = %s, %s; factors below 2^(3/4): %s" % (
            name, dec(steps[0][0]), dec(steps[1][0]), dec(steps[0][1]), dec(steps[1][1]), below))
    return out


# ---------------------------------------------------------------- 9. the bases: chains of K in the limit
class Iv:
    """Closed interval of positive rationals."""
    def __init__(self, lo, hi=None):
        self.lo, self.hi = F(lo), F(lo if hi is None else hi)

    def __add__(self, o):
        return Iv(self.lo + o.lo, self.hi + o.hi)

    def __sub__(self, o):
        return Iv(self.lo - o.hi, self.hi - o.lo)

    def __mul__(self, o):
        return Iv(self.lo * o.lo, self.hi * o.hi)

    def __truediv__(self, o):
        return Iv(self.lo / o.hi, self.hi / o.lo)

    def root(self):
        m = 10 ** 120
        return Iv(F(isqrt(int(self.lo * m * m)), m), F(isqrt(int(self.hi * m * m)) + 1, m))


def surd_mul(a, b):
    """(a0 + a1 sqrt(429)) (b0 + b1 sqrt(429))"""
    return a[0] * b[0] + 429 * a[1] * b[1], a[0] * b[1] + a[1] * b[0]


BASE = (22799, 2187, 10306, 1458)     # beta = ((22799+2187 s)/(10306+1458 s))^2, s = sqrt(429)
LOWER, C3 = F(425, 157), F(147972374723, 52352153564)


def check_bases():
    print("[9] necessary window for q in D4^6 <= q^S i^6")
    tk = table(8, K_EDGES, (3, 7))
    # (absent, present) at the entry of K  ->  (absent, present) at the exit
    m = [[tk.get((0, z), 0) + tk.get((1, z), 0), tk.get((0, z), 0)] for z in (0, 1)]
    need(m == [[17, 13], [5, 4]], "spacer matrix")
    lam, left, rho = (F(21, 2), F(1, 2)), ((F(5), F(0)), (F(-13, 2), F(1, 2))), (F(-1, 2), F(1, 26))
    add = lambda *v: (sum(x[0] for x in v), sum(x[1] for x in v))
    times = lambda c, v: (c * v[0], c * v[1])
    for col in (0, 1):
        need(add(times(m[0][col], left[0]), times(m[1][col], left[1])) == surd_mul(lam, left[col]), "left eigenvector")
    need(add((17, 0), times(13, rho)) == lam and add((5, 0), times(4, rho)) == surd_mul(lam, rho), "right eigenvector")
    x = {"D": (23408, 11664), "i": (40984, 17496)}
    pair = {k: add(times(v[0], left[0]), times(v[1], left[1])) for k, v in x.items()}
    need(surd_mul(pair["i"], BASE[2:]) == surd_mul(pair["D"], BASE[:2]), "closed form of beta")
    s = Iv(429).root()
    half = (Iv(BASE[0]) + Iv(BASE[1]) * s) / (Iv(BASE[2]) + Iv(BASE[3]) * s)
    beta = half * half
    r = Iv(F(-1, 2) + s.lo / 26, F(-1, 2) + s.hi / 26)
    zero = (Iv(22) + Iv(32) * r + Iv(11) * r * r) / (Iv(8) + Iv(12) * r + Iv(5) * r * r) / beta
    vec, ratios, zeros = dict(x), [], []
    for _ in range(41):
        val = {k: v[0] * (w[0] + w[1]) + v[1] * w[0] for k in x for v, w in ((vec[k], x[k]),)}
        ratios.append(F(val["i"], val["D"]))
        (o, p), (oi, pi) = vec["D"], vec["i"]
        zeros.append(F(22 * o * o + 32 * o * p + 11 * p * p, 8 * oi * oi + 12 * oi * pi + 5 * pi * pi))
        vec = {k: (m[0][0] * v[0] + m[0][1] * v[1], m[1][0] * v[0] + m[1][1] * v[1]) for k, v in vec.items()}
    for j, (d, i) in enumerate(((1093996288, 3113800384), (23106244864, 65312478016), (481949153280, 1362220637184),
                                (10051613484288, 28410695946816), (209638035710208, 592537952971584))):
        need(ratios[j] == F(i, d), "chain ratio from the matrix")
    for j, (d, i) in enumerate(((22288085248, 23572728896), (9818096556800, 10259387427136),
                                (4271027223836160, 4462650792550656), (1857809546942904576, 1941160848521610816))):
        need(zeros[j] == F(d, i), "S=0 ratio from the matrix")
    need(all(a > b > beta.hi for a, b in zip(ratios, ratios[1:])), "chain ratios decrease and stay above beta")
    need(all(a < b < zero.lo for a, b in zip(zeros, zeros[1:])) and zero.hi < 1, "S=0 ratios increase below the limit")
    need(ratios[40] - beta.lo < F(1, 10 ** 40) and zero.hi - zeros[40] < F(1, 10 ** 40), "limits reached")
    need(ratios[3] == C3 < ratios[2] == F(49270133, 17431610), "78 vertices beat 70")
    need(LOWER < F(14, 5) < beta.lo and beta.hi ** 2 < 8, "window")
    print("    chains C_0..C_40: i/D4 decreases towards beta = ((22799+2187 sqrt 429)/(10306+1458 sqrt 429))^2")
    print("    425/157 = %s <= q <= beta = %s; C_3 alone: %s; q^2 = 8 (Phi) is excluded" % (dec(LOWER), dec(beta.lo, 12), dec(C3, 12)))
    print("    S=0 chains: D4/i increases towards %s < 1" % dec(zero.lo, 12))
    return beta, half, zero


# ---------------------------------------------------------------- 10. the text against the computation
def whole(cell):
    """Integer in a table cell, or None."""
    t = cell.replace("\\,", "").replace("\u2212", "-")
    hit = re.match(r"-?\d+(?![\d./])", t)
    return int(hit.group()) if hit else None


def md_rows(text, header):
    """Body rows of the table whose header line starts with the given text."""
    lines = text.split("\n")
    at = [k for k, line in enumerate(lines) if line.startswith(header)]
    need(len(at) == 1, "table present once", "document")
    rows = []
    for line in lines[at[0] + 2:]:
        if not line.startswith("|"):
            break
        rows.append([c.strip() for c in line.strip().strip("|").split("|")])
    return [[c.strip() for c in lines[at[0]].strip().strip("|").split("|")]] + rows


def truncated(string, value):
    """Is the decimal string the truncation of the number enclosed by value?"""
    t = F(string)
    return t <= value.lo and value.hi < t + F(1, 10 ** len(string.split(".")[1]))


def check_documents(proof, findings, leaf, beta, half, zero):
    print("[10] manuscript and findings against the computation")
    head, *body = md_rows(proof, "| \\(n\\) | 1 | 2 |")
    ns = [int(c) for c in head[1:]]
    need(ns == list(range(1, 13)) and len(body) == 4, "clique table shape", "document")
    for col, n in enumerate(ns, 1):
        d, i = DI(clique(n))
        s = n * (n - 5)
        need([whole(row[col]) for row in body[:3]] == [s, d, i], "clique table column", "document")
        cell, p = body[3][col], phi2(d, i, s)
        if cell.startswith("<10"):
            raised = "\u2070\u00b9\u00b2\u00b3\u2074\u2075\u2076\u2077\u2078\u2079"
            power = int("".join(str(raised.index(c)) for c in cell[4:]))
            need(cell[3] == "\u207b" and p < F(1, 10 ** power), "clique table bound", "document")
        else:
            need(F(cell) == p, "clique table potential", "document")
    fam = {}
    for row in md_rows(proof, "| \\(r\\) | \\(n\\) |")[1:]:
        r = int(row[0])
        g = family(r)
        d, i = DI(g)
        need([whole(c) for c in row[1:5]] == [len(g.nb), -6 * (r + 1), d, i], "family table", "document")
        fam[r] = F(8 ** (r + 1) * d * d, i * i)
        need(truncated(row[5].rstrip("\u2026"), Iv(fam[r])), "family table potential", "document")
    need(sorted(fam) == [0, 1, 2], "family table rows", "document")
    want = {8: (22, 25), 9: (33, 37), 60: (22288085248, 23572728896), 76: (9818096556800, 10259387427136),
            92: (4271027223836160, 4462650792550656), 108: (1857809546942904576, 1941160848521610816)}
    rows = md_rows(proof, "| \\(n\\) | \\(D_4\\) | \\(i\\) | \\(D_4/i\\) |")[1:]
    need({whole(r[0]): (whole(r[1]), whole(r[2])) for r in rows} == want and len(rows) == 6, "S=0 table", "document")
    for r in rows:
        value = F(*want[whole(r[0])])
        need(truncated(r[3][:-1], Iv(value)) if r[3].endswith("\u2026") else F(r[3]) == value, "S=0 ratio", "document")

    # the same window in both files
    surd = re.findall(r"\\frac\{(\d+)\+(\d+)\\sqrt\{429\}\}\{(\d+)\+(\d+)\\sqrt\{429\}\}\\right\)\^2", proof)
    plain = re.findall(r"\(\((\d+)\+(\d+)\*sqrt\(429\)\)/\((\d+)\+(\d+)\*sqrt\(429\)\)\)\^2", findings)
    need(len(surd) == 1 and surd == plain and tuple(map(int, surd[0])) == BASE, "upper base in both files", "document")
    c3 = "%d/%d" % (C3.numerator, C3.denominator)
    need(c3 in findings and "\\frac{%d}{%d}" % (C3.numerator, C3.denominator) in proof, "78-vertex base in both files", "document")
    need("[425/157," in findings and "\\frac{425}{157}\\le q\\le\\beta" in proof, "lower base in both files", "document")

    # every decimal followed by an ellipsis must be a truncation of a value listed here
    lo, hi = F(0), F(1)
    for _ in range(170):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if mid ** 4 + mid <= 1 else (lo, mid)
    fourth = Iv(8).root().root()                       # 2^(3/4)
    tau = fourth - Iv(1)
    a, b = 26 ** 3, 18 ** 3
    cross = Iv((a - tau.hi * (a + b)) / (b * (2 * tau.hi - 1)), (a - tau.lo * (a + b)) / (b * (2 * tau.lo - 1)))

    def growth(o, c):
        z = Iv(F(2 * o, c))
        return (Iv(3) + z + ((Iv(1) + z) * (Iv(5) + z)).root()) / Iv(2) * Iv(c * c)

    alpha = growth(549568, 713264) / growth(924176, 1199080)
    alpha = Iv(8) * alpha * alpha
    phi61 = Iv(F(8 * 16270169344 ** 2, 46017455680 ** 2))
    g61, c0, c1 = leaf["G61"], leaf["C0"], leaf["C1"]
    known = [phi61, Iv(fam[0]), Iv(fam[1]), Iv(fam[2]), alpha, Iv(lo, hi), fourth, tau, cross, Iv(8).root(), beta, half, zero,
             Iv(LOWER), Iv(F(49270133, 17431610)), Iv(C3), Iv(F(1970, 1241)), Iv(F(a, a + b)), Iv(F(a + b, a + 3 * b)),
             Iv(F(11, 4) * F(1241, 1970) ** 2)] + [Iv(F(*v)) for v in want.values()] \
        + [Iv(x) for steps in (g61, c0, c1) for step in steps for x in step[:2]]
    total = 0
    for name, text, pattern in (("proof", proof, r"(\d+\.\d+)(?:\\ldots|\u2026|\.\.\.)"), ("findings", findings, r"(\d+\.\d+)\.\.\.")):
        for string in re.findall(pattern, text):
            need(any(truncated(string, v) for v in known), "decimal %s in %s" % (string, name), "document")
            total += 1
    need(F(1241, 1970) ** 2 * F(11, 4) == F(16940891, 15523600) and "16940891/15523600" in proof, "block base", "document")
    print("    tables, edge lists, window and %d truncated decimals agree" % total)


# ---------------------------------------------------------------- 11. controls
def rejected(fn, reason):
    """Run fn as a probe; True if it fails with the expected message."""
    PROBE["on"] = True
    try:
        fn()
    except AssertionError as err:
        return reason in str(err)
    finally:
        PROBE["on"] = False
    return False


def check_controls(proof):
    print("[11] named graphs and injected faults")
    c5 = circulant(5, (1,))
    cases = [("C5", c5), ("K44", bipartite(4, 4)), ("K5", clique(5)), ("C7(1,2)", circulant(7, (1, 2))),
             ("C9(1,2)", circulant(9, (1, 2))), ("C10(1,3)", circulant(10, (1, 3))), ("K55", bipartite(5, 5)),
             ("K77", bipartite(7, 7)), ("K7", clique(7)), ("K8", clique(8))]
    for m in range(1, 12):
        cases.append(("star%d" % m, bipartite(1, m)))
    for m in range(5, 11):
        g = clique(m)
        g.join((0, g.new()[0]))
        cases.append(("K%d+leaf" % m, g))
        cases.append(("K%d-e" % m, near_clique(m)))
    need(len({(len(g.nb), tuple(g.edges())) for _, g in cases}) == len(cases), "named graphs are distinct")
    for name, g in cases:
        d, i = definition_DI(g)
        s = g.stats()[2]
        need((d, i) == DI(g) == branch_DI(g), "named counters " + name)
        p = phi2(d, i, s)
        need(p <= 1 and (p == 1) == (set(g.degrees()) == {4}), "named graph " + name)
        need(repaired(d, i, s), "repaired inequality " + name)
    need(definition_DI(c5) == (1, 11), "C5 values")
    print("    Phi<=1 on %d distinct named graphs, equality exactly on the 4-regular ones" % len(cases))

    text = adjacency_text(proof)
    g61 = parse_adj(text)
    built = double_ended("J").edges()
    good = (61, 119, -6, 16270169344, 46017455680)

    def moved_leaf():
        e = g61.edges()
        e.remove((0, 2))
        big_check(from_edges(61, e + [(2, 29)]), good)

    def table_with(old, new):
        def run():
            if text.count(old) != 1:
                raise ValueError("fault does not apply")
            need(parse_adj(text.replace(old, new)).edges() == built, "table differs from construction", "document")
        return run

    ratio = 3 + 2 * F(549568, 713264)
    faults = [
        ("loop", lambda: from_edges(3, [(1, 1)]), "not a simple graph"),
        ("double edge", lambda: from_edges(3, [(0, 1), (1, 0)]), "not a simple graph"),
        ("moved leaf", moved_leaf, "connected with degrees 1 and 4"),
        ("missing edge", lambda: big_check(from_edges(61, [x for x in g61.edges() if x != (1, 54)]), good), "connected with degrees 1 and 4"),
        ("one-sided table entry", table_with("0:2,3,11,19 ", "0:2,3,11,20 "), "symmetric"),
        ("dropped table row", table_with("29:27 ", ""), "each label occurs once"),
        ("repeated neighbour", table_with("2:0 ", "2:0,0 "), "adjacency entries"),
        ("consistent but different table", table_with("0:2,3,11,19   1:3,11,19,54   2:0 ", "0:3,11,19   1:2,3,11,19,54   2:1 "),
         "table differs from construction"),
        ("D4 off by one", lambda: big_check(g61, good[:3] + (good[3] + 1, good[4])), "counts"),
        ("i off by one", lambda: big_check(g61, good[:4] + (good[4] - 1,)), "counts"),
        ("wrong surplus", lambda: big_check(g61, (61, 119, -5) + good[3:]), "size"),
        ("Phi>1 at 54 vertices", lambda: need(phi2(1093996288, 3113800384, -6) > 1, "54 vertices"), "54 vertices"),
        ("repaired inequality at K6", lambda: need(repaired(22, 7, 6), "K6 repaired"), "K6 repaired"),
        ("ratio bound too big", lambda: need(F(431, 100) ** 2 - ratio * F(431, 100) + 1 <= 0, "ratio too big"), "ratio too big"),
        ("K6+K2 connected", lambda: need(from_edges(8, clique(6).edges() + [(6, 7)]).connected(), "K6+K2 connected"), "K6+K2 connected"),
        ("leaf at degree 3 keeps D4", lambda: need(definition_DI(bipartite(1, 3))[0] == definition_DI(bipartite(1, 4))[0], "leaf invariance"),
         "leaf invariance"),
        ("rounded-up decimal", lambda: need(truncated("1.0913", Iv(F(16940891, 15523600))), "rounded decimal", "document"), "rounded decimal")]
    for name, fn, reason in faults:
        need(rejected(fn, reason), "fault accepted: " + name, "control")
    print("    %d injected faults, each rejected for the expected reason" % len(faults))


def check_source():
    nodes = list(ast.walk(ast.parse(read_text(os.path.basename(__file__)))))
    real = "flo" + "at"
    need(not any(isinstance(x, ast.Assert) for x in nodes), "no assert statement", "source")
    need(not any(isinstance(x, ast.Constant) and type(x.value).__name__ == real for x in nodes), "no floating literal", "source")
    need(not any(isinstance(x, ast.Name) and x.id == real for x in nodes), "no conversion to floating point", "source")


def summary(findings):
    line = "%d mathematical (%d sites), %d document (%d sites), %d source, %d fault controls" % (
        CALLS["math"], len(SITES["math"]), CALLS["document"], len(SITES["document"]), CALLS["source"], CALLS["control"])
    print("ALL CHECKS PASSED. Evaluated assertions: " + line)
    print("inside the faults, tallied apart: %d calls false as intended, %d true before the failure" % (PROBE["false"], PROBE["true"]))
    if line not in " ".join(findings.split()):
        raise AssertionError("FINDINGS.md reports a different breakdown")


def main():
    proof, findings = read_text("PROOF_FULL_K4_TALETSKII.md"), read_text("FINDINGS.md")
    check_source()
    check_cliques()
    check_general_k(proof)
    small = check_exhaustive()
    check_witness(proof)
    check_family()
    check_bounds()
    check_blocks()
    leaf = check_leaves(small, proof)
    check_documents(proof, findings, leaf, *check_bases())
    check_controls(proof)
    summary(findings)


if __name__ == "__main__":
    main()
