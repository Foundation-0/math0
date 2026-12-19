"""Exact oracle for the Lorentzian causal-reconstruction saturation law.

Standard library only; exact `int` and `Fraction` arithmetic,
no floating point, no bare `assert`.  Run with `python3 -I -B`.

Sections
  1. Exhaustive check, for four fixed point configurations (1+1, 1+2, a planar
     family inside 3 spatial coordinates, and a genuinely 3-dimensional one),
     over all 729 edge-type masks on the six pairs of four events:
       normalisation, cost identity, pointwise doubling identity, a
       max-flow computation of the fixed-orientation separation, the promise
       value B, the saturation law Delta(k) = min{A+k, B} and minimum redundancy.
  2. Error-and-erasure channel criterion.
  3. 1+1 realisation of every graph (h_i = 1, p_i = i/(n+1)), B = three-terminal
     multiway cut for comparison-only graphs, and mixed graphs with B < A.
  4. The switching-triangle plateau.
  5. Negative controls: mutations of the oracle that must be rejected, then
     literal arithmetic sanity controls (these do not run the oracle).
"""
from fractions import Fraction as F
from itertools import product


def check(ok, why):
    if not ok:
        raise RuntimeError(why)


def words(n, b):
    return product(range(b), repeat=n)


class Mut:
    """Switches for deliberately broken oracles (all False = the real oracle)."""
    def __init__(self, *on):
        self.on = set(on)

    def __contains__(self, k):
        return k in self.on


NONE = Mut()


def sqdist(P, i, j):
    return sum((x - y) ** 2 for x, y in zip(P[i], P[j]))


def arrow(dt, D, mut=NONE):
    hit = dt * dt > D if "open-cone" in mut else dt * dt >= D
    return ((dt > 0) - (dt < 0)) if hit else 0


def raw(s, i, j, m, h, P, mut=NONE):
    dt = (2 * s[i] - 1) * h[i] - (2 * s[j] - 1) * h[j]
    D = sqdist(P, i, j)
    return dt * dt - D if m else arrow(dt, D, mut)


def normal(i, j, m, h, P, mut=NONE):
    """Normalised edge (a, b, is_interval); vertex 0 is the anchor r."""
    if m:
        return (i, j, 0) if "interval-as-arrow" in mut else (i, j, 1)
    D = sqdist(P, i, j)
    outer = (h[i] + h[j]) ** 2
    if (D >= outer) if "closed-outer" in mut else (D > outer):
        return (i, j, 0) if "loop-kept" in mut else (0, 0, 0)
    inner = (h[i] - h[j]) ** 2
    if h[i] != h[j] and ((D < inner) if "open-inner" in mut else (D <= inner)):
        if "anchor-dropped" in mut:
            return (i, j, 0)
        return (0, i if h[i] > h[j] else j, 0)
    return (i, j, 0)


def kind(i, j, h, P):
    """Which normalisation branch a comparison edge falls in."""
    D = sqdist(P, i, j)
    if D > (h[i] + h[j]) ** 2:
        return "loop"
    if h[i] != h[j] and D <= (h[i] - h[j]) ** 2:
        return "anchor"
    return "switch"


def binary(G, x):
    return sum(x[i] != x[j] for i, j, m in G)


def triple(G, c, mut=NONE):
    return sum((bool(c[i]) != bool(c[j])) if (m and "interval-as-arrow" not in mut)
               else (c[i] != c[j]) for i, j, m in G)


def twice(G, s, x):
    return sum(2 * (x[i] != x[j]) if m or s[i] == s[j]
               else (x[i] != x[j]) + x[i] + x[j] for i, j, m in G)


def maxflow(n, cap, src, dst):
    """Integer Edmonds-Karp on a symmetric capacity matrix."""
    res = [row[:] for row in cap]
    total = 0
    while True:
        prev = {src: None}
        queue = [src]
        for a in queue:
            for b in range(n):
                if b not in prev and res[a][b] > 0:
                    prev[b] = a
                    queue.append(b)
        if dst not in prev:
            return total
        path, b = [], dst
        while prev[b] is not None:
            path.append((prev[b], b))
            b = prev[b]
        f = min(res[a][b] for a, b in path)
        for a, b in path:
            res[a][b] -= f
            res[b][a] += f
        total += f


def capacities(G, s):
    cap = [[0] * 4 for _ in range(4)]
    for i, j, m in G:
        if i == j:
            continue
        if m or s[i] == s[j]:
            cap[i][j] += 2
            cap[j][i] += 2
        else:
            for a, b in ((i, j), (i, 0), (j, 0)):
                if a != b:
                    cap[a][b] += 1
                    cap[b][a] += 1
    return cap


E = [(i, j) for i in range(4) for j in range(i + 1, 4)]
S = [(1,) + z for z in words(3, 2)]
X = [(0,) + z for z in words(3, 2) if z[0] != z[1]]
C = [(0, 1, 2, z) for z in range(3)]

# (heights, points) in units of 1/3.
line = ((2, 2, 2, 2), ((0,), (1,), (2,), (3,)))
plane = ((3, 2, 1, 1), ((0, 0), (1, 0), (1, 3), (6, 0)))
flat = ((1, 2, 2, 4), ((0, 0, 0), (1, 0, 0), (1, 0, 0), (1, 2, 0)))
# four affinely independent points: a genuine 1+3 configuration.
space = ((1, 2, 1, 1), ((0, 0, 0), (0, -1, 0), (2, 0, 0), (0, 1, 1)))
FAMILIES = (("1+1", line), ("1+2", plane), ("flat-in-3", flat), ("1+3", space))


def suite(H, points, mut=NONE, stats=None):
    """Run the section-1 checks on one configuration; raise on the first failure."""
    h = [F(z, 3) for z in H]
    P = [[F(z, 3) for z in row] for row in points]
    Q = {s: raw(s, 1, 2, 0, h, P, mut) for s in S}
    check(set(Q.values()) == {-1, 0, 1}, "target")
    obs = {(s, i, j, m): raw(s, i, j, m, h, P, mut)
           for s in S for i, j in E for m in (0, 1)}
    graphs = pairs_seen = flows = mixed_below = 0
    for mask in words(6, 3):
        L = [(i, j, z - 1) for (i, j), z in zip(E, mask) if z]
        G = [normal(i, j, m, h, P, mut) for i, j, m in L]
        A = min(binary(G, x) for x in X)
        B = min(triple(G, c, mut) for c in C)
        mixed_below += (B < A) and any(m for _, _, m in L)
        pairs = []
        for s in S:
            for t in S:
                n = sum(obs[(s,) + e] != obs[(t,) + e] for e in L)
                c = [i - j for i, j in zip(s, t)]
                x = list(map(abs, c))
                check(n == triple(G, c, mut) and 2 * n == twice(G, s, x), "cost")
                change = x[1] != x[2] if not Q[s] else bool(x[1] or x[2])
                check((Q[s] != Q[t]) == change, "pointwise")
                if change:
                    bit = obs[s, 1, 2, 1] != obs[t, 1, 2, 1]
                    pairs.append((n, bit))
                pairs_seen += 1
        # Fixed-orientation separation Delta_s against a max-flow computation.
        for s in S:
            delta_s = min(n for (s2, t2, n) in
                          ((s, t, sum(obs[(s,) + e] != obs[(t,) + e] for e in L))
                           for t in S) if Q[s] != Q[t2])
            cap = capacities(G, s)
            lam = (maxflow(4, cap, 1, 2) if s[1] == s[2]
                   else min(maxflow(4, cap, 0, 1), maxflow(4, cap, 0, 2)))
            check(lam == 2 * delta_s, "maxflow")
            flows += 1
        check(min(n for n, b in pairs if not b) == B, "promise")
        for k in range(5):
            delta = min(n + k * b for n, b in pairs)
            check(delta == min(A + k, B), "uniform")
            for T in range(8):
                check((delta > T) == (B > T and k >= max(0, T + 1 - A)), "copies")
        graphs += 1
    if stats is not None:
        stats.update(graphs=graphs, pairs=pairs_seen, flows=flows,
                     mixed_below=mixed_below,
                     kinds=sorted({kind(i, j, h, P) for i, j in E}))


def attempt(H, points, mut):
    try:
        suite(H, points, mut)
    except RuntimeError as e:
        return str(e)
    return None


# 1. exhaustive families --------------------------------------------------
count = graphs = flows = mixed_below = 0
all_kinds = set()
for name, (H, points) in FAMILIES:
    st = {}
    suite(H, points, NONE, st)
    count += st["pairs"]
    graphs += st["graphs"]
    flows += st["flows"]
    mixed_below += st["mixed_below"]
    all_kinds |= set(st["kinds"])
    print("family", name, "graphs", st["graphs"], "branches", *st["kinds"])
check(all_kinds == {"loop", "anchor", "switch"}, "branches")
check(set(kind(i, j, *[[F(z, 3) for z in space[0]],
                       [[F(z, 3) for z in r] for r in space[1]]])
          for i, j in E) == {"loop", "anchor", "switch"}, "1+3-branches")
print("graphs", graphs, "ordered pairs", count, "k-tests", 5 * graphs,
      "maxflow checks", flows)

# 2. error-and-erasure channel ---------------------------------------------
# Enumerate disagreements only. An equal coordinate can be left intact.
tests = 0
for n in range(7):
    costs = [(w.count(1) + w.count(2), w.count(0) + w.count(2), w.count(3))
             for w in words(n, 4)]
    for a, b, d in words(3, 4):
        possible = any(i <= a and j <= b and k <= d for i, j, k in costs)
        check(possible == (n <= a + b + d), "channel")
        tests += 1
print("channel tests", tests)

# 3. realisation, multiway cut, mixed graphs with B < A -----------------------
# 1+1 realisation: h_i = 1, p_i = i/(n+1).  Every pair is a switching edge,
# because (i-j)^2/(n+1)^2 < 4 = (h_i+h_j)^2 and h_i = h_j (no dominance).
realised = 0
for n in range(2, 13):
    h = [F(1)] * n
    P = [[F(i, n + 1)] for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            check(normal(i, j, 0, h, P) == (i, j, 0)
                  and normal(i, j, 1, h, P) == (i, j, 1), "realise-1+1")
            realised += 1
print("1+1 realised pairs", realised)

# B equals the three-terminal multiway cut (r, u, v) when M is empty.
V5 = [(i, j) for i in range(5) for j in range(i + 1, 5)]


def multiway(G):
    best = None
    for rest in product(range(3), repeat=2):          # terminals r=0, u=1, v=2
        lab = (0, 1, 2) + rest
        cost = sum(lab[i] != lab[j] for i, j in G)
        best = cost if best is None or cost < best else best
    return best


graphs5 = 0
for mult in product(range(2), repeat=len(V5)):
    G = [e for e, z in zip(V5, mult) if z]
    G1 = [(i, j, 0) for i, j in G]
    b = min(triple(G1, (0, u, 3 - u) + rest)
            for u in (1, 2) for rest in product(range(3), repeat=2))
    check(b == multiway(G), "multiway")
    graphs5 += 1
print("multiway-cut graphs", graphs5)

# Mixed graphs with B < A: one interval edge (u,v) has A = 1 and B = 0.
Gmix = [(1, 2, 1)]
check(min(binary(Gmix, x) for x in X) == 1 and min(triple(Gmix, c) for c in C) == 0,
      "mixed")
check(mixed_below > 0, "mixed-exhaustive")
print("mixed graphs with B<A in the exhaustive scan", mixed_below)

# 4. plateau (the 1+1 family) ---------------------------------------------------------------
h = [F(z, 3) for z in line[0]]
P = [[F(z, 3) for z in row] for row in line[1]]
Q = {s: raw(s, 1, 2, 0, h, P) for s in S}
G = [(0, 1, 0)] * 2 + [(0, 2, 0)] * 3 + [(1, 2, 0)]
A = min(binary(G, x) for x in X)
B = min(triple(G, c) for c in C)
law = [min(A + k, B) for k in range(6)]
check(law == [3, 4, 5, 6, 6, 6], "plateau")
direct = [(sum(raw(s, i, j, m, h, P) != raw(t, i, j, m, h, P) for i, j, m in G),
           raw(s, 1, 2, 1, h, P) != raw(t, 1, 2, 1, h, P))
          for s in S for t in S if Q[s] != Q[t]]
check(law == [min(n + k * b for n, b in direct) for k in range(6)], "direct")
print("A", A, "B", B, "distances", *law)

# 5. negative controls ---------------------------------------------------------
MUTATIONS = {
    "open-cone": "cost",            # null boundary of the cone dropped (dt^2 > D)
    "closed-outer": "cost",         # outer null boundary treated as loop
    "open-inner": "cost",           # inner null boundary treated as switching
    "interval-as-arrow": "cost",    # interval edge read as a directed comparison
    "loop-kept": "cost",            # out-of-cone pair not collapsed to a loop
    "anchor-dropped": "cost",       # dominated pair not coupled to the anchor
}
for name, why in MUTATIONS.items():
    caught = [fam for fam, (H, pts) in FAMILIES if attempt(H, pts, Mut(name)) == why]
    check(caught, "accepted mutation " + name)
    print("rejected mutation", name, "caught by", *caught)


def reject(name, claim):
    check(not claim, "accepted " + name)
    print("rejected sanity", name)


# Literal arithmetic sanity controls: these do NOT run the oracle on mutated input.
reject("outer-null-lost", arrow(2 + 1, 9) == 0)
reject("inner-null-switches", arrow(2 - 1, 1) == 0)
reject("coincidence-directed", arrow(0, 0) != 0)
reject("zero-height-parity", (0 - 2) ** 2 != (0 + 2) ** 2)
reject("unknown-calibration", arrow(-2 - 4, 25) == arrow(6 - 4, 25)
       or (-2 - 2) ** 2 != (6 - 2) ** 2)
reject("unknown-projection", arrow(0, 1) != arrow(2, 9)
       or arrow(2, 1) == arrow(0, 1))
s = (1, 1, 0, 0)
t = tuple(1 - i for i in s)
reject("unanchored-unique", Q[s] == raw(t, 1, 2, 0, h, P)
       or any(raw(s, i, j, 1, h, P) != raw(t, i, j, 1, h, P) for i, j in E))
reject("grouped-faults", min(binary([(0, 1, 0), (0, 2, 0), (1, 2, 0)], x)
                             for x in X) == A)
reject("binary-only", A == B)
reject("no-saturation", law[-1] == A + 5)
reject("interval-as-arrow", triple([(1, 2, 1)], C[0]) == 1)
reject("weak-threshold", not any(w.count(1) <= 1 and w.count(0) <= 1
                                 and w.count(3) <= 1 for w in words(A, 4) if 2 not in w))
