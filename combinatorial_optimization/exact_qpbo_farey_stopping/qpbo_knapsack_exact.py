"""Exact signed-graph QPBO with one knapsack constraint.

    min f(x) = sum c_i x_i + sum w_ij x_i x_j   s.t.  sum a_i x_i <= B,  x in {0,1}^n

All arithmetic is int / fractions.Fraction.  Pipeline:
  1. roof dual rho(lambda) of L(x,lambda) = f(x) + lambda (a.x - B) by one Dinic min cut
     on the 2n-node doubled network (strong labels = least minimiser);
  2. exact breakpoints of the concave piecewise-linear lambda -> rho(lambda);
  3. gap-certified fixing: x_i = v is imposed only when rho(lambda | x_i = 1-v) beats the
     incumbent.  Raw persistency of L(.,lambda) is NOT used to fix (it is unsound for the
     constrained problem; see `label_transfer_trap`);
  4. branch and bound over the unfixed variables only.
Independent oracles: Gray-code brute force (n <= 18) and a band+hub budget DP (any n).
"""
from fractions import Fraction
from itertools import product
import random
import time


class Instance:
    def __init__(self, c, edges, a, B):
        self.n = len(c)
        self.c = list(c)
        self.a = list(a)
        self.B = B
        self.edges = {}
        for (i, j), w in edges.items():
            if i == j or not (0 <= i < self.n and 0 <= j < self.n):
                raise ValueError("bad edge")
            key = (min(i, j), max(i, j))
            self.edges[key] = self.edges.get(key, 0) + w
        self.edges = {e: w for e, w in self.edges.items() if w != 0}
        if len(self.a) != self.n or any(t <= 0 for t in self.a) or B < 0:
            raise ValueError("need a_i > 0 and B >= 0")
        for t in self.c + self.a + [B] + list(self.edges.values()):
            if type(t) is not int:
                raise ValueError("integer data required (scale rationals first)")
        self.adj = [[] for _ in range(self.n)]
        for (i, j), w in self.edges.items():
            self.adj[i].append((j, w))
            self.adj[j].append((i, w))

    def f(self, x):
        return (sum(ci for ci, xi in zip(self.c, x) if xi)
                + sum(w for (i, j), w in self.edges.items() if x[i] and x[j]))

    def weight(self, x):
        return sum(ai for ai, xi in zip(self.a, x) if xi)


# ---------------------------------------------------------------- max flow
class Dinic:
    def __init__(self, n):
        self.n = n
        self.head = [[] for _ in range(n)]
        self.to = []
        self.cap = []

    def add(self, u, v, cap):
        self.head[u].append(len(self.to))
        self.to.append(v)
        self.cap.append(cap)
        self.head[v].append(len(self.to))
        self.to.append(u)
        self.cap.append(0)

    def reach(self, s, blocked=None):
        seen = set() if blocked is None else set(blocked)
        if s in seen:
            return seen
        seen.add(s)
        stack = [s]
        while stack:
            u = stack.pop()
            for e in self.head[u]:
                v = self.to[e]
                if self.cap[e] > 0 and v not in seen:
                    seen.add(v)
                    stack.append(v)
        return seen

    def maxflow(self, s, t):
        head, to, cap = self.head, self.to, self.cap
        flow = 0
        while True:
            level = [-1] * self.n
            level[s] = 0
            queue = [s]
            for u in queue:
                for e in head[u]:
                    v = to[e]
                    if cap[e] > 0 and level[v] < 0:
                        level[v] = level[u] + 1
                        queue.append(v)
            if level[t] < 0:
                return flow
            it = [0] * self.n
            path = []
            u = s
            while True:
                if u == t:
                    push = min(cap[e] for e in path)
                    flow += push
                    cut = None
                    for k, e in enumerate(path):
                        cap[e] -= push
                        cap[e ^ 1] += push
                        if cut is None and cap[e] == 0:
                            cut = k
                    u = to[path[cut] ^ 1]
                    del path[cut:]
                    continue
                advanced = False
                hu = head[u]
                while it[u] < len(hu):
                    e = hu[it[u]]
                    if cap[e] > 0 and level[to[e]] == level[u] + 1:
                        path.append(e)
                        u = to[e]
                        advanced = True
                        break
                    it[u] += 1
                if not advanced:
                    if u == s:
                        break
                    level[u] = -1
                    e = path.pop()
                    u = to[e ^ 1]


# ---------------------------------------------------------------- roof dual
class Roof:
    """Result of one roof-dual min cut.  value = rho(lambda); (F0, slope) is the supporting
    line rho(mu) <= F0 + mu*slope with equality at mu = lambda."""
    __slots__ = ("value", "F0", "slope", "strong", "weak", "half")


def restrict(inst, fixed):
    """Substitute fixed = {i: 0/1}.  Returns (free, const, c, edges, B_residual)."""
    free = [i for i in range(inst.n) if i not in fixed]
    const = 0
    c = {i: inst.c[i] for i in free}
    B = inst.B
    for i, v in fixed.items():
        if v:
            const += inst.c[i]
            B -= inst.a[i]
    edges = []
    for (i, j), w in inst.edges.items():
        fi, fj = i in fixed, j in fixed
        if fi and fj:
            if fixed[i] and fixed[j]:
                const += w
        elif fi:
            if fixed[i]:
                c[j] += w
        elif fj:
            if fixed[j]:
                c[i] += w
        else:
            edges.append((i, j, w))
    return free, const, c, edges, B


def roof_dual(inst, lam, fixed=None, want_weak=False):
    lam = Fraction(lam)
    p, q = lam.numerator, lam.denominator
    free, const, c, edges, B = restrict(inst, fixed or {})
    k = len(free)
    pos = {i: t for t, i in enumerate(free)}
    s, t = 2 * k, 2 * k + 1
    g = Dinic(2 * k + 2)
    # objective scaled by 2q; node value 1 <=> source side; u = pos, v = pos + k (v ~ 1 - x)
    un = [0] * (2 * k)
    base = 0
    for i in free:
        h = c[i] * q + p * inst.a[i]
        un[pos[i]] += h
        un[pos[i] + k] -= h
        base += h
    for i, j, w in edges:
        i, j, w = pos[i], pos[j], w * q
        if w < 0:
            un[i] += w                 # w u_i u_j = w u_i + |w| u_i (1-u_j)
            g.add(i, j, -w)
            un[j + k] -= w             # w (1-v_i)(1-v_j) = w - w v_j + |w| v_i (1-v_j)
            base += w
            g.add(i + k, j + k, -w)
        else:
            g.add(i, j + k, w)         # w u_i (1-v_j)
            g.add(j, i + k, w)         # w u_j (1-v_i)
    for y, h in enumerate(un):
        if h > 0:
            g.add(y, t, h)
        elif h < 0:
            g.add(s, y, -h)
            base += h
    flow = g.maxflow(s, t)
    r = Roof()
    r.value = Fraction(base + flow, 2 * q) + const - lam * B
    side = g.reach(s)
    r.strong = {}
    twice_x = {}
    for i in free:
        u, v = pos[i] in side, (pos[i] + k) in side
        if u and v:
            raise RuntimeError("least minimiser contains a (1,1) node")
        if u != v:
            r.strong[i] = 1 if u else 0
        twice_x[i] = int(u) + 1 - int(v)
    r.half = twice_x
    r.slope = Fraction(sum(inst.a[i] * h for i, h in twice_x.items()), 2) - B
    r.F0 = r.value - lam * r.slope
    r.weak = None
    if want_weak:
        cur = set(side)
        for i in free:
            if pos[i] in cur or pos[i] + k in cur:
                continue
            for root in (pos[i], pos[i] + k):
                cand = g.reach(root, cur)
                if t in cand or any(y + k in cand and y in cand for y in range(k)):
                    continue
                cur = cand
                break
        r.weak = {i: (1 if pos[i] in cur else 0) for i in free
                  if (pos[i] in cur) != (pos[i] + k in cur)}
    return r


def lambda_max(inst):
    best = 1
    for i in range(inst.n):
        m = -inst.c[i] - sum(min(0, w) for _, w in inst.adj[i])
        if m > 0:
            best = max(best, m // inst.a[i] + 1)
    return best


def sweep(inst, fixed=None):
    """All breakpoints of rho on [0, lambda_max] (Eisner-Severance).  Returns
    (points, lines, flows): lines[k] = (F0, slope) is active on [points[k], points[k+1]]."""
    lo, hi = Fraction(0), Fraction(lambda_max(inst))
    flows = [2]
    L, R = roof_dual(inst, lo, fixed), roof_dual(inst, hi, fixed)
    breaks = []
    stack = [((L.F0, L.slope), (R.F0, R.slope))]
    lines = {(L.F0, L.slope), (R.F0, R.slope)}
    while stack:
        A, C = stack.pop()
        if A == C:
            continue
        if A[1] <= C[1]:
            raise RuntimeError("supporting slopes not decreasing: dual not concave")
        mid = (C[0] - A[0]) / (A[1] - C[1])
        flows[0] += 1
        M = roof_dual(inst, mid, fixed)
        env = A[0] + mid * A[1]
        if M.value > env:
            raise RuntimeError("rho above a supporting line")
        if M.value == env:
            breaks.append(mid)
        else:
            m = (M.F0, M.slope)
            lines.add(m)
            stack.append((A, m))
            stack.append((m, C))
    pts = [lo] + sorted(b for b in set(breaks) if lo < b < hi) + [hi]
    ordered = []
    for u, v in zip(pts, pts[1:]):
        m = (u + v) / 2
        ordered.append(min(lines, key=lambda l: l[0] + m * l[1]))
    return pts, ordered, flows[0]


def dual_max(points, lines):
    """argmax and max of rho over lambda >= 0 (rho decreases beyond lambda_max)."""
    best = None
    for k, (F0, sl) in enumerate(lines):
        for lam in (points[k], points[k + 1]):
            v = F0 + lam * sl
            if best is None or v > best[1]:
                best = (lam, v)
    return best


# ---------------------------------------------------------------- primal side
def local_search(inst, x):
    """Repair to feasibility, then exact-improvement flips and swaps."""
    x = list(x)
    n, a, B = inst.n, inst.a, inst.B
    m = [inst.c[i] + sum(w for j, w in inst.adj[i] if x[j]) for i in range(n)]
    wt = inst.weight(x)

    def flip(i):
        nonlocal wt
        d = -1 if x[i] else 1
        x[i] ^= 1
        wt += d * a[i]
        for j, w in inst.adj[i]:
            m[j] += d * w

    while wt > B:
        i = max((i for i in range(n) if x[i]), key=lambda i: (Fraction(m[i], a[i]), a[i], i))
        flip(i)
    while True:
        best, move = 0, None
        for i in range(n):
            if x[i]:
                if -m[i] < best:
                    best, move = -m[i], (i,)
            elif wt + a[i] <= B and m[i] < best:
                best, move = m[i], (i,)
        ones = [i for i in range(n) if x[i]]
        for i in ones:
            nb = dict(inst.adj[i])
            for j in range(n):
                if not x[j] and wt - a[i] + a[j] <= B:
                    d = -m[i] + m[j] - nb.get(j, 0)
                    if d < best:
                        best, move = d, (i, j)
        if move is None:
            return x, inst.f(x)
        for i in move:
            flip(i)


def incumbent(inst, points):
    best = local_search(inst, [0] * inst.n)
    step = max(1, len(points) // 8)
    for lam in points[::step]:
        r = roof_dual(inst, lam)
        for up in (0, 1):
            x = [(r.half[i] + up) // 2 for i in range(inst.n)]
            cand = local_search(inst, x)
            if cand[1] < best[1]:
                best = cand
    return best


# ---------------------------------------------------------------- certified fixing
def certified_fix(inst, UB, lams, strict, fixed=None):
    """Fix x_i = v when rho(lam | x_i = 1-v) > UB for some lam in lams (strict: v holds in EVERY
    constrained optimum) or, with strict=False and integral f, when it is > UB - 1 (no strictly
    better solution has x_i = 1-v, so incumbent + residual search stays exact)."""
    fixed = dict(fixed or {})
    thr = UB if strict else UB - 1
    probes = 0
    changed = True
    while changed:
        changed = False
        for i in range(inst.n):
            if i in fixed:
                continue
            for bad in (1, 0):
                trial = dict(fixed)
                trial[i] = bad
                resid = inst.B - sum(inst.a[j] for j, v in trial.items() if v)
                excluded = resid < 0
                if not excluded:
                    for lam in lams:
                        probes += 1
                        if roof_dual(inst, lam, trial).value > thr:
                            excluded = True
                            break
                if excluded:
                    fixed[i] = 1 - bad
                    changed = True
                    break
        if len(fixed) == inst.n:
            break
    return fixed, probes


# ---------------------------------------------------------------- B&B on the free set only
class Residual:
    """Pre-built integer residual problem on the unfixed set U."""

    def __init__(self, inst, fixed, lam):
        free, const, c, edges, B = restrict(inst, fixed)
        lam = Fraction(lam)
        self.q, self.p = lam.denominator, lam.numerator
        deg = {i: 0 for i in free}
        for i, j, w in edges:
            deg[i] += abs(w)
            deg[j] += abs(w)
        self.order = sorted(free, key=lambda i: (-deg[i], i))
        pos = {i: t for t, i in enumerate(self.order)}
        self.k = len(free)
        self.c = [c[i] for i in self.order]
        self.a = [inst.a[i] for i in self.order]
        self.B, self.const = B, const
        self.later = [[] for _ in range(self.k)]
        for i, j, w in edges:
            u, v = sorted((pos[i], pos[j]))
            self.later[u].append((v, w))

    def solve(self, UB):
        """Best value < UB, or (UB, None, nodes).  Depth-first with an exact Lagrangian bound
        at fixed lambda: each remaining i pays min(0, q m_i + p a_i + q*sum negative weights
        to remaining earlier neighbours)."""
        k, a, q, p, later = self.k, self.a, self.q, self.p, self.later
        m = list(self.c)
        neg = [0] * k
        for u in range(k):
            for v, w in later[u]:
                if w < 0:
                    neg[v] += w
        x = [0] * k
        best, best_x, nodes = UB, None, 0

        def rec(d, val, B):
            nonlocal best, best_x, nodes
            nodes += 1
            if d == k:
                if val < best:
                    best, best_x = val, list(x)
                return
            lb = q * val - p * B
            for i in range(d, k):
                t = q * (m[i] + neg[i]) + p * a[i]
                if t < 0:
                    lb += t
            if lb > q * (best - 1):
                return
            for v, w in later[d]:
                if w < 0:
                    neg[v] -= w
            first = 1 if q * m[d] + p * a[d] < 0 else 0
            for val_d in (first, 1 - first):
                if val_d:
                    if a[d] <= B:
                        for v, w in later[d]:
                            m[v] += w
                        x[d] = 1
                        rec(d + 1, val + m[d], B - a[d])
                        x[d] = 0
                        for v, w in later[d]:
                            m[v] -= w
                else:
                    rec(d + 1, val, B)
            for v, w in later[d]:
                if w < 0:
                    neg[v] += w

        rec(0, self.const, self.B)
        return best, best_x, nodes


def solve(inst):
    pts, lines, flows = sweep(inst)
    lam, dual = dual_max(pts, lines)
    x, UB = incumbent(inst, pts)
    raw = roof_dual(inst, lam, want_weak=True)
    k = pts.index(lam)
    lams = [lam] + [pts[t] for t in (k - 1, k + 1) if 0 <= t < len(pts)]
    strict_fix, probes1 = certified_fix(inst, UB, lams, True)
    fixed, probes2 = certified_fix(inst, UB, lams, False, strict_fix)
    res = Residual(inst, fixed, lam)
    t0 = time.perf_counter_ns()
    val, sol, nodes = res.solve(UB)
    t1 = time.perf_counter_ns()
    if sol is not None:
        x = [0] * inst.n
        for i, v in fixed.items():
            x[i] = v
        for i, v in zip(res.order, sol):
            x[i] = v
    if inst.f(x) != val or inst.weight(x) > inst.B:
        raise RuntimeError("returned solution does not certify its value")
    return {"value": val, "x": x, "lambda": lam, "dual": dual, "gap": val - dual,
            "breakpoints": len(pts) - 2, "flows": flows, "incumbent": UB,
            "raw_strong": raw.strong, "raw_weak": raw.weak,
            "strict": strict_fix, "fixed": fixed, "U": res.k, "nodes": nodes,
            "probes": probes1 + probes2, "bb_ns": t1 - t0, "residual": res}


# ---------------------------------------------------------------- oracles
def brute_force(inst, constrained=True):
    """Gray-code enumeration. Returns (min value, AND-mask, OR-mask over all optima)."""
    n = inst.n
    if n > 18:
        raise ValueError("oracle limited to n <= 18")
    m, x = list(inst.c), 0
    val = wt = 0
    best, land, lor = 0, 0, 0
    a, adj = inst.a, inst.adj
    B = inst.B if constrained else sum(a)
    for g in range(1, 1 << n):
        i = (g & -g).bit_length() - 1
        if x >> i & 1:
            x ^= 1 << i
            val -= m[i]
            wt -= a[i]
            for j, w in adj[i]:
                m[j] -= w
        else:
            x ^= 1 << i
            val += m[i]
            wt += a[i]
            for j, w in adj[i]:
                m[j] += w
        if wt <= B:
            if val < best:
                best, land, lor = val, x, x
            elif val == best:
                land &= x
                lor |= x
    return best, land, lor


def band_hub_dp(inst, hubs, b):
    """Exact optimum by DP over (last b band bits, budget used), outer loop over hub bits.
    O(2^h * n * 2^b * B).  Independent of every flow / bound routine above."""
    hubs = list(hubs)
    band = [i for i in range(inst.n) if i not in hubs]
    pos = {i: t for t, i in enumerate(band)}
    back = [[] for _ in band]
    hubw = [[] for _ in band]
    for (i, j), w in inst.edges.items():
        if i in pos and j in pos:
            u, v = sorted((pos[i], pos[j]))
            if v - u > b:
                raise ValueError("edge outside band")
            back[v].append((v - u - 1, w))
        elif i in pos:
            hubw[pos[i]].append((j, w))
        elif j in pos:
            hubw[pos[j]].append((i, w))
    mask = (1 << b) - 1
    best = None
    for bits in product((0, 1), repeat=len(hubs)):
        hv = dict(zip(hubs, bits))
        wt = sum(inst.a[i] for i in hubs if hv[i])
        if wt > inst.B:
            continue
        val = sum(inst.c[i] for i in hubs if hv[i])
        val += sum(w for (i, j), w in inst.edges.items() if hv.get(i) and hv.get(j))
        table = {(0, wt): val}
        for t, i in enumerate(band):
            ci = inst.c[i] + sum(w for h, w in hubw[t] if hv[h])
            gain = [ci + sum(w for d, w in back[t] if st >> d & 1) for st in range(1 << b)]
            new = {}
            ai = inst.a[i]
            for (st, used), v in table.items():
                key = (st << 1 & mask, used)
                if key not in new or v < new[key]:
                    new[key] = v
                if used + ai <= inst.B:
                    key = ((st << 1 | 1) & mask, used + ai)
                    nv = v + gain[st]
                    if key not in new or nv < new[key]:
                        new[key] = nv
            table = new
        cand = min(table.values())
        best = cand if best is None else min(best, cand)
    return best


def frustration(inst):
    """Min total |w| of edges whose deletion makes f switchable to submodular (n <= 12)."""
    if inst.n > 12:
        raise ValueError("small n only")
    best = None
    for y in range(1 << max(0, inst.n - 1)):
        t = 0
        for (i, j), w in inst.edges.items():
            same = (y >> i & 1) == (y >> j & 1)
            if (w > 0) == same:
                t += abs(w)
        best = t if best is None else min(best, t)
    return best


# ---------------------------------------------------------------- generators
def band_hub_instance(n, b, h, c_mag, w_mag, seed, p_neg=(1, 2), hub_every=3, a_max=9, tight=(2, 5)):
    """Band of width b on 0..n-h-1 plus h boundary hubs, each joined to every hub_every-th node."""
    rng = random.Random(seed)
    m = n - h
    edges = {}

    def weight():
        w = rng.randint(1, w_mag)
        return -w if rng.randrange(p_neg[1]) < p_neg[0] else w

    for i in range(m):
        for d in range(1, b + 1):
            if i + d < m:
                edges[(i, i + d)] = weight()
    for t in range(h):
        for i in range(t, m, hub_every):
            edges[(i, m + t)] = weight()
    c = [rng.randint(-c_mag, c_mag // 2) for _ in range(n)]
    a = [rng.randint(1, a_max) for _ in range(n)]
    B = sum(a) * tight[0] // tight[1]
    return Instance(c, edges, a, B), list(range(m, n)), b


def odd_cycle_trap(k, w=1, B=None):
    """Positive odd cycle C_{2k+1}, c = -w: roof dual labels nothing; gap is exactly w/2."""
    n = 2 * k + 1
    return Instance([-w] * n, {(i, (i + 1) % n): w for i in range(n)}, [1] * n,
                    n if B is None else B)


def label_transfer_trap():
    """Edgeless, n=3. At the dual optimum lambda*=1, x_1=x_2=0 are STRONGLY persistent for
    L(.,1), yet every constrained optimum has x_1 + x_2 = 1."""
    return Instance([-1, -1, -3], {}, [2, 2, 3], 2)


def nonmonotone_label():
    """Strong label of x_2 goes 0 -> 1 -> 0 as lambda increases (impossible if all w <= 0)."""
    return Instance([-4, -3], {(0, 1): 10}, [3, 1], 4)


def deceptive_hub(m):
    """Hub (last vertex) looks worst alone (c>0) but is synergistic with all m leaves; leaves
    repel each other in odd triangles. Greedy from 0 is locally stuck."""
    edges = {(i, m): -4 for i in range(m)}
    for i in range(m):
        edges[(i, (i + 1) % m)] = 3
        edges[(i, (i + 2) % m)] = 2
    return Instance([1] * m + [5], edges, [2] * m + [3], m + 3)


if __name__ == "__main__":
    for name, args in (("weak-coupling", (64, 2, 2, 20, 3, 7)), ("frustrated", (40, 2, 2, 4, 9, 7))):
        I, hubs, b = band_hub_instance(*args)
        r = solve(I)
        print(name, "n", I.n, "opt", r["value"], "dual", r["dual"], "lambda", r["lambda"],
              "gap", r["gap"], "breakpoints", r["breakpoints"], "strict-fixed", len(r["strict"]),
              "U", r["U"], "nodes", r["nodes"], "DP", band_hub_dp(I, hubs, b))
