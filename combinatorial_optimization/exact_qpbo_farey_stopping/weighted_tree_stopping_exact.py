"""Exact optimal selection / stopping on weighted rooted trees (Fraction arithmetic).

Convention: the root is in every S and has R(root)=1, so E_0 = 1.
Level policy: E_k = sum_{depth<=k} R(u),  T_k = V(M_k) + sum_{d<k} c_d  (T_0 = V_0).
"""
from fractions import Fraction
import heapq

F = Fraction


class Tree:
    """parent[0] = None, parent[v] < v; p[v] in (0,1] is the probability of edge parent[v]->v."""

    def __init__(self, parent, p):
        self.parent, self.p = list(parent), [F(1)] + [F(q) for q in p[1:]]
        self.n = len(self.parent)
        self.children = [[] for _ in range(self.n)]
        self.depth = [0] * self.n
        self.R = [F(1)] * self.n
        for v in range(1, self.n):
            u = self.parent[v]
            if not 0 <= u < v or not 0 < self.p[v] <= 1:
                raise ValueError("bad tree")
            self.children[u].append(v)
            self.depth[v] = self.depth[u] + 1
            self.R[v] = self.R[u] * self.p[v]
        self.height = max(self.depth)

    def is_path_model(self):
        """Children events disjoint possible: sum of child probabilities <= 1 everywhere."""
        return all(sum(self.p[v] for v in ch) <= 1 for ch in self.children)

    def levels(self):
        E, M = [], []
        for k in range(self.height + 1):
            lv = [v for v in range(self.n) if self.depth[v] == k]
            E.append((E[-1] if E else 0) + sum(self.R[v] for v in lv))
            M.append((M[-1] if M else 0) + len(lv))
        return E, M


def greedy(tree, M, weight=None, max_depth=None):
    """Frontier greedy: repeatedly add the available node of largest weight (default R)."""
    g = tree.R if weight is None else weight
    D = tree.height if max_depth is None else max_depth
    heap, S = [(-g[0], 0)], []
    while heap and len(S) < M:
        _, v = heapq.heappop(heap)
        S.append(v)
        if tree.depth[v] < D:
            for c in tree.children[v]:
                heapq.heappush(heap, (-g[c], c))
    return S


def rooted_subtrees(tree):
    """All connected subsets containing the root (exhaustive oracle)."""
    def below(v):
        acc = [frozenset([v])]
        for c in tree.children[v]:
            sub = below(c)
            acc = [a | b for a in acc for b in [frozenset()] + sub]
        return acc
    return below(0)


def greedy_is_exact(tree, weight, subtrees=None):
    """Is frontier greedy optimal for every M for these node weights?"""
    best = {}
    for S in subtrees or rooted_subtrees(tree):
        val = sum(weight[v] for v in S)
        if len(S) not in best or val > best[len(S)]:
            best[len(S)] = val
    return all(sum(weight[v] for v in greedy(tree, M, weight)) == b for M, b in best.items())


class Cost:
    """T(S) = V(|S|) + sum_{d < depth(S)} c_d; V piecewise linear through integer knots."""

    def __init__(self, knots, c):
        self.knots = [(m, F(v)) for m, v in knots]
        self.c = [F(t) for t in c]

    def V(self, M):
        ks = self.knots
        if M <= ks[0][0]:
            return ks[0][1]
        for (m0, v0), (m1, v1) in zip(ks, ks[1:]):
            if M <= m1:
                return v0 + (v1 - v0) * F(M - m0, m1 - m0)
        (m0, v0), (m1, v1) = ks[-2], ks[-1]
        return v1 + (v1 - v0) * F(M - m1, m1 - m0)

    def T(self, M, depth):
        return self.V(M) + sum(self.c[:depth], F(0))


def best_subtree(tree, cost):
    """max E/T over ALL rooted subtrees: greedy inside each depth cap, all sizes."""
    best = None
    for K in range(tree.height + 1):
        order = greedy(tree, tree.n, max_depth=K)
        E, depth = F(0), 0
        for M, v in enumerate(order, 1):
            E += tree.R[v]
            depth = max(depth, tree.depth[v])
            r = E / cost.T(M, depth)
            if best is None or r > best[0]:
                best = (r, M, depth)
    return best


# ---------------------------------------------------------------- level stopping
def ratios(E, T):
    return [e / t for e, t in zip(E, T)]


def global_stop(E, T):
    r = ratios(E, T)
    return r.index(max(r))


def myopic_stop(E, T):
    """First k with E_{k+1}-E_k <= E_k (T_{k+1}-T_k)/T_k, i.e. first non-increase of E/T."""
    for k in range(len(E) - 1):
        if (E[k + 1] - E[k]) * T[k] <= E[k] * (T[k + 1] - T[k]):
            return k
    return len(E) - 1


def literal_rule_stop(E, V, c_step):
    """The rule exactly as written in the brief: denominator V_0 + k c_step (V frozen at V_0)."""
    for k in range(len(E) - 1):
        if E[k + 1] - E[k] <= E[k] * (c_step + V[k + 1] - V[k]) / (V[0] + k * c_step):
            return k
    return len(E) - 1


def loss_factor(E, T):
    """kappa in the a-posteriori bound  best ratio <= kappa * myopic ratio."""
    k = myopic_stop(E, T)
    if k + 2 >= len(E):
        return F(1)
    e = [b - a for a, b in zip(E, E[1:])]
    d = [b - a for a, b in zip(T, T[1:])]
    if e[k] == 0:
        raise ValueError("zero gain")
    return max([F(1)] + [(e[j] / d[j]) / (e[k] / d[k]) for j in range(k + 1, len(e))])


def chain(p):
    """E_k along a single branch with edge probabilities p_1.."""
    E, R = [F(1)], F(1)
    for q in p:
        R *= F(q)
        E.append(E[-1] + R)
    return E


# ---------------------------------------------------------------- random (observed) profiles
def adaptive_optimum(types):
    """types = [(prob, E, T)]. Long-run throughput sum pi E / sum pi T, stopping depth may
    depend on the type. Dinkelbach iteration; exact and finite. Returns (lambda*, depths)."""
    lam = F(0)
    while True:
        ks = [max(range(len(E)), key=lambda k: (E[k] - lam * T[k], -k)) for _, E, T in types]
        new = throughput(types, ks)
        if new == lam:
            return lam, ks
        if new < lam:
            raise RuntimeError("Dinkelbach not monotone")
        lam = new


def throughput(types, ks):
    return (sum(q * E[k] for (q, E, _), k in zip(types, ks))
            / sum(q * T[k] for (q, _, T), k in zip(types, ks)))


def static_optimum(types):
    n = min(len(E) for _, E, _ in types)
    r = [throughput(types, [k] * len(types)) for k in range(n)]
    return max(r), r.index(max(r))


def static_matches_adaptive(types):
    """Exact criterion: the sets argmax_k (E - lambda* T) have a common element."""
    lam, _ = adaptive_optimum(types)
    common = None
    for _, E, T in types:
        g = [e - lam * t for e, t in zip(E, T)]
        s = {k for k, v in enumerate(g) if v == max(g)}
        common = s if common is None else common & s
    return bool(common)


def heavy_tail_types(N, v, eps=F(1, 2 ** 40)):
    """Type L (prob 1/(L(L+1)), last type takes the tail): p=1 for L-1 edges, then eps.
    Survival P(L>=j)=1/j; adaptive/static advantage grows without bound with v."""
    types = []
    for L in range(1, N + 1):
        q = F(1, L * (L + 1)) if L < N else F(1, N)
        types.append((q, chain([F(1)] * (L - 1) + [eps] * (N - L)), [F(v + k) for k in range(N)]))
    return types


# ---------------------------------------------------------------- named profiles
def two_type_profile():
    """Easy / hard branches, equal weight, c=1, V_0=4, depth <= 12."""
    T = [F(4 + k) for k in range(13)]
    return [(F(1, 2), chain([F(19, 20)] * 12), T),
            (F(1, 2), chain([F(1, 10)] + [F(9, 10)] * 11), T)]


if __name__ == "__main__":
    ty = two_type_profile()
    lam, ks = adaptive_optimum(ty)
    st, k = static_optimum(ty)
    own = [myopic_stop(E, T) for _, E, T in ty]
    print("two-type adaptive", lam, float(lam), ks, "static", st, float(st), k,
          "gain", float(lam / st), "per-type ratio rule", own, float(throughput(ty, own)))
    ht = heavy_tail_types(200, 20)
    lam, _ = adaptive_optimum(ht)
    st, k = static_optimum(ht)
    print("heavy tail N=200 v=20 adaptive", float(lam), "static", float(st), "K", k, "ratio", float(lam / st))
