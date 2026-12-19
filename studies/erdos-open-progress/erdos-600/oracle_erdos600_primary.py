#!/usr/bin/env python3
"""Primary exact-integer oracle for Erdős Problem #600 theorem suite.

Uses bitmask graph representation, exact integer arithmetic, and fractions.Fraction.
Zero floating-point comparisons in exact checks; zero bare asserts.
"""

from fractions import Fraction
from itertools import combinations


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"CHECK FAILED: {msg}")


class BitGraph:
    def __init__(self, n: int, adj: list[int] | None = None) -> None:
        self.n = n
        self.adj = [0] * n if adj is None else list(adj)
        require(len(self.adj) == n, "adj length mismatch")

    def add_edge(self, u: int, v: int) -> None:
        require(0 <= u < self.n and 0 <= v < self.n and u != v, "invalid edge")
        self.adj[u] |= 1 << v
        self.adj[v] |= 1 << u

    def has_edge(self, u: int, v: int) -> bool:
        return bool((self.adj[u] >> v) & 1)

    def deg(self, u: int) -> int:
        return self.adj[u].bit_count()

    def codeg(self, u: int, v: int) -> int:
        return (self.adj[u] & self.adj[v]).bit_count()

    def num_edges(self) -> int:
        total = sum(x.bit_count() for x in self.adj)
        require(total % 2 == 0, "odd degree sum")
        return total // 2

    def edges(self) -> list[tuple[int, int]]:
        out = []
        for u in range(self.n):
            mask = self.adj[u] >> (u + 1)
            v = u + 1
            while mask:
                lsb = mask & -mask
                off = lsb.bit_length() - 1
                out.append((u, v + off))
                mask ^= lsb
        return out

    def is_admissible(self, r: int) -> bool:
        require(r >= 2, "r must be >= 2")
        for u, v in self.edges():
            b = self.codeg(u, v)
            if b < 1 or b > r - 1:
                return False
        return True

    def clone_vertex(self, v: int, connect_twin: bool = False) -> "BitGraph":
        require(0 <= v < self.n, "invalid clone vertex")
        g = BitGraph(self.n + 1, self.adj + [0])
        w = self.n
        mask = self.adj[v]
        g.adj[w] = mask
        for u in range(self.n):
            if (mask >> u) & 1:
                g.adj[u] |= 1 << w
        if connect_twin:
            g.add_edge(v, w)
        return g

    def safe_delete(self, u: int, remove_e1: bool = True) -> tuple["BitGraph", int]:
        require(0 <= u < self.n, "invalid delete vertex")
        nu_mask = self.adj[u]
        e1_pairs: list[tuple[int, int]] = []
        if remove_e1:
            # Find edges xy inside N(u) with booksize == 1
            nbrs = [x for x in range(self.n) if (nu_mask >> x) & 1]
            for i in range(len(nbrs)):
                x = nbrs[i]
                for j in range(i + 1, len(nbrs)):
                    y = nbrs[j]
                    if self.has_edge(x, y) and self.codeg(x, y) == 1:
                        e1_pairs.append((x, y))
        # Build graph on n-1 vertices skipping u
        mapping = [i for i in range(self.n) if i != u]
        inv = {old: idx for idx, old in enumerate(mapping)}
        e1_set = {(min(x, y), max(x, y)) for x, y in e1_pairs}
        h = BitGraph(self.n - 1)
        for x, y in self.edges():
            if x == u or y == u:
                continue
            if (x, y) in e1_set:
                continue
            h.add_edge(inv[x], inv[y])
        return h, len(e1_pairs)

    def weighted_blowup(self, weights: list[int]) -> "BitGraph":
        require(len(weights) == self.n, "weights length mismatch")
        require(all(w >= 1 for w in weights), "weights must be >= 1")
        offsets: list[list[int]] = []
        cur = 0
        for w in weights:
            offsets.append(list(range(cur, cur + w)))
            cur += w
        h = BitGraph(cur)
        for u, v in self.edges():
            for ui in offsets[u]:
                for vj in offsets[v]:
                    h.add_edge(ui, vj)
        return h


def build_complete(k: int) -> BitGraph:
    g = BitGraph(k)
    for i in range(k):
        for j in range(i + 1, k):
            g.add_edge(i, j)
    return g


def build_disjoint_union(graphs: list[BitGraph]) -> BitGraph:
    total_n = sum(g.n for g in graphs)
    out = BitGraph(total_n)
    off = 0
    for g in graphs:
        for u, v in g.edges():
            out.add_edge(off + u, off + v)
        off += g.n
    return out


def build_k3_box_k3() -> BitGraph:
    verts = [(i, j) for i in range(3) for j in range(3)]
    g = BitGraph(9)
    for a in range(9):
        for b in range(a + 1, 9):
            if verts[a][0] == verts[b][0] or verts[a][1] == verts[b][1]:
                g.add_edge(a, b)
    return g


def build_gq22_kneser() -> BitGraph:
    """GQ(2,2) = srg(15, 6, 1, 3) as disjoint pairs in {0..5}."""
    verts = list(combinations(range(6), 2))
    g = BitGraph(15)
    for i in range(15):
        for j in range(i + 1, 15):
            if set(verts[i]).isdisjoint(verts[j]):
                g.add_edge(i, j)
    return g


def build_gq24_lines() -> BitGraph:
    """GQ(2,4) = srg(27, 10, 1, 5) as intersection graph of 27 lines on cubic surface."""
    verts = (
        [("a", i) for i in range(6)]
        + [("b", i) for i in range(6)]
        + [("c", i, j) for i in range(6) for j in range(i + 1, 6)]
    )
    g = BitGraph(27)

    def meets(u: tuple, v: tuple) -> bool:
        if u[0] > v[0]:
            u, v = v, u
        if u[0] == "a" and v[0] == "b":
            return u[1] != v[1]
        if u[0] in ("a", "b") and v[0] == "c":
            return u[1] in (v[1], v[2])
        if u[0] == "c" and v[0] == "c":
            return set(u[1:]).isdisjoint(v[1:])
        return False

    for i in range(27):
        for j in range(i + 1, 27):
            if meets(verts[i], verts[j]):
                g.add_edge(i, j)
    return g


def build_rs_3partite(N: int, ap3_free: list[int]) -> BitGraph:
    """Ruzsa-Szemeredi 3-partite locally linear graph from 3-AP-free set S subset [0..N-1]."""
    # Triangles: (a, a + s, a + 2s) in parts A=[0..N), B=[N..3N), C=[3N..6N)
    # Wait: use exact modular/non-wrapping coordinates: A in [0,N), B in [0,2N), C in [0,3N)
    # Every edge (a, a+s), (a+s, a+2s), (a, a+2s) determines (a, s) uniquely;
    # any extra triangle (a, b, c) forces b-a = s1, c-b = s2, c-a = 2*s3 => s1 + s2 = 2*s3 => s1=s2=s3!
    mA = N
    mB = 2 * N
    mC = 3 * N
    offB = mA
    offC = mA + mB
    g = BitGraph(mA + mB + mC)
    for a in range(N):
        for s in ap3_free:
            require(0 <= s < N, "s out of range")
            u = a
            v = offB + a + s
            w = offC + a + 2 * s
            g.add_edge(u, v)
            g.add_edge(v, w)
            g.add_edge(u, w)
    return g


def build_tensor_product(g: BitGraph, h: BitGraph) -> BitGraph:
    out = BitGraph(g.n * h.n)
    g_edges = g.edges()
    h_edges = h.edges()
    for u1, u2 in g_edges:
        for v1, v2 in h_edges:
            out.add_edge(u1 * h.n + v1, u2 * h.n + v2)
            out.add_edge(u1 * h.n + v2, u2 * h.n + v1)
    return out


def build_nonregular_star_of_cliques(r: int, k_leaves: int) -> BitGraph:
    """k_leaves copies of K_{r+1} sharing a single apex vertex 0 (F_r-admissible, non-regular!)."""
    n = 1 + k_leaves * r
    g = BitGraph(n)
    for t in range(k_leaves):
        clique = [0] + list(range(1 + t * r, 1 + (t + 1) * r))
        for i in range(len(clique)):
            for j in range(i + 1, len(clique)):
                g.add_edge(clique[i], clique[j])
    return g


def exact_Fr_small(n: int, r: int) -> int:
    """Exact F_r(n) by exhaustive search over all graphs on n <= 6 vertices."""
    require(n <= 6, "exhaustive search only for n <= 6")
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    best = 0
    for mask in range(1 << len(pairs)):
        if mask.bit_count() <= best:
            continue
        adj = [0] * n
        m_tmp = mask
        while m_tmp:
            lsb = m_tmp & -m_tmp
            idx = lsb.bit_length() - 1
            u, v = pairs[idx]
            adj[u] |= 1 << v
            adj[v] |= 1 << u
            m_tmp ^= lsb
        ok = True
        for u in range(n):
            rem = adj[u] >> (u + 1)
            v = u + 1
            while rem:
                lsb = rem & -rem
                off = lsb.bit_length() - 1
                b = (adj[u] & adj[v + off]).bit_count()
                if b < 1 or b > r - 1:
                    ok = False
                    break
                rem ^= lsb
            if not ok:
                break
        if ok:
            best = mask.bit_count()
    return best


def main() -> None:
    print("=== PRIMARY EXACT ORACLE FOR ERDOS PROBLEM #600 ===")

    # 1. Exact small-n table for F_r(n) (n=3..6, r=2..5)
    print("\n[1] Exhaustive exact F_r(n) for n=3..6, r=2..5:")
    small_F: dict[tuple[int, int], int] = {}
    for r in range(2, 6):
        row = []
        for n in range(3, 7):
            val = exact_Fr_small(n, r)
            small_F[(r, n)] = val
            row.append(f"n={n}:{val}")
        print(f"  r={r}: " + ", ".join(row))

    # Check Theorem 1 handshaking inequality on exact F_r(n): m * F_{r+1}(m+1) >= (m+2) * F_r(m)
    for r in range(2, 5):
        for m in range(3, 6):
            lhs = m * small_F[(r + 1, m + 1)]
            rhs = (m + 2) * small_F[(r, m)]
            require(lhs >= rhs, f"Twin-clone bound failed at r={r}, m={m}: {lhs} < {rhs}")
    # Check Theorem 2 2-blowup on exact F_2(3)=3 -> F_3(6) >= 4*3 = 12
    require(small_F[(3, 6)] >= 4 * small_F[(2, 3)], "2-blowup bound failed at m=3")
    require(small_F[(3, 6)] == 12, f"Expected F_3(6)=12, got {small_F[(3, 6)]}")
    # Check Theorem 4 triangle-density monotonicity: n * F_2(n-1) >= (n-3) * F_2(n)
    for n in range(4, 7):
        require(n * small_F[(2, n - 1)] >= (n - 3) * small_F[(2, n)], f"F_2 monotonicity failed at n={n}")
    print("  Exhaustive small-n checks PASSED (F_2(3..6)=3,3,6,6; F_3(3..6)=3,6,8,12).")

    # 2. Build test suite of F_r-admissible graphs
    gq22 = build_gq22_kneser()
    gq24 = build_gq24_lines()
    k3k3 = build_k3_box_k3()
    rs_graph = build_rs_3partite(5, [0, 1, 3, 4])  # 3-AP-free subset of {0..4}, size 4!
    star2 = build_nonregular_star_of_cliques(2, 5)  # 5 K_3's sharing vertex 0 (n=11, Delta=10, delta=2)
    star3 = build_nonregular_star_of_cliques(3, 5)  # 5 K_4's sharing vertex 0 (n=16, Delta=15, delta=3)
    star4 = build_nonregular_star_of_cliques(4, 5)  # 5 K_5's sharing vertex 0 (n=21, Delta=20, delta=4)

    test_cases = [
        ("K_3", 2, build_complete(3)),
        ("K_4", 3, build_complete(4)),
        ("K_5", 4, build_complete(5)),
        ("K_3 box K_3", 2, k3k3),
        ("GQ(2,2)", 2, gq22),
        ("GQ(2,4)", 2, gq24),
        ("RS(5,{0,1,3,4})", 2, rs_graph),
        ("Star5(K_3)", 2, star2),
        ("Star5(K_4)", 3, star3),
        ("Star5(K_5)", 4, star4),
        ("GQ(2,2)^(2)", 3, gq22.weighted_blowup([2] * 15)),
        ("GQ(2,2)^(3)", 4, gq22.weighted_blowup([3] * 15)),
        ("K_3 u K_4", 3, build_disjoint_union([build_complete(3), build_complete(4)])),
    ]

    # 3. Verify Theorem 1 (Twin Clone) & Theorem 4 (Safe Deletion + Non-Regular Gap Bound)
    print("\n[2] Verifying Theorem 1 (Twin Clone) & Theorem 4 (Safe Deletion + Non-Regular Gap):")
    for name, r, g in test_cases:
        require(g.is_admissible(r), f"{name} is not F_{r}-admissible")
        m_edges = g.num_edges()
        degs = [g.deg(v) for v in range(g.n)]
        delta_min = min(degs)
        delta_max = max(degs)

        # Theorem 1: clone EVERY vertex v in g
        for v in range(g.n):
            gp = g.clone_vertex(v, connect_twin=False)
            require(gp.n == g.n + 1, f"{name}: wrong vertex count after clone")
            require(gp.num_edges() == m_edges + degs[v], f"{name}: wrong edge count after clone")
            require(gp.is_admissible(r + 1), f"{name}: clone of v={v} failed F_{r+1}-admissibility")
        require(g.n * (m_edges + delta_max) >= (g.n + 2) * m_edges, f"{name}: handshaking bound failed")

        # Theorem 4: safe-delete EVERY vertex u in g
        sum_h_edges = 0
        for u in range(g.n):
            h, e1_cnt = g.safe_delete(u, remove_e1=True)
            require(h.n == g.n - 1, f"{name}: wrong vertex count after safe_delete")
            require(h.is_admissible(r), f"{name}: safe_delete({u}) failed F_{r}-admissibility")
            require(h.num_edges() == m_edges - degs[u] - e1_cnt, f"{name}: safe_delete edge count mismatch")
            require(2 * e1_cnt <= (r - 1) * degs[u], f"{name}: 2|E_1(u)| > (r-1)deg(u)")
            require(2 * h.num_edges() >= 2 * m_edges - (r + 1) * degs[u], f"{name}: safe_delete lower bound failed")
            sum_h_edges += h.num_edges()

            # Non-regular gap: clone max-degree vertex of h to return to n vertices
            h_degs = [h.deg(x) for x in range(h.n)]
            v_best = max(range(h.n), key=lambda x: h_degs[x])
            g_back = h.clone_vertex(v_best, connect_twin=False)
            require(g_back.n == g.n and g_back.is_admissible(r + 1), f"{name}: delete+clone failed")
            if degs[u] == delta_min:
                lhs_gap = 2 * (g_back.num_edges() - m_edges)
                rhs_gap = 2 * delta_max - (r + 1) * delta_min - 2 * r
                require(lhs_gap >= rhs_gap, f"{name}: non-regular gap inequality failed ({lhs_gap} < {rhs_gap})")

        if r == 2:
            # Exact identity: sum_u |E(H_u)| == (n - 3) * |E(G)|
            require(sum_h_edges == (g.n - 3) * m_edges, f"{name}: exact r=2 deletion sum identity failed")

        print(f"  {name:16s} (r={r}, n={g.n:2d}, m={m_edges:3d}, delta={delta_min:2d}, Delta={delta_max:2d}): Thm1 & Thm4 PASSED")

    # Confirm strictly positive same-n gap on Star5(K_{r+1}) via safe-delete + clone
    for name, r, g in [("Star5(K_3)", 2, star2), ("Star5(K_4)", 3, star3), ("Star5(K_5)", 4, star4)]:
        u_min = min(range(g.n), key=lambda x: g.deg(x))
        h, _ = g.safe_delete(u_min, remove_e1=True)
        v_max = max(range(h.n), key=lambda x: h.deg(x))
        gb = h.clone_vertex(v_max, connect_twin=False)
        gain = gb.num_edges() - g.num_edges()
        require(gain > 0, f"{name} expected strict positive same-n gain, got {gain}")
        print(f"  Same-n non-regular gain on {name}: +{gain} edges (m={g.num_edges()} -> {gb.num_edges()})")

    # 4. Verify Theorem 2 (Weighted Partial 2-Blowup & General k-Blowup)
    print("\n[3] Verifying Theorem 2 (Weighted Partial 2-Blowup & k-Blowup):")
    # Exact expectation over ALL C(9, t) subsets S of K_3 box K_3
    m0 = k3k3.n
    e0 = k3k3.num_edges()
    for t in range(0, m0 + 1):
        n_target = m0 + t
        total_edges = 0
        count = 0
        for S in combinations(range(m0), t):
            Sset = set(S)
            w = [2 if i in Sset else 1 for i in range(m0)]
            hs = k3k3.weighted_blowup(w)
            require(hs.n == n_target, "partial blowup vertex count mismatch")
            require(hs.is_admissible(3), f"K3xK3 partial blowup failed F_3 at t={t}")
            total_edges += hs.num_edges()
            count += 1
        avg = Fraction(total_edges, count)
        expected = Fraction(n_target * (n_target - 1) - 2 * (n_target - m0), m0 * (m0 - 1)) * e0
        require(avg == expected, f"Exact expectation mismatch at t={t}: {avg} != {expected}")
    print("  K_3 box K_3: ALL 512 weighted 2-blowups F_3-admissible & exact Fraction expectation identity verified!")

    # Concrete beat of GQ(2,2) (n=15: 51 > 45) and GQ(2,4) (n=27: 147 > 135)
    # K3xK3 (9 verts) with 3 vertices forming a triangle at weight 1, other 6 at weight 2 => 15 verts, 51 edges
    w15 = [1 if i in (0, 1, 2) else 2 for i in range(9)]
    b15 = k3k3.weighted_blowup(w15)
    require(b15.n == 15 and b15.is_admissible(3) and b15.num_edges() == 51, "n=15 blowup check failed")
    # GQ(2,2) (15 verts) with a triangle at weight 1, other 12 at weight 2 => 27 verts, 147 edges
    tri_gq22 = None
    for a, b in gq22.edges():
        common = gq22.adj[a] & gq22.adj[b]
        c = (common & -common).bit_length() - 1
        tri_gq22 = (a, b, c)
        break
    require(tri_gq22 is not None, "no triangle in GQ(2,2)")
    w27 = [1 if i in tri_gq22 else 2 for i in range(15)]
    b27 = gq22.weighted_blowup(w27)
    require(b27.n == 27 and b27.is_admissible(3) and b27.num_edges() == 147, "n=27 blowup check failed")
    print(f"  Beats GQ(2,2) on n=15: F_3(15) >= {b15.num_edges()} > 45 (+6)")
    print(f"  Beats GQ(2,4) on n=27: F_3(27) >= {b27.num_edges()} > 135 (+12)")

    # General k-blowup: F_{k+1}(km) >= k^2 F_2(m) for k=2,3,4 on K3, K3xK3, GQ(2,2), RS
    for name, g in [("K_3", build_complete(3)), ("K3xK3", k3k3), ("GQ(2,2)", gq22), ("RS(5)", rs_graph)]:
        for k in (2, 3, 4):
            gk = g.weighted_blowup([k] * g.n)
            require(gk.n == k * g.n, f"{name}^({k}) vertex mismatch")
            require(gk.num_edges() == k * k * g.num_edges(), f"{name}^({k}) edge mismatch")
            require(gk.is_admissible(k + 1), f"{name}^({k}) failed F_{k+1}")
            # Verify every edge has exact booksize k
            for u, v in gk.edges():
                require(gk.codeg(u, v) == k, f"{name}^({k}) edge booksize != {k}")
    print("  General k-blowup (k=2,3,4) exact booksize == k & edge count == k^2*|E| PASSED!")

    # 5. Verify Theorem 3 pure-integer telescoping and q-th power sum bounds
    print("\n[4] Verifying Theorem 3 (Pure-Integer Telescoping & q-th-Power Exponent Bounds):")
    for q in range(2, 10):
        for K in range(1, 50):
            # Exact sum_{j=1}^K 1 / 2^{floor(j/q)} < 2*q (in fact <= 2*q - 1/2^{floor(K/q)})
            s = sum(Fraction(1, 1 << (j // q)) for j in range(1, K + 1))
            require(s < 2 * q, f"q-th power series exceeded 2q at q={q}, K={K}: {s}")
    # Verify dyadic integer identity 4^K * F2(n0) <= F2(2^K n0) + sum_{j=1}^K 4^{K-j} (F3(2^j n0) - F2(2^j n0))
    # whenever F3(2m) >= 4 F2(m)
    # Test on synthetic subquadratic sequence F2(n) = floor(n^2 / (log2(n)+1)) and F3(n) = max(F2(n), 4*F2(n//2))
    n0 = 9
    F2 = {n0 * (1 << j): (n0 * (1 << j)) ** 2 // (j + 4) for j in range(12)}
    F3 = {n0 * (1 << j): max(F2[n0 * (1 << j)], 4 * F2[n0 * (1 << (j - 1))]) for j in range(1, 12)}
    for K in range(1, 12):
        lhs = (4**K) * F2[n0]
        rhs = F2[n0 * (1 << K)] + sum((4 ** (K - j)) * (F3[n0 * (1 << j)] - F2[n0 * (1 << j)]) for j in range(1, K + 1))
        require(lhs <= rhs, f"Dyadic telescoping failed at K={K}")
    print("  Pure-integer telescoping & q-th-power series bounds (q=2..9, K=1..49) PASSED!")

    # 6. Verify Theorem 5 (Infinite Connected Regular Obstruction B_{r,k} = (GQ(2,2)^{x k})^{(r-1)})
    print("\n[5] Verifying Theorem 5 (Infinite Single-Edge Obstruction B_{r,k}):")
    gq22_sq = build_tensor_product(gq22, gq22)
    require(gq22_sq.n == 225, "GQ(2,2)^x2 vertex count mismatch")
    for label, r, base_g, k_pow in [
        ("B_{2,1}", 2, gq22, 1),
        ("B_{3,1}", 3, gq22, 1),
        ("B_{4,1}", 4, gq22, 1),
        ("B_{5,1}", 5, gq22, 1),
        ("B_{2,2}", 2, gq22_sq, 2),
        ("B_{3,2}", 3, gq22_sq, 2),
    ]:
        t = r - 1
        brk = base_g.weighted_blowup([t] * base_g.n)
        exp_n = t * (15**k_pow)
        exp_deg = t * (6**k_pow)
        require(brk.n == exp_n, f"{label} vertex count {brk.n} != {exp_n}")
        for u in range(brk.n):
            require(brk.deg(u) == exp_deg, f"{label} degree mismatch at {u}")
        min_ne_codeg = None
        for u in range(brk.n):
            for v in range(u + 1, brk.n):
                c = brk.codeg(u, v)
                if brk.has_edge(u, v):
                    require(c == r - 1, f"{label} edge ({u},{v}) booksize {c} != {r-1}")
                else:
                    require(c >= 3 * (r - 1), f"{label} non-edge ({u},{v}) codeg {c} < 3(r-1)")
                    require(c >= r + 1, f"{label} non-edge ({u},{v}) codeg {c} < r+1")
                    if min_ne_codeg is None or c < min_ne_codeg:
                        min_ne_codeg = c
        # Diameter <= 2 check: every pair (u, v) has codeg >= 1!
        require(min_ne_codeg is not None and min_ne_codeg >= 3 * (r - 1) >= r + 1, f"{label} min non-edge codeg fail")
        print(f"  {label:8s}: n={brk.n:3d}, deg={exp_deg:3d}, b(e)={r-1}, min_non_edge_codeg={min_ne_codeg} >= {r+1} (diam<=2) PASSED")

    # Also verify GQ(2,4) = srg(27, 10, 1, 5)
    for u in range(27):
        require(gq24.deg(u) == 10, "GQ(2,4) degree != 10")
        for v in range(u + 1, 27):
            c = gq24.codeg(u, v)
            if gq24.has_edge(u, v):
                require(c == 1, "GQ(2,4) edge booksize != 1")
            else:
                require(c == 5, "GQ(2,4) non-edge codeg != 5")
    print("  GQ(2,4) : n= 27, deg= 10, b(e)=1, all non-edge codeg == 5 PASSED")

    # 7. Adversarial Negative Controls
    print("\n[6] Adversarial Negative Controls (MUST fail where theorems predict):")
    # Control 1: Adjacent twin clone on GQ(2,2) breaks F_3-admissibility (b(v,v') = 6 > 2)
    bad_clone = gq22.clone_vertex(0, connect_twin=True)
    require(not bad_clone.is_admissible(3), "Control 1 FAILED: adjacent twin clone should violate F_3")
    require(bad_clone.codeg(0, 15) == 6, "Control 1 FAILED: expected b(0,15)=6")
    print("  Control 1 (adjacent twin clone of GQ(2,2)): rejected F_3 as predicted (b(v,v')=6 > 2)")

    # Control 2: Full 2-blowup of F_3-admissible K_4 breaks F_4-admissibility (b(e)=4 > 3)
    bad_k4_blow = build_complete(4).weighted_blowup([2, 2, 2, 2])
    require(not bad_k4_blow.is_admissible(4), "Control 2 FAILED: K_4^(2) should violate F_4")
    print("  Control 2 (2-blowup of K_4 for r=3->4): rejected F_4 as predicted (b(e)=4 > 3)")

    # Control 3: Deleting vertex 0 from GQ(2,2) WITHOUT deleting E_1(0) leaves edges in 0 triangles
    bad_del, _ = gq22.safe_delete(0, remove_e1=False)
    require(not bad_del.is_admissible(2), "Control 3 FAILED: deletion without E_1(0) should violate F_2")
    zero_tri = sum(1 for u, v in bad_del.edges() if bad_del.codeg(u, v) == 0)
    require(zero_tri == 3, f"Control 3 FAILED: expected 3 zero-triangle edges, got {zero_tri}")
    print(f"  Control 3 (vertex deletion without E_1(0)): rejected F_2 as predicted ({zero_tri} edges at b=0)")

    # Control 4: Adding ANY single non-edge to B_{r,1} (r=2,3,4) violates F_{r+1}-admissibility
    for r in (2, 3, 4):
        brk = gq22.weighted_blowup([r - 1] * 15)
        tested = 0
        for u in range(brk.n):
            for v in range(u + 1, brk.n):
                if not brk.has_edge(u, v):
                    g_plus = BitGraph(brk.n, brk.adj)
                    g_plus.add_edge(u, v)
                    require(not g_plus.is_admissible(r + 1), f"Control 4 FAILED: adding ({u},{v}) to B_{{{r},1}} stayed F_{r+1}")
                    tested += 1
        print(f"  Control 4 (all {tested} single-edge additions to B_{{{r},1}}): 100% rejected F_{r+1} as predicted")

    # Control 5: Mutating GQ(2,2) by deleting 1 triangle creates 24 non-edges of codeg 2
    g_mut = BitGraph(15, gq22.adj)
    a, b, c = tri_gq22
    for x, y in ((a, b), (b, c), (a, c)):
        g_mut.adj[x] ^= 1 << y
        g_mut.adj[y] ^= 1 << x
    require(g_mut.is_admissible(2), "Control 5 FAILED: triangle-deleted GQ(2,2) should stay F_2")
    cod2 = sum(1 for u in range(15) for v in range(u + 1, 15) if not g_mut.has_edge(u, v) and g_mut.codeg(u, v) == 2)
    require(cod2 == 24, f"Control 5 FAILED: expected 24 codeg-2 non-edges, got {cod2}")
    print(f"  Control 5 (mutated GQ(2,2) minus 1 triangle): {cod2} non-edges drop to codeg 2 (saturation broken)")

    print("\nALL PRIMARY ORACLE CHECKS + ADVERSARIAL NEGATIVE CONTROLS PASSED (RC=0)!")


if __name__ == "__main__":
    main()
