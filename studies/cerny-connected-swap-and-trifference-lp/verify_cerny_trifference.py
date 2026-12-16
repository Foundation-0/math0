#!/usr/bin/env python3
"""Exact checks for the connected-swap Cerny theorems and the trifference pair-LP wall.

Standard library only. Integer and Fraction arithmetic throughout. Every claim goes through
check(); there are no bare asserts, so the checks also run under python3 -O. The certificate
CERT.json is written next to this file and is byte-identical across runs.

Connected-swap Cerny class (letters act on the right; a word resets S when |S.w| = 1):
  C1  Phi(S) = |S| - 2 + sum(S) equals the shortest-reset distance of every subset S,
      path + end-merge automaton, n = 3..14 (Theorem A)
  C2  every letter lowers Phi by at most 1 and the greedy letter lowers it by exactly 1
  C3  the explicit word c * prod_{r=1}^{n-2} (s0 s_r s_{r-1} ... s1 c) resets, length n(n+1)/2 - 2, n = 3..60
  C4  polynomial identities: threshold, gap (n-2)(n-3)/2 to (n-1)^2, ratio 1/2 + (3n-5)/(2(n-1)^2)
  C5  tree potential |S| - 2 + sum dist(x, u) is a lower bound for every labelled tree and adjacent
      idempotent merge, n <= 6; the path from an end is the unique maximiser of the transmission
  C6  exhaustive class maxima: n = 3, 4, 5 every singular letter; n = 6 every rank-(n-1) letter
  C7  reset threshold = n - 2 + transmission(u) for every labelled tree (n <= 6) and every labelled
      connected graph (n <= 5) of transpositions with an idempotent merge u -> w along an edge (Theorem B)
Trifference:
  A1  the scaled uniform distance distribution meets every Delsarte inequality and makes the averaged
      box constraint tight at M = 1 + (3^n - 1)/(2^n - 1), n = 1..16
  A2  sum_i C(n,i) 2^i K_k(i) = 3^n [k = 0], n <= 12
  A3  row constants: (1 + sqrt(2 + 4 rho))^2 = 9 at rho = 1/2; limit 2 + 4 rho = 10/3 at t = 1/2
  A4  max_x sum_{y != x} rho^d(x, y) = 2 rho over every trifferent code with n <= 3
  A5  Smith form of J - I over Z is diag(1, ..., 1, q - 1), q = 3..9; group orders 4, 256, 16807
  A6  signed-triple constant: 2 + (4 (sqrt(10/3) + 1)^2)^(1/4) <= 219/50, in exact arithmetic
  A7  fourth-moment bounds, original constant 9 and sharpened (sqrt(2 + 4 rho) + beta_n^(1/2))^2,
      on every trifferent code with n <= 2 and every one with n = 3 and at least four words,
      t in {1/3, 1/2, 1}; the largest ratio at t = 1/2 is 55/18
  A8  the maximum length-3 code {000, 011, 102, 121, 212, 220} is trifferent, and in (F_2^2)^3 its
      triple sums collide (x0 + x4 + x5 = x1 + x2 + x3), so it is not B_3
"""
from __future__ import annotations

import hashlib
import json
import os
import sys
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, gcd

RESULTS: list = []
FAILED: list = []


def check(name: str, ok: bool, **detail) -> None:
    RESULTS.append({"name": name, "ok": bool(ok), **detail})
    if not ok:
        FAILED.append(name)
    print(("PASS " if ok else "FAIL ") + name, flush=True)


# ---------------------------------------------------------------- automata on subsets
def subset_image_table(n: int, f) -> list:
    size = 1 << n
    out = [0] * size
    for s in range(1, size):
        low = s & -s
        out[s] = out[s ^ low] | (1 << f[low.bit_length() - 1])
    return out


def path_letters(n: int) -> list:
    letters = []
    for j in range(n - 1):
        p = list(range(n))
        p[j], p[j + 1] = j + 1, j
        letters.append(tuple(p))
    c = list(range(n))
    c[0] = 1
    letters.append(tuple(c))
    return letters  # s_0 .. s_{n-2}, then c (index n-1)


def dist_to_singleton(n: int, tabs: list) -> list:
    """Reverse BFS from singletons. -1 marks subsets that cannot be reset."""
    size = 1 << n
    preds = [[] for _ in range(size)]
    for s in range(1, size):
        for t in tabs:
            preds[t[s]].append(s)
    dist = [-1] * size
    frontier = [1 << i for i in range(n)]
    for s in frontier:
        dist[s] = 0
    d = 0
    while frontier:
        d += 1
        nxt = []
        for s in frontier:
            for p in preds[s]:
                if dist[p] < 0:
                    dist[p] = d
                    nxt.append(p)
        frontier = nxt
    return dist


def forward_reset(n: int, tabs: list):
    full = (1 << n) - 1
    seen = bytearray(1 << n)
    seen[full] = 1
    frontier = [full]
    d = 0
    while frontier:
        d += 1
        nxt = []
        for s in frontier:
            for t in tabs:
                u = t[s]
                if not seen[u]:
                    if u & (u - 1) == 0:
                        return d
                    seen[u] = 1
                    nxt.append(u)
        frontier = nxt
    return None


def phi(s: int) -> int:
    k = bin(s).count("1")
    if k <= 1:
        return 0
    return k - 2 + sum(i for i in range(s.bit_length()) if s >> i & 1)


def greedy_letter(n: int, s: int) -> int:
    """Index of the letter the upper-bound proof uses."""
    if s & 1 and s & 2:
        return n - 1  # c merges 0 into 1
    p1 = (s & -s).bit_length() - 1
    if p1 > 0:
        return p1 - 1  # s_{p1-1} moves the lowest token left
    rest = s ^ 1
    p2 = (rest & -rest).bit_length() - 1
    return p2 - 1  # p2 >= 2, so s_{p2-1} moves the second token left


def block_c() -> dict:
    out = {}
    # C1 + C2
    c1_rows = []
    c2_ok = True
    for n in range(3, 15):
        tabs = [subset_image_table(n, f) for f in path_letters(n)]
        dist = dist_to_singleton(n, tabs)
        match = all(dist[s] == phi(s) for s in range(1, 1 << n))
        c1_rows.append([n, dist[(1 << n) - 1], n * (n + 1) // 2 - 2, match])
        for s in range(1, 1 << n):
            if phi(s) == 0:
                continue
            ph = phi(s)
            if any(phi(t[s]) < ph - 1 for t in tabs):
                c2_ok = False
            g = greedy_letter(n, s)
            if phi(tabs[g][s]) != ph - 1:
                c2_ok = False
    check("C1.distance_equals_Phi_all_subsets_n3..14",
          all(r[3] and r[1] == r[2] for r in c1_rows), rows=c1_rows)
    check("C2.letters_drop_Phi_by_at_most_1_and_greedy_drops_exactly_1_n3..14", c2_ok)
    out["C1"] = c1_rows

    # C3 explicit word
    c3 = []
    for n in range(3, 61):
        word = [n - 1]
        for r in range(1, n - 1):
            word += [0] + list(range(r, 0, -1)) + [n - 1]
        letters = path_letters(n)
        state = set(range(n))
        for a in word:
            state = {letters[a][x] for x in state}
        c3.append(len(state) == 1 and len(word) == n * (n + 1) // 2 - 2)
    check("C3.explicit_word_resets_with_length_n(n+1)/2-2_n3..60", all(c3), count=len(c3))

    # C4 identities: both sides are polynomials of degree <= 2 in n (after clearing 2 or 2(n-1)^2),
    # so agreement at 3 or more points proves them. We test n = 0..40.
    ok4 = True
    for n in range(0, 41):
        thr = Q(n * (n + 1), 2) - 2
        if thr != Q(n - 2) + Q(n * (n - 1), 2):
            ok4 = False
        if Q((n - 1) ** 2) - thr != Q((n - 2) * (n - 3), 2):
            ok4 = False
        m = n - 2
        if m >= 1 and 1 + sum(r + 2 for r in range(1, m + 1)) != thr:
            ok4 = False
        if 2 * thr - (n - 1) ** 2 != 3 * n - 5:
            ok4 = False
        if n >= 2 and thr / (n - 1) ** 2 != Q(1, 2) + Q(3 * n - 5, 2 * (n - 1) ** 2):
            ok4 = False
    check("C4.exact_identities_threshold_gap_ratio", ok4,
          threshold="n(n+1)/2-2 = (n-2) + n(n-1)/2",
          gap="(n-1)^2 - (n(n+1)/2-2) = (n-2)(n-3)/2",
          ratio="1/2 + (3n-5)/(2(n-1)^2)")

    # C5 trees
    rows5 = []
    ok5 = True
    for n in range(3, 7):
        trees = prufer_trees(n)
        best_trans = -1
        best_kinds = set()
        for edges in trees:
            adj = {i: [] for i in range(n)}
            for a, b in edges:
                adj[a].append(b)
                adj[b].append(a)
            dmat = [bfs_dist(adj, n, u) for u in range(n)]
            perms = []
            for a, b in edges:
                p = list(range(n))
                p[a], p[b] = b, a
                perms.append(tuple(p))
            ptabs = [subset_image_table(n, p) for p in perms]
            for u in range(n):
                trans = sum(dmat[u])
                if trans > best_trans:
                    best_trans, best_kinds = trans, set()
                if trans == best_trans:
                    best_kinds.add(is_path_from_end(adj, n, u))
                for v in adj[u]:
                    c = list(range(n))
                    c[u] = v
                    tabs = ptabs + [subset_image_table(n, tuple(c))]
                    dist = dist_to_singleton(n, tabs)
                    for s in range(1, 1 << n):
                        k = bin(s).count("1")
                        lb = 0 if k == 1 else k - 2 + sum(dmat[u][x] for x in range(n) if s >> x & 1)
                        if dist[s] < lb:
                            ok5 = False
        rows5.append([n, len(trees), best_trans, sorted(best_kinds)])
        if best_trans != n * (n - 1) // 2 or best_kinds != {True}:
            ok5 = False
    check("C5.tree_potential_lower_bound_and_path_end_unique_maximiser_n3..6", ok5, rows=rows5)

    # C6 independent exhaustive class maxima
    rows6 = []
    for n, scope in ((3, "all"), (4, "all"), (5, "all"), (6, "rank")):
        reps = family_orbit_reps(n)
        best = -1
        nonsync = 0
        for fam, auts in reps:
            ptabs = [subset_image_table(n, perm_of_cycle(n, cyc)) for cyc in fam]
            seen_c = set()
            for c in product(range(n), repeat=n):
                rk = len(set(c))
                if rk == n or (scope == "rank" and rk != n - 1):
                    continue
                key = min(tuple(g[c[ginv[x]]] for x in range(n)) for g, ginv in auts)
                if key in seen_c:
                    continue
                seen_c.add(key)
                r = forward_reset(n, ptabs + [subset_image_table(n, c)])
                if r is None:
                    nonsync += 1
                elif r > best:
                    best = r
        rows6.append([n, scope, len(reps), best, n * (n + 1) // 2 - 2, (n - 1) ** 2, nonsync])
    check("C6.class_maximum_equals_n(n+1)/2-2_n3..6",
          all(r[3] == r[4] and r[6] == 0 for r in rows6), rows=rows6,
          scope="n=3,4,5 every singular letter; n=6 every rank-(n-1) letter")
    out["C6"] = rows6

    # C7 transmission formula on trees and connected graphs
    rows7 = []
    ok7 = True
    for n, kind in ((3, "graph"), (4, "graph"), (5, "graph"), (6, "tree")):
        if kind == "tree":
            edge_sets = prufer_trees(n)
        else:
            pairs = list(combinations(range(n), 2))
            edge_sets = []
            for mask in range(1, 1 << len(pairs)):
                edges = [pairs[i] for i in range(len(pairs)) if mask >> i & 1]
                adj = {i: [] for i in range(n)}
                for a, b in edges:
                    adj[a].append(b)
                    adj[b].append(a)
                if min(bfs_dist(adj, n, 0)) >= 0:
                    edge_sets.append(edges)
        tested = 0
        for edges in edge_sets:
            adj = {i: [] for i in range(n)}
            for a, b in edges:
                adj[a].append(b)
                adj[b].append(a)
            ptabs = []
            for a, b in edges:
                p = list(range(n))
                p[a], p[b] = b, a
                ptabs.append(subset_image_table(n, tuple(p)))
            for u in range(n):
                target = n - 2 + sum(bfs_dist(adj, n, u))
                for w in adj[u]:
                    c = list(range(n))
                    c[u] = w
                    r = forward_reset(n, ptabs + [subset_image_table(n, tuple(c))])
                    tested += 1
                    if r != target:
                        ok7 = False
        rows7.append([n, kind, len(edge_sets), tested])
    check("C7.reset_equals_n-2+transmission_trees_n<=6_connected_graphs_n<=5", ok7, rows=rows7)
    return out


def prufer_trees(n: int) -> list:
    trees = []
    for seq in product(range(n), repeat=n - 2):
        degree = [1] * n
        for x in seq:
            degree[x] += 1
        edges = []
        seq = list(seq)
        for x in seq:
            leaf = min(i for i in range(n) if degree[i] == 1)
            edges.append((leaf, x))
            degree[leaf] -= 1
            degree[x] -= 1
        a, b = [i for i in range(n) if degree[i] == 1]
        edges.append((a, b))
        trees.append(edges)
    return trees


def bfs_dist(adj: dict, n: int, src: int) -> list:
    dist = [-1] * n
    dist[src] = 0
    frontier = [src]
    while frontier:
        nxt = []
        for x in frontier:
            for y in adj[x]:
                if dist[y] < 0:
                    dist[y] = dist[x] + 1
                    nxt.append(y)
        frontier = nxt
    return dist


def is_path_from_end(adj: dict, n: int, u: int) -> bool:
    return len(adj[u]) == 1 and max(len(v) for v in adj.values()) <= 2


def perm_of_cycle(n: int, cyc: tuple) -> tuple:
    p = list(range(n))
    for x, y in zip(cyc, cyc[1:] + cyc[:1]):
        p[x] = y
    return tuple(p)


def canonical_cycle(cyc: tuple) -> tuple:
    if len(cyc) == 2:
        return tuple(sorted(cyc))
    m = cyc.index(min(cyc))
    return cyc[m:] + cyc[:m]


def family_orbit_reps(n: int) -> list:
    """Minimal connected families of transposition / 3-cycle letters, one per S_n orbit.

    A family is minimal connected exactly when it is connected and every letter is essential:
    its support meets at least two components of the family with that letter removed. Being
    essential is inherited by subfamilies, so a depth-first search over increasing letter
    indices that keeps every letter essential reaches each minimal family exactly once.
    Each new family marks its whole S_n orbit.
    """
    letters = [c for c in combinations(range(n), 2)]
    for a, b, c in combinations(range(n), 3):
        letters += [(a, b, c), (a, c, b)]
    index = {c: i for i, c in enumerate(letters)}
    group = list(permutations(range(n)))
    image = [[index[canonical_cycle(tuple(g[x] for x in c))] for c in letters] for g in group]

    def components(fam, skip):
        label = list(range(n))
        changed = True
        while changed:
            changed = False
            for t in fam:
                if t == skip:
                    continue
                lo = min(label[x] for x in letters[t])
                for x in letters[t]:
                    if label[x] != lo:
                        old = label[x]
                        label[:] = [lo if v == old else v for v in label]
                        changed = True
        return label

    def essential(fam, t):
        lab = components(fam, t)
        return len({lab[x] for x in letters[t]}) >= 2

    seen = set()
    reps = []

    def grow(fam, start):
        for e in range(start, len(letters)):
            new = fam + [e]
            if not all(essential(new, t) for t in new):
                continue
            if len(set(components(new, -1))) == 1:
                key = frozenset(new)
                if key in seen:
                    continue
                for img in image:
                    seen.add(frozenset(img[t] for t in new))
                reps.append(new)
            else:
                grow(new, e + 1)

    grow([], 0)
    out = []
    for fam in reps:
        fam_set = set(fam)
        auts = []
        for g, img in zip(group, image):
            if {img[t] for t in fam} == fam_set:
                ginv = [0] * n
                for i, gi in enumerate(g):
                    ginv[gi] = i
                auts.append((g, ginv))
        out.append(([letters[t] for t in fam], auts))
    return out


# ---------------------------------------------------------------- trifference
def krawtchouk(n: int, q: int, k: int, i: int) -> int:
    return sum((-1) ** j * (q - 1) ** (k - j) * comb(i, j) * comb(n - i, k - j) for j in range(k + 1))


def smith_diagonal(mat: list) -> list:
    a = [row[:] for row in mat]
    rows, cols = len(a), len(a[0])
    diag = []
    r = 0
    while r < min(rows, cols):
        nz = [(abs(a[i][j]), i, j) for i in range(r, rows) for j in range(r, cols) if a[i][j]]
        if not nz:
            break
        _, i0, j0 = min(nz)
        a[r], a[i0] = a[i0], a[r]
        for row in a:
            row[r], row[j0] = row[j0], row[r]
        done = False
        while not done:
            done = True
            for i in range(r + 1, rows):
                qt = a[i][r] // a[r][r]
                a[i] = [x - qt * y for x, y in zip(a[i], a[r])]
                if a[i][r]:
                    done = False
            for j in range(r + 1, cols):
                qt = a[r][j] // a[r][r]
                for row in a:
                    row[j] -= qt * row[r]
                if a[r][j]:
                    done = False
            if not done:
                nz = [(abs(a[i][j]), i, j) for i in range(r, rows) for j in range(r, cols)
                      if a[i][j] and (i == r or j == r)]
                _, i0, j0 = min(nz)
                a[r], a[i0] = a[i0], a[r]
                for row in a:
                    row[r], row[j0] = row[j0], row[r]
                continue
            bad = [(i, j) for i in range(r + 1, rows) for j in range(r + 1, cols) if a[i][j] % a[r][r]]
            if bad:
                i, _ = bad[0]
                a[r] = [x + y for x, y in zip(a[r], a[i])]
                done = False
        diag.append(abs(a[r][r]))
        r += 1
    return diag


def trifferent(code) -> bool:
    for x, y, z in combinations(code, 3):
        if not any(len({a, b, c}) == 3 for a, b, c in zip(x, y, z)):
            return False
    return True


def all_trifferent_codes(n: int) -> list:
    words = list(product(range(3), repeat=n))
    found = []

    def grow(cur: list, start: int) -> None:
        if len(cur) >= 2:
            found.append(tuple(cur))
        for i in range(start, len(words)):
            w = words[i]
            ok = all(any(len({a, b, c}) == 3 for a, b, c in zip(x, y, w)) for x, y in combinations(cur, 2))
            if ok:
                cur.append(w)
                grow(cur, i + 1)
                cur.pop()

    grow([], 0)
    return found


def block_a() -> dict:
    out = {}
    ok1 = True
    rows = []
    for n in range(1, 17):
        m = 1 + Q(3 ** n - 1, 2 ** n - 1)
        a = [Q(1)] + [(m - 1) * comb(n, i) * 2 ** i / (3 ** n - 1) for i in range(1, n + 1)]
        delsarte = [sum(a[i] * krawtchouk(n, 3, k, i) for i in range(n + 1)) for k in range(n + 1)]
        box = sum(a[i] / 2 ** i for i in range(1, n + 1))
        if not (all(v >= 0 for v in delsarte) and box == 1 and sum(a) == m):
            ok1 = False
        if m <= Q(3, 2) ** n:
            ok1 = False
        rows.append([n, str(m)])
    check("A1.pair_LP_wall_distribution_feasible_and_box_tight_n1..16", ok1, M=rows[-4:])
    ok2 = all(sum(comb(n, i) * 2 ** i * krawtchouk(n, 3, k, i) for i in range(n + 1)) == (3 ** n if k == 0 else 0)
              for n in range(1, 13) for k in range(n + 1))
    check("A2.krawtchouk_orthogonality_against_uniform_weights_n1..12", ok2)

    # A3: (1 + sqrt(2 + 4 rho))^2 at rho = 1/2 is (1 + 2)^2 = 9; rho = (1 - t)/(1 + t).
    rho_t = {str(t): (1 - t) / (1 + t) for t in (Q(1, 3), Q(1, 2), Q(1))}
    ok3 = (rho_t["1/3"] == Q(1, 2) and 2 + 4 * rho_t["1/3"] == 4 and (1 + 2) ** 2 == 9
           and 2 + 4 * rho_t["1/2"] == Q(10, 3) and rho_t["1"] == 0)
    check("A3.row_constant_9_at_rho_half_and_limit_10/3_at_t_half", ok3,
          rho={k: str(v) for k, v in rho_t.items()})

    # A4 exhaustive row maximum
    rhos = (Q(1, 2), Q(1, 3), Q(1, 5), Q(1, 7))
    ok4 = True
    counts = []
    for n in (1, 2, 3):
        codes = all_trifferent_codes(n)
        counts.append([n, len(codes)])
        for rho in rhos:
            mx = Q(0)
            for code in codes:
                for x in code:
                    s = sum(rho ** sum(1 for a, b in zip(x, y) if a != b) for y in code if y != x)
                    if s > mx:
                        mx = s
            if mx != 2 * rho:
                ok4 = False
    check("A4.row_sum_max_equals_2rho_all_trifferent_codes_n<=3", ok4, codes=counts,
          total=sum(c for _, c in counts))

    # A5 Smith form and group orders
    ok5 = True
    sm = []
    for q in range(3, 10):
        mat = [[0 if i == j else 1 for j in range(q)] for i in range(q)]
        d = smith_diagonal(mat)
        sm.append([q, d[-1]])
        if d != [1] * (q - 1) + [q - 1]:
            ok5 = False
    orders = {q: m ** q // gcd(q - 1, m) for q, m in ((3, 2), (4, 4), (5, 7))}
    ok5 = ok5 and orders == {3: 4, 4: 256, 5: 16807}
    check("A5.smith_J-I_diag(1..1,q-1)_and_group_orders_4_256_16807", ok5, smith_last=sm,
          orders={str(k): v for k, v in orders.items()})
    out["A5"] = sm

    # A6: 2 + (4C)^(1/4) <= 219/50 with C = (sqrt(10/3) + 1)^2 = 13/3 + 2 sqrt(10/3).
    # Equivalent to 2 sqrt(10/3) <= delta := (119/50)^4 / 4 - 13/3, i.e. delta > 0 and 40/3 <= delta^2.
    delta = Q(119, 50) ** 4 / 4 - Q(13, 3)
    check("A6.signed_triple_constant_at_most_219/50", delta > 0 and Q(40, 3) <= delta * delta,
          delta=str(delta))

    # A7: fourth-moment bounds on small trifferent codes, two weight systems each.
    codes = {n: all_trifferent_codes(n) for n in (1, 2, 3)}
    fam = codes[1] + codes[2] + [c for c in codes[3] if len(c) >= 4]
    ok_orig = ok_sharp = True
    worst = {}
    for t in (Q(1, 3), Q(1, 2), Q(1)):
        rho = (1 - t) / (1 + t)
        w_t = Q(0)
        for code in fam:
            n = len(code[0])
            for w in weight_systems(code):
                amass = sum(gnorm(w[x]) for x in code)
                total = (0, 0)
                for x in code:
                    total = gadd(total, gmul(w[x], w[x]))
                lhs = fourth_moment(code, w, t)
                ok_orig = ok_orig and lhs <= 9 * (2 + 2 * t) ** n * amass ** 2
                alpha = 2 * (1 + 2 * rho) * (2 + 2 * t) ** n * amass ** 2
                beta = (1 + 3 * t) ** n * gnorm(total)
                ok_sharp = ok_sharp and sqrt_sum_bound_ok(lhs, alpha, beta)
                w_t = max(w_t, lhs / ((2 + 2 * t) ** n * amass ** 2))
        worst[str(t)] = str(w_t)
    check("A7.fourth_moment_original_and_sharpened_bounds_t=1/3,1/2,1",
          ok_orig and ok_sharp and worst["1/2"] == "55/18", codes=len(fam), max_ratio=worst)
    out["A7"] = worst

    # A8: B_3 fails for the maximum length-3 code.
    code8 = [(0, 0, 0), (0, 1, 1), (1, 0, 2), (1, 2, 1), (2, 1, 2), (2, 2, 0)]

    def tsum(idx):
        return tuple(EMB[code8[idx[0]][j]] ^ EMB[code8[idx[1]][j]] ^ EMB[code8[idx[2]][j]] for j in range(3))

    sums: dict = {}
    for tri in combinations(range(6), 3):
        sums.setdefault(tsum(tri), []).append(tri)
    collisions = sum(len(v) * (len(v) - 1) // 2 for v in sums.values())
    check("A8.max_length3_code_trifferent_and_not_B3",
          trifferent(code8) and len(code8) == 6 and tsum((0, 4, 5)) == tsum((1, 2, 3)) and collisions > 0,
          colliding_pairs=collisions)
    return out


# Gaussian integers as (re, im); ternary letters embed as the nonzero elements of F_2^2.
EMB = (1, 2, 3)
IPOW = ((1, 0), (0, 1), (-1, 0), (0, -1))


def gmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def gadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


def gnorm(a) -> int:
    return a[0] * a[0] + a[1] * a[1]


def weight_systems(code):
    const = {x: (1, 0) for x in code}
    varied = {x: gmul((i + 1, 0), IPOW[i % 4]) for i, x in enumerate(code)}
    return (const, varied)


def fourth_moment(code, w, t):
    """sum over v in (F_2^2)^n of t^|v| |S(v)|^4, S(v) = sum_x w(x) (-1)^<emb x, v>."""
    n = len(code[0])
    total = Q(0)
    for v in product(range(4), repeat=n):
        s = (0, 0)
        for x in code:
            sign = sum(1 for a, b in zip(x, v) if b and EMB[a] != b) & 1
            s = gadd(s, (-w[x][0], -w[x][1]) if sign else w[x])
        total += t ** sum(1 for b in v if b) * gnorm(s) ** 2
    return total


def sqrt_sum_bound_ok(lhs, alpha, beta) -> bool:
    """lhs <= (sqrt(alpha) + sqrt(beta))^2, decided exactly."""
    dlt = lhs - alpha - beta
    return dlt <= 0 or dlt * dlt <= 4 * alpha * beta


def main() -> int:
    payload = {"block_c": block_c(), "block_a": block_a()}
    payload["checks"] = RESULTS
    payload["failed"] = FAILED
    blob = json.dumps(payload, sort_keys=True, separators=(",", ":"))
    digest = hashlib.sha256(blob.encode()).hexdigest()
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, "CERT.json"), "w", encoding="utf-8") as fh:
        json.dump({"payload": payload, "sha256": digest}, fh, sort_keys=True, indent=1)
        fh.write("\n")
    print(f"CHECKS {len(RESULTS) - len(FAILED)}/{len(RESULTS)}")
    print(f"CERT_SHA256 {digest}")
    return 1 if FAILED else 0


if __name__ == "__main__":
    sys.exit(main())
