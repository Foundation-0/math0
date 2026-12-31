#!/usr/bin/env python3
"""Independent zero-shared-code exact verifier for Taletskii k<=3 & r<=3 domination theorem.

Strictly CPU-only, zero bare asserts, zero floats, exact int and fractions.Fraction only.
Re-derives from first principles:
  1. Exact rational certificates (base bound, 15 branching cases, restoration, referee rate window).
  2. Complete A000088 non-isomorphic graph census n=0..8 (13,598 graphs):
     - D_k <= i with equality iff k-regular for k in {0,1,2,3}.
     - Uniform failure minimality: 0 for n<=7; exact 2 at n=8 (K_6+K_2 at k=4, (K_7-e)+K_1 at k=5).
     - Full 4^n (r in {0..3}^n) and 5^n (r in {0..4}^n) demand checks for n<=5 + witness orders 3 & 5.
  3. Direct Weighted Counting Lemma F(J) <= t^{C(J)} i(J) on arbitrary c_v >= max(0, d-3)
     and random graphs up to n=14.
  4. Named cubic equalities (K_4, K_{3,3}, Q_3, Petersen) and Jalil K_{k+2} U K_2 for k=4..8.
"""
from __future__ import annotations

from fractions import Fraction
import itertools
import os
import random

os.environ["CUDA_VISIBLE_DEVICES"] = ""

T_RATE = Fraction(11, 9)


def require(cond: bool, msg: str) -> None:
    """R4-safe assertion replacement remaining active under python -O."""
    if not cond:
        raise RuntimeError(msg)


def canonical_code_with_bb(n: int, adj: list[int]) -> tuple[int, tuple[int, ...], int]:
    """WL-refined canonical upper-triangular bitstring with branch-and-bound pruning."""
    if n <= 1:
        return (n, (0,) * n, 0)
    col = [adj[v].bit_count() for v in range(n)]
    for _ in range(3):
        sigs = []
        for v in range(n):
            av = adj[v]
            nb_c = sorted(col[u] for u in range(n) if (av >> u) & 1)
            sigs.append((col[v], tuple(nb_c)))
        uniq = sorted(set(sigs))
        mp = {s: i for i, s in enumerate(uniq)}
        col = [mp[s] for s in sigs]

    classes: dict[int, list[int]] = {}
    for v, c in enumerate(col):
        classes.setdefault(c, []).append(v)
    groups = [classes[c] for c in sorted(classes)]
    # Quick degree+WL signature can isolate singleton groups; use branch-and-bound only inside multi-vertex orbits
    order_groups: list[list[int]] = groups
    placed = [-1] * n
    row_bits = [0] * n
    best_rows: list[int] | None = None
    best_code: int | None = None

    def dfs2(pos: int, gi: int, used_mask: int, strictly_less: bool) -> None:
        nonlocal best_rows, best_code
        if pos == n:
            code = 0
            for r in range(1, n):
                code = (code << r) | row_bits[r]
            if best_code is None or code < best_code:
                best_code = code
                best_rows = list(row_bits)
            return
        grp = order_groups[gi]
        grp_start = sum(len(order_groups[k]) for k in range(gi))
        next_gi = gi + 1 if (pos + 1 == grp_start + len(grp)) else gi
        for v in grp:
            if (used_mask >> v) & 1:
                continue
            placed[pos] = v
            av = adj[v]
            bits = 0
            for j in range(pos):
                bits = (bits << 1) | ((av >> placed[j]) & 1)
            row_bits[pos] = bits
            if best_rows is not None and not strictly_less:
                br = best_rows[pos]
                if bits > br:
                    continue
                dfs2(pos + 1, next_gi, used_mask | (1 << v), bits < br)
            else:
                dfs2(pos + 1, next_gi, used_mask | (1 << v), strictly_less)

    dfs2(0, 0, 0, False)
    require(best_code is not None, "Canonicalization failed")
    return (n, tuple(sorted(col)), best_code)


def enumerate_noniso_graphs(max_n: int) -> dict[int, list[list[int]]]:
    """Generate all non-isomorphic simple graphs on 0..max_n vertices via vertex extension."""
    levels: dict[int, list[list[int]]] = {0: [[]]}
    for n in range(1, max_n + 1):
        seen: dict[tuple[int, tuple[int, ...], int], list[int]] = {}
        nxt: list[list[int]] = []
        for prev in levels[n - 1]:
            for mask in range(1 << (n - 1)):
                adj = list(prev) + [mask]
                for i in range(n - 1):
                    if (mask >> i) & 1:
                        adj[i] |= 1 << (n - 1)
                ck = canonical_code_with_bb(n, adj)
                if ck not in seen:
                    seen[ck] = adj
                    nxt.append(adj)
        levels[n] = nxt
    return levels


def graph_counts_and_profiles(n: int, adj: list[int]) -> tuple[int, list[int], list[tuple[int, int]]]:
    """Return (i(G), D_k[0..n], subset_profiles) by independent subset enumeration."""
    full = (1 << n) - 1
    hist = [0] * (n + 1)
    ind_count = 1
    profiles: list[tuple[int, int]] = []

    # Precompute bit adjacency check: indep[mask] DP via LSB!
    indep = bytearray(1 << n)
    indep[0] = 1
    for mask in range(1, 1 << n):
        lsb = mask & -mask
        v = lsb.bit_length() - 1
        rest = mask ^ lsb
        if indep[rest] and (adj[v] & rest) == 0:
            indep[mask] = 1
            ind_count += 1

    # For D_k: iterate over D in 0..2^n-1
    for mask in range(1 << n):
        out = full ^ mask
        if out == 0:
            min_nb = n
        else:
            min_nb = n
            m_tmp = out
            while m_tmp:
                lsb = m_tmp & -m_tmp
                v = lsb.bit_length() - 1
                nb_d = (adj[v] & mask).bit_count()
                if nb_d < min_nb:
                    min_nb = nb_d
                    if min_nb == 0:
                        break
                m_tmp ^= lsb
        hist[min_nb] += 1

    d_k = [0] * (n + 1)
    acc = 0
    for k in range(n, -1, -1):
        acc += hist[k]
        d_k[k] = acc
    return ind_count, d_k, profiles


def verify_rational_certificates() -> None:
    print("=== 1. Exact Rational Certificates & Referee Rate Window ===")
    a = Fraction(153, 100)
    b = Fraction(487, 500)
    t = T_RATE

    # (4)-(5) base bound
    floors = []
    for d in range(9):
        val = 1 / (a * (b ** (2 * d))) + 1 / ((a ** (d + 1)) * (b ** (d * (d + 1))))
        require(val > 1, f"Base recurrence failed at d={d}: {val}")
        floors.append(int(val * 1000))
    require(floors == [1307, 1139, 1053, 1015, 1008, 1022, 1050, 1090, 1141], f"Unexpected floors: {floors}")
    require(a * (b ** 18) < 1, "Expected a * b^18 < 1 for d >= 9")
    require(t * b > 1 and a * (b ** 5) * (t ** 2) > 2, "Expected c>=2 certificate")

    # (8) 15 branching (d, h) cases
    p = t - 1
    row_mins: list[Fraction] = []
    for d in range(5):
        vals = []
        for h in range(d + 1):
            q = max(p, t ** (-(d + h)))
            g = (q - q / t) if (d, h) in ((2, 0), (3, 0)) else Fraction(0)
            margin = t + p - (1 + h) * q - (d - h) * (q - p) + g
            require(margin > 0, f"Margin <= 0 at (d,h)=({d},{h}): {margin}")
            vals.append(margin)
        row_mins.append(min(vals))
    expected_mins = [Fraction(4, 9), Fraction(1, 33), Fraction(28, 11979), Fraction(2617, 131769), Fraction(4072, 43923)]
    require(row_mins == expected_mins, f"Margin mismatch: {row_mins} != {expected_mins}")

    # Exceptional cliques & restoration
    require(Fraction(7, 4) < t ** 3 and Fraction(11, 5) < t ** 4, "Clique bounds failed")
    require(2 > t ** 3 and Fraction(3, 2) > t ** 2 and Fraction(5, 4) > t, "Restoration bounds failed")

    # Referee two-sided rate window: K_4 (2,2,2,2) => t^4 >= 11/5; K_2 (1,3) => t^2 <= 3/2
    k4 = [15 ^ (1 << v) for v in range(4)]
    k2 = [2, 1]
    require(count_dr(4, k4, [2, 2, 2, 2]) == 11 and count_ind(4, k4) == 5, "K_4(2,2,2,2) check failed")
    require(count_dr(2, k2, [1, 3]) == 2 and count_ind(2, k2) == 3, "K_2(1,3) check failed")
    require(t ** 4 >= Fraction(11, 5) and t ** 2 <= Fraction(3, 2), "t=11/9 outside [(11/5)^(1/4), (3/2)^(1/2)]")

    # Prove 11/9 is the UNIQUE rational p/q with denominator q <= 9 in [(11/5)^(1/4), (3/2)^(1/2)]
    hits: list[Fraction] = []
    for q_den in range(1, 10):
        for p_num in range(q_den, 2 * q_den):
            cand = Fraction(p_num, q_den)
            if cand ** 4 >= Fraction(11, 5) and cand ** 2 <= Fraction(3, 2):
                if cand not in hits:
                    hits.append(cand)
    require(hits == [Fraction(11, 9)], f"Expected unique q<=9 rational 11/9, got {hits}")
    print(f"  All rational certificates PASS; unique q<=9 rate in [(11/5)^(1/4), (3/2)^(1/2)] = {hits[0]}")


def count_ind(n: int, adj: list[int]) -> int:
    indep = bytearray(1 << n)
    indep[0] = 1
    cnt = 1
    for mask in range(1, 1 << n):
        lsb = mask & -mask
        v = lsb.bit_length() - 1
        rest = mask ^ lsb
        if indep[rest] and (adj[v] & rest) == 0:
            indep[mask] = 1
            cnt += 1
    return cnt


def count_dr(n: int, adj: list[int], r: list[int]) -> int:
    full = (1 << n) - 1
    cnt = 0
    for mask in range(1 << n):
        out = full ^ mask
        ok = True
        while out:
            lsb = out & -out
            v = lsb.bit_length() - 1
            if (adj[v] & mask).bit_count() < r[v]:
                ok = False
                break
            out ^= lsb
        if ok:
            cnt += 1
    return cnt


def count_good_f(n: int, adj: list[int], c: list[int]) -> int:
    """Count subsets X subseteq V with d_{G[X]}(v) <= c[v] for all v in X."""
    cnt = 0
    for mask in range(1 << n):
        ok = True
        m_tmp = mask
        while m_tmp:
            lsb = m_tmp & -m_tmp
            v = lsb.bit_length() - 1
            if (adj[v] & mask).bit_count() > c[v]:
                ok = False
                break
            m_tmp ^= lsb
        if ok:
            cnt += 1
    return cnt


def verify_a000088_census() -> None:
    print("=== 2. Non-Isomorphic Graph Census n=0..8 (OEIS A000088) ===")
    levels = enumerate_noniso_graphs(8)
    counts = [len(levels[n]) for n in range(9)]
    require(counts == [1, 1, 2, 4, 11, 34, 156, 1044, 12346], f"OEIS A000088 mismatch: {counts}")

    uniform_failures: list[tuple[int, int, int, int, int, list[int]]] = []
    for n in range(9):
        for adj in levels[n]:
            degs = [adj[v].bit_count() for v in range(n)]
            two_e = sum(degs)
            ind_cnt, d_k, _ = graph_counts_and_profiles(n, adj)
            for k in range(n + 1):
                if two_e <= k * n:
                    if d_k[k] > ind_cnt:
                        uniform_failures.append((n, k, two_e, d_k[k], ind_cnt, sorted(degs)))
                        require(k >= 4 and n == 8, f"Unexpected failure at n={n}, k={k}")
                    elif d_k[k] == ind_cnt:
                        is_reg = all(d == k for d in degs)
                        if k <= 3:
                            require(is_reg, f"Erroneous tie at n={n}, k={k}, degs={degs}")
                    if k <= 3:
                        require(d_k[k] <= ind_cnt, f"k={k} failure at n={n}")

    require(len(uniform_failures) == 2, f"Expected 2 uniform failures on n<=8, got {uniform_failures}")
    f4, f5 = sorted(uniform_failures, key=lambda x: x[1])
    require(f4[:5] == (8, 4, 32, 22, 21) and f4[5] == [1, 1, 5, 5, 5, 5, 5, 5], f"Unexpected k=4 failure: {f4}")
    require(f5[:5] == (8, 5, 40, 19, 18) and f5[5] == [0, 5, 5, 6, 6, 6, 6, 6], f"Unexpected k=5 failure: {f5}")
    print(f"  All 13,598 graphs (n=0..8) k<=3 PASS; exact 2 uniform failures at n=8: k=4 (22>21), k=5 (19>18)")

    # Exact 4^n (r<=3) and 5^n (r<=4) demand checks for n=0..5 via 5-ary DP suffix sum!
    tie_orders_m4: list[int] = []
    rev_orders_m4: list[int] = []
    checked_r3 = 0
    for n in range(6):
        pow5 = [5 ** i for i in range(n)]
        total5 = 5 ** n
        full = (1 << n) - 1
        for adj in levels[n]:
            degs = [adj[v].bit_count() for v in range(n)]
            two_e = sum(degs)
            ind_cnt = count_ind(n, adj)
            table = [0] * total5
            for mask in range(1 << n):
                code = 0
                for v in range(n):
                    cap = 4 if (mask >> v) & 1 else min(4, (adj[v] & mask).bit_count())
                    code += cap * pow5[v]
                table[code] += 1
            # Multi-dimensional suffix sums along each coordinate
            for v in range(n):
                stride = pow5[v]
                block = stride * 5
                for base in range(0, total5, block):
                    for off in range(stride):
                        for d_val in range(3, -1, -1):
                            table[base + off + d_val * stride] += table[base + off + (d_val + 1) * stride]

            # Check every r in {0..4}^n
            for code in range(total5):
                dr = table[code]
                # Decode r
                tmp = code
                r = []
                for _ in range(n):
                    r.append(tmp % 5)
                    tmp //= 5
                sum_r = sum(r)
                max_r = max(r) if n > 0 else 0
                if max_r <= 3:
                    checked_r3 += 1
                    # Exact bound t^{sum_r} * dr <= t^{two_e} * ind_cnt
                    lhs = (T_RATE ** sum_r) * dr
                    rhs = (T_RATE ** two_e) * ind_cnt
                    has_def = any(degs[v] < r[v] for v in range(n))
                    if has_def:
                        require(lhs < rhs, f"Expected strict deficit inequality at n={n}, r={r}")
                    else:
                        require(lhs <= rhs, f"Demand bound failed at n={n}, r={r}")
                    if two_e <= sum_r:
                        require(dr <= ind_cnt, f"r<=3 reversal at n={n}, r={r}")
                        if dr == ind_cnt:
                            require(degs == r, f"r<=3 erroneous tie at n={n}, r={r}, degs={degs}")
                else:
                    if two_e <= sum_r:
                        if dr > ind_cnt:
                            rev_orders_m4.append(n)
                        elif dr == ind_cnt and degs != r:
                            tie_orders_m4.append(n)

    require(min(tie_orders_m4) == 3, f"Expected first m=4 erroneous tie at n=3, got {min(tie_orders_m4)}")
    require(min(rev_orders_m4) == 5, f"Expected first m=4 strict reversal at n=5, got {min(rev_orders_m4)}")
    print(f"  All {checked_r3} vectors (0<=r_v<=3, n<=5) PASS; m=4 first tie n={min(tie_orders_m4)}, first rev n={min(rev_orders_m4)}")


def verify_weighted_lemma_and_random_n14() -> None:
    print("=== 3. Weighted Lemma F(J)<=t^{C(J)}i(J) & Random Graphs n=9..14 ===")
    rng = random.Random(2026)
    tested_graphs = 0
    tested_c_cases = 0
    for n in range(9, 15):
        for trial in range(20):
            # Span sparse, avg_deg ~ 3, and denser graphs
            adj = [0] * n
            p_num = [2, 3, 5, 7][trial % 4]
            p_den = n if trial % 4 < 2 else 10
            for i in range(n):
                for j in range(i + 1, n):
                    if rng.randrange(p_den) < p_num:
                        adj[i] |= 1 << j
                        adj[j] |= 1 << i
            degs = [adj[v].bit_count() for v in range(n)]
            two_e = sum(degs)
            ind_cnt = count_ind(n, adj)
            for k in range(4):
                if two_e <= k * n:
                    dk = count_dr(n, adj, [k] * n)
                    require(dk <= ind_cnt, f"Random n={n} k={k} failure")
                    if dk == ind_cnt:
                        require(all(d == k for d in degs), f"Random n={n} k={k} false tie")
            # Sample varying r in {0..3}^n + arbitrary allowance c_v >= max(0, deg - 3)
            r = [rng.randrange(4) for _ in range(n)]
            dr = count_dr(n, adj, r)
            require((T_RATE ** sum(r)) * dr <= (T_RATE ** two_e) * ind_cnt, f"Random demand bound fail n={n}")
            if n <= 12:
                c = [max(0, degs[v] - 3) + rng.randrange(3) for v in range(n)]
                fj = count_good_f(n, adj, c)
                require(fj <= (T_RATE ** sum(c)) * ind_cnt, f"Weighted counting lemma fail n={n}")
                tested_c_cases += 1
            tested_graphs += 1
    print(f"  {tested_graphs} random graphs (n=9..14) + {tested_c_cases} arbitrary allowance checks PASS")


def verify_named_cubic_and_jalil() -> None:
    print("=== 4. Named Cubic Graphs & Jalil Family (k=4..8) ===")
    # K_4
    k4 = [15 ^ (1 << v) for v in range(4)]
    # K_{3,3}
    k33 = [0b111000, 0b111000, 0b111000, 0b000111, 0b000111, 0b000111]
    # Q_3 (3-cube)
    q3 = [sum(1 << (v ^ (1 << b)) for b in range(3)) for v in range(8)]
    # Petersen (n=10): outer 5-cycle 0..4, inner 5-star 5..9
    pet = [0] * 10
    for i in range(5):
        a, b = i, (i + 1) % 5
        pet[a] |= 1 << b
        pet[b] |= 1 << a
        pet[i] |= 1 << (i + 5)
        pet[i + 5] |= 1 << i
        c, d = 5 + i, 5 + ((i + 2) % 5)
        pet[c] |= 1 << d
        pet[d] |= 1 << c

    for name, n, adj, expected in [("K_4", 4, k4, 5), ("K_{3,3}", 6, k33, 15), ("Q_3", 8, q3, 35), ("Petersen", 10, pet, 76)]:
        require(all(adj[v].bit_count() == 3 for v in range(n)), f"{name} not cubic")
        ind_c = count_ind(n, adj)
        d3 = count_dr(n, adj, [3] * n)
        require(ind_c == expected and d3 == expected, f"{name}: D_3={d3}, i={ind_c}, expected={expected}")
        print(f"  {name:8s} (n={n:2d}): D_3 = i = {ind_c} (exact cubic tie)")

    # Jalil K_{k+2} U K_2 for k=4..8 (up to n=10: n=k+4 <= 12)
    for k in range(4, 9):
        n = k + 4
        adj = [0] * n
        for i in range(k + 2):
            adj[i] = ((1 << (k + 2)) - 1) ^ (1 << i)
        adj[k + 2] = 1 << (k + 3)
        adj[k + 3] = 1 << (k + 2)
        two_e = sum(a.bit_count() for a in adj)
        require(two_e == k * (k + 4) + 4 - k and two_e <= k * n, "Jalil degree sum check failed")
        dk = count_dr(n, adj, [k] * n)
        ind_c = count_ind(n, adj)
        exp_d = k + 3 + (k + 2) * (k + 1) // 2
        exp_i = 3 * (k + 3)
        require(dk == exp_d and ind_c == exp_i and dk > ind_c, f"Jalil k={k} mismatch: {dk} vs {ind_c}")
        print(f"  Jalil K_{k+2}+K_2 (k={k}, n={n:2d}): 2|E|={two_e}<=kn={k*n}, D_{k}={dk} > i={ind_c} (+{dk-ind_c})")


def main() -> None:
    verify_rational_certificates()
    verify_a000088_census()
    verify_weighted_lemma_and_random_n14()
    verify_named_cubic_and_jalil()
    print("TALETSKII_INDEPENDENT_PASS")


if __name__ == "__main__":
    main()
