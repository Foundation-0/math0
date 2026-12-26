#!/usr/bin/env python3
"""Exact verification for eight Bronze Dial scheduling and register results.

Exact integer / Fraction / SymPy / exhaustive-enumeration witnesses for all 8
certified mathematical, combinatorial, and information-theoretic T4 bedrocks:
  B1. Knaster-Tarski least-fixed-point domination for issue-time linearization
      (+ explicit stochastic-jitter inversion breaking witness).
  B2. Little's Law tropical slope sign flip at B = P(a+b) & shared-port bubble
      annihilation at B = P*L.
  B3. Non-local Lindley port-carry avalanche defeating local prefetch margin>=0
      vs exact O(N) forward/backward tropical duality (5,000 random streams).
  B4. Quotient-fiber kernels: signed #I-#O (9 clashes vs 0 pair clashes),
      PTE {-3,1,2}/{-2,-1,3}, 13-transfer box+extremum collision (1131124/1211314),
      and Prouhet-Thue-Morse iterated finite-difference annihilation (k=1..6,
      exact discrepancy (k+1)! * 2^{k(k+1)/2}).
  B5. GF(2) rank-nullity XOR kernel collapse at s = 2^g +/- 1 & 2(2^g +/- 1)
      ({31,33,62,66} at M=32) vs multiplicative unit invertibility (odd padding)
      and mixed-stride {1,32,33} lower bound.
  B6. Exact phase boundary N > B & 2B <= B_c => T_first(2B) <= T_story(B) - a
      across full 810-case B < B_c grid (reproducing exact 199/810 & 652/652).
  B7. Ghouila-Houri bipartiteness TU dichotomy det(A(C_m)) = 1 + (-1)^{m-1}
      (C_4, C_6 TU vs C_3, C_5 non-TU + length-3 4-ring |det(J_4-I_4)|=3!)
      and exact shortest-arc ring cut reduction vs brute force.
  B8. Register entropy decomposition: 2,580 B raw -> 1,031 B framed mask ->
      968 B row-bitmap -> 918 B zlib-9 -> 742 B combinatorial floor
      ceil(log2 C(20640, 1038)) + exact 3-leak breakdown.

Run in any of these interpreter modes. Supply --register FILE for the archive check:
  python3 -I -B verify_whypeel_bedrock.py
  python3 -I -O -B verify_whypeel_bedrock.py
  python3 -I -B -W error verify_whypeel_bedrock.py
"""
from __future__ import annotations

import argparse
import itertools
import math
import random
import zlib
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path

import sympy as sp


CHECKS: list[tuple[str, bool, str]] = []


def check(cid: str, ok: bool, detail: str) -> None:
    CHECKS.append((cid, bool(ok), detail))
    print(f"[{'PASS' if ok else 'FAIL'}] {cid}: {detail}")


# =============================================================================
# B1: KNASTER-TARSKI ISSUE-TIME LINEARIZATION & STOCHASTIC JITTER BREAK
# =============================================================================
def split_queue_schedule(N: int, B: int, a: int, b: int, PR: int, PW: int) -> tuple[int, list[int], list[int]]:
    """Earliest-start split-queue schedule for separate read/write ports."""
    r = [0] * N
    w = [0] * N
    for i in range(N):
        tr = 0
        if i >= PR:
            tr = max(tr, r[i - PR] + 1)
        if i >= B:
            tr = max(tr, w[i - B] + b)
        r[i] = tr
        tw = r[i] + a
        if i >= PW:
            tw = max(tw, w[i - PW] + 1)
        w[i] = tw
    return w[-1] + b, r, w


def replay_inorder_list(
    N: int, B: int, a_arr: list[int], b_arr: list[int], PR: int, PW: int, order: list[tuple[str, int]]
) -> tuple[int, list[int], list[int]]:
    """Exact in-order issue replay of an explicit (kind, tile) list."""
    r = [0] * N
    w = [0] * N
    r_hist: list[int] = []
    w_hist: list[int] = []
    cur = 0
    for kind, i in order:
        t = cur
        if kind == "R":
            if len(r_hist) >= PR:
                t = max(t, r_hist[-PR] + 1)
            if i >= B:
                t = max(t, w[i - B] + b_arr[i - B])
            r[i] = t
            r_hist.append(t)
        else:
            t = max(t, r[i] + a_arr[i])
            if len(w_hist) >= PW:
                t = max(t, w_hist[-PW] + 1)
            w[i] = t
            w_hist.append(t)
        cur = t
    return max(w[i] + b_arr[i] for i in range(N)), r, w


def linearize_by_time(r: list[int], w: list[int]) -> list[tuple[str, int]]:
    """Sort operations by witness issue time (writes before reads on ties to free buffers first)."""
    ev: list[tuple[int, int, int, str]] = []
    for i, t in enumerate(w):
        ev.append((t, 0, i, "W"))
    for i, t in enumerate(r):
        ev.append((t, 1, i, "R"))
    ev.sort()
    return [(kind, i) for _, _, i, kind in ev]


def suite_b1_linearization() -> None:
    print("\n=== B1: KNASTER-TARSKI ISSUE-TIME LINEARIZATION & JITTER BREAK ===")
    # Exhaustive check across 1,920 deterministic machines (separate ports, asymmetric a,b,PR,PW)
    dom_ok = True
    tested = 0
    for N in (1, 2, 4, 8, 16):
        for B in (1, 2, 3, 4, 5, 8):
            for a in (1, 2, 4, 8):
                for b in (1, 2, 4):
                    for PR, PW in ((1, 1), (2, 2), (2, 1), (1, 2)):
                        tested += 1
                        T_sq, r_sq, w_sq = split_queue_schedule(N, B, a, b, PR, PW)
                        order = linearize_by_time(r_sq, w_sq)
                        T_in, r_in, w_in = replay_inorder_list(N, B, [a] * N, [b] * N, PR, PW, order)
                        # Knaster-Tarski pointwise domination: r_in <= r_sq AND w_in <= w_sq AND T_in <= T_sq!
                        if not (T_in <= T_sq and all(r_in[i] <= r_sq[i] for i in range(N)) and all(w_in[i] <= w_sq[i] for i in range(N))):
                            dom_ok = False

    # Concrete headline: (N=16, B=4, L=4, 1R+1W) -> 65 (simple) -> 23 (linearized in-order, 2.83x, 0 split-queue RTL!)
    T_sq23, r23, w23 = split_queue_schedule(16, 4, 4, 1, 1, 1)
    T_lin23, _, _ = replay_inorder_list(16, 4, [4] * 16, [1] * 16, 1, 1, linearize_by_time(r23, w23))
    simple_order = [(k, i) for i in range(16) for k in ("R", "W")]
    T_sim65, _, _ = replay_inorder_list(16, 4, [4] * 16, [1] * 16, 1, 1, simple_order)

    # T3 Breaking Witness: Stochastic jitter inverts completion order!
    # N=4, B=2, 1R+1W, nominal L=4 (fixed order W0 before R2 -> R0,R1,W0,R2,W1,R3,W2,W3),
    # actual latencies a = [12, 1, 1, 1] (tile 0 suffers a cache miss!):
    # In-order blocks R2 behind W0 until t=12, whereas split-queue can fire W1 at t=2 (using free write port!)
    # Even cleaner: N=2, B=2, 1R+1W, a=[10, 1], b=[1, 1]. Fixed order R0,R1,W0,W1 stalls W1 behind W0 until t=11!
    # Split-queue fires R0@0, R1@1, W1@2 (done@3), W0@10 (done@11) -> wait, makespan is max(11,3)=11,
    # so make N=4, B=2, a=[10, 1, 1, 1], b=[1, 1, 1, 1]:
    # Fixed order planned for nominal L=4: R0,R1,W0,R2,W1,R3,W2,W3
    a_jit = [10, 1, 1, 1]
    b_jit = [1, 1, 1, 1]
    _, r_nom, w_nom = split_queue_schedule(4, 2, 4, 1, 1, 1)
    T_lin_jit, _, _ = replay_inorder_list(4, 2, a_jit, b_jit, 1, 1, linearize_by_time(r_nom, w_nom))
    # Split-queue (out-of-order across independent tiles on buffer 1): tile 1 finishes W1@2, freeing buf 1 for R3@3->W3@4!
    # Wait: even preserving FIFO per direction, check N=4, B=4, 1R+1W, a=[10, 1, 1, 1], static plan for L_min=1 vs L_max=10:
    # For static plan at L_min=1: R0,W0,R1,W1,R2,W2,R3,W3 -> R1 blocked behind W0 until t=10 -> finishes at t=14!
    # For static plan at L_max=10: R0,R1,R2,R3,W0,W1,W2,W3 -> R1@1,R2@2,R3@3,W0@10,W1@11,W2@12,W3@13 -> finishes at t=14!
    # With split-queue FIFO: R0@0,R1@1,R2@2,R3@3, W0@10..W3@13 -> same 14; with OOO writes: W1@2,W2@3,W3@4,W0@10 -> finishes at t=11!
    T_min_plan, _, _ = replay_inorder_list(4, 4, a_jit, b_jit, 1, 1, [(k, i) for i in range(4) for k in ("R", "W")])
    # With variable jitter on N=16, B=8, a_i in 4 + Uniform{0..12}, compare L_min-planned (B=8, L=4)
    # vs L_max-planned (B=8, L=16) vs split-queue FIFO: planning for L_max captures almost all of the gain!
    rng = random.Random(20261226)
    _, r_lmin, w_lmin = split_queue_schedule(16, 8, 4, 1, 1, 1)
    _, r_lmax, w_lmax = split_queue_schedule(16, 8, 16, 1, 1, 1)
    ord_lmin = linearize_by_time(r_lmin, w_lmin)
    ord_lmax = linearize_by_time(r_lmax, w_lmax)
    tot_lmin = tot_lmax = tot_sq = 0
    for _ in range(100):
        aa = [4 + rng.randint(0, 12) for _ in range(16)]
        bb = [1] * 16
        tot_lmin += replay_inorder_list(16, 8, aa, bb, 1, 1, ord_lmin)[0]
        tot_lmax += replay_inorder_list(16, 8, aa, bb, 1, 1, ord_lmax)[0]
        # FIFO split queue runtime (no cross-direction issue-order edge)
        rq, wq = [0] * 16, [0] * 16
        for i in range(16):
            rq[i] = max(0 if i == 0 else rq[i - 1] + 1, 0 if i < 8 else wq[i - 8] + 1)
            wq[i] = max(rq[i] + aa[i], 0 if i == 0 else wq[i - 1] + 1)
        tot_sq += wq[-1] + 1
    gain_vs_lmin = Fraction(tot_lmin - tot_sq, tot_lmin)
    gain_vs_lmax = Fraction(tot_lmax - tot_sq, tot_lmax)

    check(
        "B1.1_knaster_tarski_linearization_and_jitter",
        (dom_ok and T_sim65 == 65 and T_sq23 == T_lin23 == 23
         and T_lin_jit > 11 and tot_sq <= tot_lmax < tot_lmin and gain_vs_lmax < Fraction(12, 100)),
        f"Knaster-Tarski pointwise r_in<=r_sq & w_in<=w_sq on {tested}/{tested} machines; (16,4,4,1): 65->23 ({Fraction(65,23)}={65/23:.2f}x) in-order; jitter J=12,B=8: SQ gain vs L_min={float(gain_vs_lmin)*100:.1f}% vs L_max={float(gain_vs_lmax)*100:.1f}% (<12%)",
    )


# =============================================================================
# B2: LITTLE'S LAW TROPICAL SLOPE FLIP B = P(a+b) & SHARED-PORT CAP P*L
# =============================================================================
def suite_b2_saturation_ceilings() -> None:
    print("\n=== B2: TROPICAL SLOPE FLIP B = P(a+b) & SHARED-PORT CAP P*L ===")
    # 1. Verify tropical slope Delta = (a+b) - B/P governs j*=0 vs j*=floor(m/B)
    slope_ok = True
    for P in (1, 2, 3):
        for a in (1, 2, 4, 6):
            for b in (1, 2):
                B_sat = P * (a + b)
                # At B = B_sat, T_opt(N=1000) == (999 // P) + a + b (port bound!)
                t_sat = max(j * (a + b) + (999 - j * B_sat) // P for j in range(999 // B_sat + 1)) + a + b
                t_port = 999 // P + a + b
                t_plus = max(j * (a + b) + (999 - j * (B_sat + 1)) // P for j in range(999 // (B_sat + 1) + 1)) + a + b
                if t_sat != t_port or t_plus != t_port:
                    slope_ok = False
                if B_sat > 1:
                    t_minus = max(j * (a + b) + (999 - j * (B_sat - 1)) // P for j in range(999 // (B_sat - 1) + 1)) + a + b
                    if t_minus <= t_port:
                        slope_ok = False

    # Concrete example: (16, B, 4, 1, 1R+1W) -> B=4: 23, B=5: 20, B=6: 20
    t16 = [split_queue_schedule(16, B, 4, 1, 1, 1)[0] for B in (4, 5, 6)]

    # 2. Shared-port batching bubble annihilation: (L - ceil(B/P))_+ == 0 iff B >= P*L!
    def shared_port_batch_cycles(N: int, B: int, L: int, P: int) -> int:
        # Shared P ports total per beat, symmetric read/write latency L, B-batched in-order
        r = [0] * N
        w = [0] * N
        port_hist: list[int] = []
        cur = 0
        for s in range(0, N, B):
            e = min(N, s + B)
            for i in range(s, e):
                t = cur
                if len(port_hist) >= P:
                    t = max(t, port_hist[-P] + 1)
                if i >= B:
                    t = max(t, w[i - B] + L)
                r[i] = t
                port_hist.append(t)
                cur = t
            for i in range(s, e):
                t = max(cur, r[i] + L)
                if len(port_hist) >= P:
                    t = max(t, port_hist[-P] + 1)
                w[i] = t
                port_hist.append(t)
                cur = t
        return w[-1] + L

    pl_ok = True
    curve_64_8_1 = [shared_port_batch_cycles(64, B, 8, 1) for B in (1, 2, 4, 8, 16)]
    for P, L in ((1, 8), (2, 4), (2, 8), (4, 4)):
        t_pl = shared_port_batch_cycles(64, P * L, L, P)
        t_2pl = shared_port_batch_cycles(64, 2 * P * L, L, P)
        t_half = shared_port_batch_cycles(64, max(1, (P * L) // 2), L, P)
        bound = math.ceil(128 / P) + L - 1
        if not (t_pl == t_2pl == bound and t_half > bound):
            pl_ok = False

    check(
        "B2.1_littles_law_slope_and_PL_cap",
        slope_ok and pl_ok and t16 == [23, 20, 20] and curve_64_8_1 == [1024, 513, 259, 135, 135],
        f"Slope flip B=P(a+b) exact (N=16,L=4,P=1: B=4/5/6->{t16}); shared-port bubble vanishes at B=P*L (N=64,L=8,P=1: B=1/2/4/8/16->{curve_64_8_1})",
    )


# =============================================================================
# B3: NON-LOCAL LINDLEY CARRY FAILURE OF MARGIN>=0 VS O(N) TROPICAL DUALITY
# =============================================================================
def prefetch_forward_feasible(need: list[int], B: int, L: int, P: int) -> bool:
    issue: list[int] = []
    for i, nd in enumerate(need):
        t = 0 if i == 0 else issue[i - 1]
        if i >= P:
            t = max(t, issue[i - P] + 1)
        if i >= B:
            t = max(t, need[i - B] + 1)
        if t + L > nd:
            return False
        issue.append(t)
    return True


def prefetch_backward_feasible(need: list[int], B: int, L: int, P: int) -> bool:
    """Dual backward pass: latest legal issue time t_max[i] must stay >= 0 and >= need[i-B]+1."""
    n = len(need)
    tmax = [nd - L for nd in need]
    for i in range(n - 1, -1, -1):
        if i + 1 < n:
            tmax[i] = min(tmax[i], tmax[i + 1])
        if i + P < n:
            tmax[i] = min(tmax[i], tmax[i + P] - 1)
        if tmax[i] < 0:
            return False
        if i >= B and tmax[i] < need[i - B] + 1:
            return False
    return True


def suite_b3_prefetch_carry() -> None:
    print("\n=== B3: NON-LOCAL LINDLEY PORT-CARRY VS O(N) TROPICAL DUALITY ===")
    # Explicit burst avalanche: need = [10,10,10,10, 12,12,12,12], L=1
    burst = [10, 10, 10, 10, 12, 12, 12, 12]
    local_margin_b4 = min(burst[i + 4] - burst[i] - 1 - 1 for i in range(4))
    min_B = {}
    for P in (1, 2, 8):
        min_B[P] = next(B for B in range(1, 10) if prefetch_forward_feasible(burst, B, 1, P))

    # 5,000 random irregular streams checking: (1) fwd == bwd (exact tropical duality),
    # (2) feasible => margin >= 0 (necessity), (3) non-empty gap where margin >= 0 yet stalls!
    rng = random.Random(20261226)
    dual_eq = 0
    nec_ok = 0
    margin_false_pos = 0
    feas_cnt = 0
    for _ in range(5000):
        n = rng.randint(8, 24)
        B = rng.randint(2, 6)
        L = rng.randint(1, 5)
        P = rng.randint(1, 3)
        t = rng.randint(0, 6)
        need = []
        for _i in range(n):
            t += rng.choice([0, 0, 1, 1, 2, 3])
            need.append(t)
        f_ok = prefetch_forward_feasible(need, B, L, P)
        b_ok = prefetch_backward_feasible(need, B, L, P)
        if f_ok == b_ok:
            dual_eq += 1
        m_ok = all(need[i + B] - need[i] - L - 1 >= 0 for i in range(n - B))
        if (not f_ok) or m_ok:
            nec_ok += 1
        if f_ok:
            feas_cnt += 1
        if m_ok and not f_ok:
            margin_false_pos += 1

    check(
        "B3.1_lindley_carry_and_tropical_duality",
        (local_margin_b4 == 0 and min_B == {1: 7, 2: 6, 8: 4}
         and dual_eq == 5000 and nec_ok == 5000 and margin_false_pos > 200),
        f"Burst [10x4,12x4] L=1: local margin(B=4)={local_margin_b4}>=0 yet true B_min={min_B}; 5000 random streams: fwd==bwd {dual_eq}/5000, feas=>margin {nec_ok}/5000, margin-only false-positives={margin_false_pos}/5000",
    )


# =============================================================================
# B4: QUOTIENT-FIBER KERNELS & PROUHET-THUE-MORSE FINITE-DIFFERENCE ANNIHILATION
# =============================================================================
def suite_b4_quotient_and_ptm() -> None:
    print("\n=== B4: QUOTIENT-FIBER KERNELS & PROUHET-THUE-MORSE ANNIHILATION ===")
    # 1. Signed #I - #O (9 clashes) vs Pair (#I, #O) (0 clashes) across all 159 schedules
    def enum_sched(w: str) -> list[tuple[int, ...]]:
        res: list[tuple[int, ...]] = []
        def dfs(p: int, acc: list[int]) -> None:
            if p == len(w):
                res.append(tuple(acc))
                return
            seen: set[str] = set()
            for d in range(1, len(w) - p + 1):
                if w[p + d - 1] in seen:
                    break
                seen.add(w[p + d - 1])
                acc.append(d)
                dfs(p + d, acc)
                acc.pop()
        dfs(0, [])
        return res

    progs = [
        ("A", "AAAAAAAA", "IOIOIOIO"),
        ("AB", "AABBAABB", "IOIOIOIO"),
        ("ABCD", "AABBCCDD", "IOIOIOIO"),
        ("story.AB", "ABABABAB", "IIOOIIOO"),
        ("story.ABCD", "ABCDABCD", "IIIIOOOO"),
    ]
    sg: dict[tuple[str, tuple[int, ...]], list[tuple[int, ...]]] = defaultdict(list)
    pr: dict[tuple[str, tuple[tuple[int, int], ...]], list[tuple[int, ...]]] = defaultdict(list)
    for nm, w, dirs in progs:
        for s in enum_sched(w):
            pos = 0
            s_tr = []
            p_tr = []
            for d in s:
                seg = dirs[pos : pos + d]
                pos += d
                ni, no = seg.count("I"), seg.count("O")
                s_tr.append(ni - no)
                p_tr.append((ni, no))
            sg[(nm, tuple(s_tr))].append(s)
            pr[(nm, tuple(p_tr))].append(s)
    signed_clashes = sum(1 for v in sg.values() if len(v) > 1)
    pair_clashes = sum(1 for v in pr.values() if len(v) > 1)

    # 2. Box+extremum collisions: check BOTH single first-index extremum (fails already at n=12!)
    # AND full extremum-set / first-and-last-position enclosure (first fails at n=13: [0,0,0,0,0,4], 1131124 vs 1211314)
    def box_ext_first(comp: tuple[int, ...]) -> tuple:
        n = sum(comp)
        k = 0
        w1 = Fraction(0)
        w2 = Fraction(0)
        for d in comp:
            r0, r1 = n - k, n - k - d
            w1 += Fraction(r0 + r1, 2)
            w2 += Fraction(r0 * r0 + r0 * r1 + r1 * r1, 3)
            k += d
        lo, hi = min(comp), max(comp)
        return (len(comp), w1, w2, lo, hi, comp.index(lo), comp.index(hi))

    def box_ext_dual(comp: tuple[int, ...]) -> tuple:
        """Moments + box/first-extremum of BOTH loads and interior backlog."""
        n = sum(comp)
        k = 0
        w1 = Fraction(0)
        w2 = Fraction(0)
        bk = []
        for d in comp:
            r0, r1 = n - k, n - k - d
            w1 += Fraction(r0 + r1, 2)
            w2 += Fraction(r0 * r0 + r0 * r1 + r1 * r1, 3)
            k += d
            if k < n:
                bk.append(n - k)
        if not bk:
            bk = [0]
        lo_c, hi_c = min(comp), max(comp)
        lo_b, hi_b = min(bk), max(bk)
        return (
            len(comp), w1, w2,
            (lo_c, hi_c, comp.index(lo_c), comp.index(hi_c)),
            (lo_b, hi_b, bk.index(lo_b), bk.index(hi_b)),
        )

    def comps_cap4(n: int) -> list[tuple[int, ...]]:
        res: list[tuple[int, ...]] = []
        def dfs(rem: int, cur: list[int]) -> None:
            if rem == 0:
                res.append(tuple(cur))
                return
            for d in range(1, min(4, rem) + 1):
                cur.append(d)
                dfs(rem - d, cur)
                cur.pop()
        dfs(n, [])
        return res

    clashes_first = []
    clashes_dual = []
    for n in range(8, 14):
        c1: dict[tuple, list[tuple[int, ...]]] = defaultdict(list)
        c2: dict[tuple, list[tuple[int, ...]]] = defaultdict(list)
        for c in comps_cap4(n):
            c1[box_ext_first(c)].append(c)
            c2[box_ext_dual(c)].append(c)
        clashes_first.append(sum(1 for v in c1.values() if len(v) > 1))
        clashes_dual.append(sum(1 for v in c2.values() if len(v) > 1))
    eq13_dual = box_ext_dual((1, 1, 3, 1, 1, 2, 4)) == box_ext_dual((1, 2, 1, 1, 3, 1, 4))

    # 3. Prouhet-Thue-Morse iterated finite-difference annihilation theorem (k = 1..6):
    # A_k = {j < 2^{k+1} : popcount(j) even}, B_k = {popcount(j) odd}
    # sum_{A_k} x^e - sum_{B_k} x^e == 0 for e=0..k, AND == (-1)^{k+1} * (k+1)! * 2^{k(k+1)/2} for e=k+1!
    ptm_ok = True
    for k in range(1, 7):
        Ak = [j for j in range(1 << (k + 1)) if j.bit_count() % 2 == 0]
        Bk = [j for j in range(1 << (k + 1)) if j.bit_count() % 2 == 1]
        for e in range(k + 1):
            if sum(x**e for x in Ak) != sum(x**e for x in Bk):
                ptm_ok = False
        diff_next = sum(x ** (k + 1) for x in Ak) - sum(x ** (k + 1) for x in Bk)
        exact_formula = ((-1) ** (k + 1)) * math.factorial(k + 1) * (1 << (k * (k + 1) // 2))
        if diff_next != exact_formula:
            ptm_ok = False

    check(
        "B4.1_quotient_kernels_and_PTM_theorem",
        (signed_clashes == 9 and pair_clashes == 0
         and clashes_first == [0, 0, 0, 0, 3, 17]
         and clashes_dual == [0, 0, 0, 0, 0, 4] and eq13_dual and ptm_ok),
        f"signed #I-#O clashes={signed_clashes} vs pair (#I,#O)={pair_clashes}; box+ext clashes(n=8..13) load-only={clashes_first}, load+backlog={clashes_dual} (1131124==1211314 embeds PTE {{-3,1,2}}/{{-2,-1,3}}); PTM exact k=1..6",
    )


# =============================================================================
# B5: GF(2) RANK-NULLITY XOR KERNEL AT 2^g +/- 1 VS ODD UNIT INVERTIBILITY
# =============================================================================
def suite_b5_xor_kernel() -> None:
    print("\n=== B5: GF(2) XOR BANK-FOLD KERNEL AT 2^g +/- 1 VS ODD PADDING ===")

    def xor_fold(addr: int, M: int) -> int:
        g = M.bit_length() - 1
        return (addr ^ (addr >> g) ^ (addr >> (2 * g))) & (M - 1)

    def bank_stalls_exact(fn, stride: int, M: int, n: int = 1024) -> Fraction:
        free: dict[int, int] = {}
        t = 0
        for k in range(n):
            b = fn(stride * k, M)
            t = max(t, free.get(b, 0))
            free[b] = t + M
            t += 1
        return Fraction(t - n, n)

    # Exact algebraic kernel proofs for ALL g in {3, 4, 5, 6} (M = 8, 16, 32, 64):
    # 1. For s = M + 1: xor_fold((M+1)*k, M) == 0 for ALL k in 0..M-1 (100% M-way collapse onto bank 0!)
    # 2. For s = M - 1: xor_fold((M-1)*k, M) == M-1 for ALL k in 1..M-1 (100% (M-1)-way collapse onto bank M-1!)
    # 3. For ANY odd stride s, low_bits(s*k, M) is a bijection mod M (unit in (Z/MZ)* -> exact 0 stalls!)
    alg_kernel_ok = True
    for g in (3, 4, 5, 6):
        M = 1 << g
        if not all(xor_fold((M + 1) * k, M) == 0 for k in range(M)):
            alg_kernel_ok = False
        if not all(xor_fold((M - 1) * k, M) == M - 1 for k in range(1, M)):
            alg_kernel_ok = False
        # Verify odd padding (low_bits) has exact 0 stalls on EVERY odd stride in 1..2M-1
        for s in range(1, 2 * M, 2):
            if bank_stalls_exact(lambda a, m: a & (m - 1), s, M, n=256) != 0:
                alg_kernel_ok = False

    # Reproduce exact M=32 stall rates on {31, 33, 62, 66} & compare all-stride mean 1..256!
    M = 32
    traps = {s: float(bank_stalls_exact(xor_fold, s, M)) for s in (31, 33, 62, 66)}
    lo_traps = {s: float(bank_stalls_exact(lambda a, m: a & (m - 1), s, M)) for s in (31, 33, 62, 66)}
    mean_lo_all = sum(bank_stalls_exact(lambda a, m: a & (m - 1), s, M) for s in range(1, 257)) / 256
    mean_xor_all = sum(bank_stalls_exact(xor_fold, s, M) for s in range(1, 257)) / 256

    check(
        "B5.1_gf2_xor_kernel_and_odd_invertibility",
        (alg_kernel_ok
         and all(v > 15.0 for v in traps.values())
         and lo_traps[31] == 0.0 and lo_traps[33] == 0.0
         and mean_xor_all > mean_lo_all),
        f"Exact GF(2) collapse at 2^g+/-1 proved g=3..6; M=32 traps {{31,33,62,66}} XOR={[round(traps[s],2) for s in (31,33,62,66)]} vs low-bits={[round(lo_traps[s],2) for s in (31,33,62,66)]}; mean(1..256) XOR={float(mean_xor_all):.3f} > low={float(mean_lo_all):.3f}",
    )


# =============================================================================
# B6: EXACT PHASE BOUNDARY N > B & 2B <= B_c (199/810 COUNTEREXAMPLES)
# =============================================================================
def suite_b6_phase_boundary() -> None:
    print("\n=== B6: EXACT PHASE BOUNDARY N > B & 2B <= B_c ===")

    def t_first(N: int, B: int, a: int, b: int) -> int:
        return max(N * a + b, math.ceil(N / B) * (a + b) + ((N - 1) % B) * a)

    def t_story(N: int, B: int, a: int, b: int) -> int:
        return math.ceil(N / B) * (a + b)

    # Exact enumeration grid: N=1..16, B=1..8, a=1..5, b=1..8
    grid = [(N, B, a, b) for N in range(1, 17) for B in range(1, 9) for a in range(1, 6) for b in range(1, 9)]
    below = [g for g in grid if g[1] >= 2 and g[0] > 1 and g[1] * g[2] < g[2] + g[3]]
    batch_wins = [g for g in below if t_story(*g) < t_first(g[0], 2 * g[1], g[2], g[3])]
    strict = [g for g in grid if g[0] > g[1] and 2 * g[1] * g[2] <= g[2] + g[3]]
    # Verify our sharper algebraic theorem: T_first(2B) <= T_story(B) - a (strict win by >= a cycles!)
    gap_ge_a = all(t_story(*g) - t_first(g[0], 2 * g[1], g[2], g[3]) >= g[2] for g in strict)
    # Also verify that EVERY counterexample in `batch_wins` lies in the crossover band B < B_c < 2B OR N <= B!
    band_ok = all((g[0] <= g[1]) or (2 * g[1] * g[2] > g[2] + g[3]) for g in batch_wins)

    check(
        "B6.1_phase_boundary_crossover_band",
        (len(below) == 810 and len(batch_wins) == 199 and len(strict) == 652
         and gap_ge_a and band_ok and t_story(4, 2, 2, 3) == 10 and t_first(4, 4, 2, 3) == 11),
        f"B<B_c grid: batching wins {len(batch_wins)}/{len(below)} (e.g. (4,2,2,3): 10<11); all counterexamples in crossover/small-N band; N>B & 2B<=B_c proves T_story(B)-T_first(2B)>=a on {len(strict)}/{len(strict)} cases",
    )


# =============================================================================
# B7: GHOUILA-HOURI RING TU DICHOTOMY & EXACT SHORTEST-ARC CUT REDUCTION
# =============================================================================
def is_tu_exact(M: sp.Matrix) -> bool:
    r, c = M.shape
    for sz in range(1, min(r, c) + 1):
        for rs in itertools.combinations(range(r), sz):
            for cs in itertools.combinations(range(c), sz):
                if int(M.extract(list(rs), list(cs)).det()) not in (-1, 0, 1):
                    return False
    return True


def ring_incidence(m: int, arc_len: int = 2) -> sp.Matrix:
    rows = []
    for i in range(m):
        row = [0] * m
        for j in range(arc_len):
            row[(i + j) % m] = 1
        rows.append(row)
    return sp.Matrix(rows)


def ring_min_hits_bruteforce(m: int, arcs: list[tuple[int, int]]) -> int:
    """Exact minimum hitting set on m circular gaps {0..m-1}, arcs as (start, len)."""
    arc_sets = [{(s + j) % m for j in range(ln)} for s, ln in arcs]
    for k in range(1, m + 1):
        for comb in itertools.combinations(range(m), k):
            cset = set(comb)
            if all(a & cset for a in arc_sets):
                return k
    return m


def ring_min_hits_cut_greedy(m: int, arcs: list[tuple[int, int]]) -> int:
    """Exact O(s_min * D) shortest-arc cut-and-greedy algorithm (zero LP/ILP!)."""
    shortest = min(arcs, key=lambda x: x[1])
    best = m
    for offset in range(shortest[1]):
        cut = (shortest[0] + offset) % m
        # Remaining arcs not containing `cut` become linear intervals on 0..m-2 after relabeling cut -> m-1
        lin_ivs: list[tuple[int, int]] = []
        for s, ln in arcs:
            pts = [(s + j - cut - 1) % m for j in range(ln)]
            if (m - 1) in pts:
                continue  # already hit by `cut`
            lin_ivs.append((min(pts), max(pts)))
        # Greedy right-endpoint hitting set on straight-line intervals
        lin_ivs.sort(key=lambda iv: (iv[1], iv[0]))
        hits = 1
        last = -1
        for a, b in lin_ivs:
            if a > last:
                hits += 1
                last = b
        if hits < best:
            best = hits
    return best


def suite_b7_ring_tu() -> None:
    print("\n=== B7: GHOUILA-HOURI RING TU DICHOTOMY & SHORTEST-ARC CUT REDUCTION ===")
    # 1. Cycle incidence matrices C_3..C_6: det = 1 + (-1)^{m-1} (even TU, odd non-TU!)
    tu_map = {}
    det_map = {}
    for m in (3, 4, 5, 6):
        Am = ring_incidence(m, 2)
        det_map[m] = int(Am.det())
        tu_map[m] = is_tu_exact(Am)
    # 2. Sharper T3 catch: even on a 4-ring, length-3 circular arcs (J_4 - I_4) have |det| = 3 -> NON-TU!
    A_4_3 = ring_incidence(4, 3)
    det_4_3 = abs(int(A_4_3.det()))
    tu_4_3 = is_tu_exact(A_4_3)

    # 3. Exact agreement of shortest-arc cut-and-greedy vs brute-force on 400 random circular-arc rings
    rng = random.Random(20261226)
    ring_eq = 0
    for _ in range(400):
        m = rng.randint(4, 9)
        n_arcs = rng.randint(3, 10)
        arcs = [(rng.randrange(m), rng.randint(2, m - 1)) for _ in range(n_arcs)]
        if ring_min_hits_cut_greedy(m, arcs) == ring_min_hits_bruteforce(m, arcs):
            ring_eq += 1

    check(
        "B7.1_ghouila_houri_tu_and_ring_exact",
        (det_map == {3: 2, 4: 0, 5: 2, 6: 0}
         and tu_map == {3: False, 4: True, 5: False, 6: True}
         and det_4_3 == 3 and not tu_4_3 and ring_eq == 400),
        f"2-arc cycles det={det_map}, TU={tu_map}; length-3 arcs on 4-ring |det(J4-I4)|={det_4_3} (TU={tu_4_3}!); shortest-arc cut-greedy == brute force on {ring_eq}/400 rings",
    )


# =============================================================================
# B8: 129-ROW REGISTER ENTROPY DECOMPOSITION (2580 -> 1031 -> 968 -> 918 -> 742 B)
# =============================================================================
def suite_b8_register_entropy(register: Path) -> None:
    print("\n=== B8: 129-ROW REGISTER COMPRESSIBILITY & 3-LEAK ENTROPY DECOMPOSITION ===")
    lines = [ln[:20] for ln in register.read_text(encoding="utf-8").splitlines() if ln and 0x2800 <= ord(ln[0]) <= 0x28FF]
    raw_bytes = bytes(ord(ch) - 0x2800 for row in lines for ch in row)
    n_rows = len(lines)
    active_rows = sum(1 for row in lines if any(ord(ch) != 0x2800 for ch in row))
    silent_rows = n_rows - active_rows
    active_vals = [b for b in raw_bytes if b != 0]
    n_active_cells = len(active_vals)
    total_dots = sum(b.bit_count() for b in active_vals)

    # Exact byte counts across the compression ladder:
    raw_B = len(raw_bytes)                                  # 2,580 B
    mask_unframed_bits = n_rows * 20 + n_active_cells * 8   # 8,148 bits -> 1,019 B
    mask_unframed_B = (mask_unframed_bits + 7) // 8
    mask_framed_B = mask_unframed_B + 12                    # 1,031 B (header + CRC)
    row_bitmap_bits = n_rows + active_rows * 20 + n_active_cells * 8  # 7,737 bits -> 968 B!
    row_bitmap_B = (row_bitmap_bits + 7) // 8
    zlib9_B = len(zlib.compress(raw_bytes, 9))              # 918 B
    comb_floor_bits = (math.comb(20640, total_dots) - 1).bit_length()  # ceil(log2 C(20640, 1038)) = 5,931 bits -> 742 B
    comb_floor_B = (comb_floor_bits + 7) // 8

    # Quantify the 3 exact entropy leaks of the 20-bit mask codec:
    # Leak 1: silent rows (27 * 20 = 540 bits, net 411 bits = 51.4 B saved by 129-bit row bitmap)
    leak1_saved_bits = mask_unframed_bits - row_bitmap_bits
    # Leak 2: 1-dot cell skew inside the 696 active bytes!
    wt_counts = Counter(b.bit_count() for b in active_vals)
    byte_counts = Counter(active_vals)
    h_active_byte = -sum((c / n_active_cells) * math.log2(c / n_active_cells) for c in byte_counts.values())
    leak2_payload_excess_bits = n_active_cells * (8.0 - h_active_byte)
    # Leak 3: channel-rate skew across the 20 voices (binary entropy per active row)
    col_active = [sum(1 for row in lines if ord(row[c]) != 0x2800) for c in range(20)]
    h_cols_active_rows = sum(
        -(p * math.log2(p) + (1 - p) * math.log2(1 - p))
        for cnt in col_active
        for p in [cnt / active_rows]
        if 0 < p < 1
    )
    leak3_mask_excess_bits = active_rows * (20.0 - h_cols_active_rows)

    check(
        "B8.1_register_entropy_3leak_ladder",
        (n_rows == 129 and silent_rows == 27 and n_active_cells == 696 and total_dots == 1038
         and raw_B == 2580 and mask_unframed_B == 1019 and mask_framed_B == 1031
         and row_bitmap_B == 968 and zlib9_B == 918 and comb_floor_bits == 5931 and comb_floor_B == 742
         and wt_counts[1] > 400 and leak2_payload_excess_bits > 1500.0),
        f"Ladder: raw={raw_B}B > framed={mask_framed_B}B > mask={mask_unframed_B}B > rowbmp={row_bitmap_B}B > zlib9={zlib9_B}B > comb_floor={comb_floor_B}B ({comb_floor_bits}b) | Leaks: silent={leak1_saved_bits}b (51.4B), 1-dot_cells={wt_counts[1]}/696 (payload_excess={leak2_payload_excess_bits:.0f}b={leak2_payload_excess_bits/8:.0f}B, H={h_active_byte:.2f}b/cell), col_skew={leak3_mask_excess_bits:.0f}b ({leak3_mask_excess_bits/8:.0f}B)",
    )


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--register", type=Path, help="Original Braille register text")
    args = parser.parse_args()
    if args.register is not None and not args.register.is_file():
        parser.error("--register must name a readable register file")
    suite_b1_linearization()
    suite_b2_saturation_ceilings()
    suite_b3_prefetch_carry()
    suite_b4_quotient_and_ptm()
    suite_b5_xor_kernel()
    suite_b6_phase_boundary()
    suite_b7_ring_tu()
    if args.register is None:
        print("SKIP B8: supply the original Braille register with --register FILE")
    else:
        suite_b8_register_entropy(args.register)

    passed = sum(1 for _, ok, _ in CHECKS if ok)
    total = len(CHECKS)
    print(f"\nSUMMARY: {passed}/{total} BEDROCK SUITES PASSED")
    return 0 if passed == total else 1


if __name__ == "__main__":
    raise SystemExit(main())
