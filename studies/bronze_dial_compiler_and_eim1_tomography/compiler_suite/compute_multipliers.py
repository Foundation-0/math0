#!/usr/bin/env python3
"""model checks: numeric checks behind PURE_SYSTEMS_COMPUTE_MULTIPLIERS.md. Exact model results; no hardware is timed."""
import itertools, math, os, sys
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from suite_common import LCG, Checks, cdiv
from dial_compiler import (Machine, half_duplex_schedule, linearize, loop_plan, run_in_order, run_split_queues, saturating_buffers,
                           saturating_buffers_shared, synthesize, t_retimed, t_simple, turnaround_capacity, violations)


# ---------------------------------------------------------------------- X1 half-duplex turnaround
def full_rate_possible(B, a, b, P):
    """Exact: is there ANY infinite schedule that uses all P shared ports in every cycle? Builds the whole state graph and trims it."""
    s0 = ((0,) * (a - 1), 0, (0,) * (b - 1), B)
    todo, full = [s0], {s0: []}
    while todo:
        s = todo.pop()
        rp, rdy, wp, fr = s
        for x in range(min(P, fr) + 1):
            for y in range(min(P - x, rdy) + 1):
                rq, wq = (x,) + rp, (y,) + wp
                z = (rq[:-1], rdy - y + rq[-1], wq[:-1], fr - x + wq[-1])
                if z not in full:
                    full[z] = []
                    todo.append(z)
                if x + y == P:
                    full[s].append(z)
    live, dead = set(full), [None]
    while dead:
        dead = [s for s in live if not any(z in live for z in full[s])]
        live.difference_update(dead)
    return bool(live)


def capacity_brute(II, dist, P):
    return max(sum(x) for x in itertools.product(range(P + 1), repeat=II) if all(x[s] + x[(s - dist) % II] <= P for s in range(II)))


def half_duplex_gain(a, b, n=512):
    """(buffers, best old plan, turnaround plan, buffers the old plans need to be within 1% of the turnaround plan), one shared port."""
    B = saturating_buffers_shared(a, b, 1)
    old = lambda k: synthesize(Machine(n, k, a, b, shared_ports=1), "portfolio").cycles
    new = run_in_order(Machine(n, B, a, b, shared_ports=1), linearize(*half_duplex_schedule(n, a, b, 1)))[0]
    return B, old(B), new, next(k for k in range(B, 4 * (a + b)) if 100 * old(k) <= 101 * new)


# ---------------------------------------------------------------------- X2 residency
def residency_rate(S, F, B, per_context_rate, ports):
    """Tiles per cycle when S slots hold contexts of B buffers + F fixed slots each, all sharing `ports` read and write ports."""
    return min(Fr(ports), S // (B + F) * per_context_rate)


def run_contexts(K, n, B, a, b, own, total):
    """K contexts, each with private buffers and `own` ports, sharing `total` ports. Round-robin tile order. Returns cycles."""
    r, w, use, mine, last = {}, {}, {}, {}, 0
    for i in range(n):
        for k in range(K):
            t = max(last if own == total else 0, w[k, i - B] + b if i >= B else 0, r[k, i - 1] if i else 0)
            while use.get(t, 0) >= total or mine.get((k, t), 0) >= own:
                t += 1
            use[t], mine[k, t] = use.get(t, 0) + 1, mine.get((k, t), 0) + 1
            r[k, i], w[k, i], last = t, t + a, t
    return max(w.values()) + b


# ---------------------------------------------------------------------- X3 irregular streams
def latest_plan(need, L, P):
    """Latest useful issue times (negative = needs a lead-in). The pointwise-latest zero-stall plan, so also the least occupancy."""
    n, s = len(need), [0] * len(need)
    for i in reversed(range(n)):
        s[i] = min([need[i] - L] + ([s[i + P] - 1] if i + P < n else []) + ([s[i + 1]] if i + 1 < n else []))
    return s


def lead_and_buffers(need, L, P):
    s, freed, B = latest_plan(need, L, P), 0, 1
    for i in range(len(need)):
        while freed < i and need[freed] < s[i]:
            freed += 1
        B = max(B, i - freed + 1)
    return max(0, -s[0]), B


def occupancy(need, issue):
    """{cycle: buffers held}. Tile i holds its buffer from issue[i] to need[i], both included."""
    occ = {}
    for a, z in zip(issue, need):
        for t in range(a, z + 1):
            occ[t] = occ.get(t, 0) + 1
    return occ


def burst_stream(g, tiles, max_burst, mean_gap):
    t, need = g(4 * mean_gap), []
    while len(need) < tiles:
        need += [t] * (1 + g(max_burst))
        t += 1 + g(2 * mean_gap)
    return need[:tiles]


def pool_gain(streams, L, P):
    """(slots with one worst-case size for all, slots with exact private sizes, slots with one shared pool)."""
    B = [lead_and_buffers(s, L, P)[1] for s in streams]
    tot = {}
    for s in streams:
        for t, c in occupancy(s, latest_plan(s, L, P)).items():
            tot[t] = tot.get(t, 0) + c
    return max(B) * len(B), sum(B), max(tot.values())


def selftest():
    ck = Checks("compute_multipliers: exact model results, no hardware timed")

    cap = [(I, d, P) for P in (1, 2, 3) for I in range(1, 8) for d in range(1, 10)]
    ck("X1.1 capacity law g*floor(P*(II/g)/2), g = gcd(II, dist), equals brute force", all(capacity_brute(*c) == turnaround_capacity(*c) for c in cap), f"{len(cap)} cases")
    grid = [(a, b, P) for P in (1, 2, 3) for a in range(1, (9, 6, 4)[P - 1]) for b in range(1, (7, 4, 4)[P - 1])]
    B = {c: saturating_buffers_shared(*c) for c in grid}
    ck("X1.2 HALF-DUPLEX THEOREM: ceil(P(a+b)/2) + [P odd, a+b even, v2(a) != v2(b)] buffers allow full rate; one fewer never does (whole state graph)",
       all(full_rate_possible(B[c], *c) and not (B[c] > 1 and full_rate_possible(B[c] - 1, *c)) for c in grid),
       f"{len(grid)} machines, exception active on {sum(B[c] > cdiv(c[2] * (c[0] + c[1]), 2) for c in grid)}")
    lat = [(4, 1), (8, 1), (16, 1), (8, 4), (8, 8), (5, 2)]
    rows = {ab: half_duplex_gain(*ab) for ab in lat}
    print("     one shared port, N=512:   a   b   B   best old plan   turnaround   speedup   buffers old plans need")
    for (a, b), (k, old, new, more) in rows.items():
        print(f"     {'':>23}{a:>4}{b:>4}{k:>4}{old:>16}{new:>13}{old / new:>9.2f}x{more:>25}")
    gains = [(half_duplex_gain(a, b)[1:3], a, b) for a in range(2, 15, 3) for b in (1, 2, 4)]
    ck("X1.3 speedup never exceeds the ceiling 1/2 + a/(a+b) < 3/2 (batching at the same buffer count is one of the old plans)",
       all(Fr(o, n) <= Fr(1, 2) + Fr(max(a, b), a + b) for (o, n), a, b in gains) and rows[16, 1][1] / rows[16, 1][2] > 1.3 and rows[8, 8][1] <= 1.02 * rows[8, 8][2],
       f"a=16 b=1: {rows[16, 1][1] / rows[16, 1][2]:.2f}x of at most {float(Fr(1, 2) + Fr(16, 17)):.2f}x; a=b gives nothing")

    g, same = LCG(9), 0
    for _ in range(400):
        K, n, b_, a, b, P = 1 + g(4), 1 + g(9), 1 + g(4), 1 + g(5), 1 + g(3), 1 + g(3)
        same += run_contexts(K, n, b_, a, b, P, P) == t_retimed(K * n, K * b_, a, b, P)
    ck("X2.1 POOLING THEOREM: K equal contexts with B private buffers run exactly like one context with K*B buffers", same == 400, f"{same}/400 random machines")
    g, ok = LCG(10), True
    for _ in range(300):
        K, b_, a, b, own, total = 1 + g(5), 1 + g(6), 1 + g(5), 1 + g(3), 1 + g(2), 2 + g(6)
        rate = min(Fr(total), K * min(Fr(own), Fr(b_, a + b)))
        T = run_contexts(K, 60, b_, a, b, own, total)
        ok &= Fr(K * 60) <= rate * T + K * b_ and Fr(K * 60, T) <= min(Fr(total), Fr(K * b_, a + b))
    ck("X2.2 CEILING: no simulated run beats min(ports, slots/(a+b)) tiles per cycle", ok, "300 random multi-context machines")
    print("     40 slots, a=4 b=1, 8 port pairs, 1 per context.   tiles/cycle for F fixed slots per context")
    print("       F   simple B=8   simple B=2   1-buffer   retimed B=5   gain over each")
    tab = {}
    for F in (0, 3, 8, 15):
        X = [residency_rate(40, F, 8, Fr(1, 4), 8), residency_rate(40, F, 2, Fr(1, 4), 8), residency_rate(40, F, 1, Fr(1, 5), 8), residency_rate(40, F, saturating_buffers(4, 1, 1), Fr(1), 8)]
        tab[F] = X
        print(f"     {F:>3}{float(X[0]):>13.2f}{float(X[1]):>13.2f}{float(X[2]):>11.2f}{float(X[3]):>14.2f}   " + " ".join(f"{float(X[3] / x):.2f}x" for x in X[:3]))
    ck("X2.3 the 6.4x headline is against oversized buffers. Against one-buffer contexts it is 1.0x at F=0 and grows only with F",
       tab[0][3] / tab[0][0] == Fr(32, 5) and tab[0][3] / tab[0][2] == 1 and tab[3][3] / tab[3][2] > 2 and t_simple(10**6, 2, 4, 1) == 4 * 10**6 + 1)

    g, st = LCG(3), []
    for _ in range(5000):
        n, t, need = 2 + g(12), g(8), []
        for _ in range(n):
            t += g(5)
            need.append(t)
        k, L, P = 1 + g(5), 1 + g(6), (1, 2, 1 << 30)[g(3)]
        margin = all(need[i + k] - need[i] >= L + 1 for i in range(n - k))
        lead, B_ = lead_and_buffers(need, L, P)
        if margin and (lead or B_ > k):
            st.append((lead, B_ > k))
    ck("X3.1 all 542 margin-only stalls: a one-time lead-in fixes 537, more buffers fix 5", (len(st), sum(not b for _, b in st)) == (542, 537),
       f"largest lead-in {max(l for l, _ in st)} cycles, once per stream")
    g, ok = LCG(12), True
    for _ in range(150):
        L, P, need = 1 + g(3), 1 + g(2), sorted(8 + g(5) for _ in range(4))
        late = occupancy(need, latest_plan(need, L, P))
        for s in itertools.combinations_with_replacement(range(2, 12), 4):
            if all(x + L <= d for x, d in zip(s, need)) and all(s[i + P] > s[i] for i in range(4 - P)):
                o = occupancy(need, s)
                ok &= all(late[t] <= o.get(t, 0) for t in late)
    ck("X3.2 LATEST-PLAN THEOREM: the latest plan holds the fewest buffers in every single cycle, against every zero-stall plan", ok, "150 streams, exhaustive")
    g = LCG(13)
    print("     bursty synthetic streams, L=8, one port each, 64 tiles.   slots: one worst-case size / exact private / one shared pool")
    got = {}
    for K in (4, 16, 64):
        s = [burst_stream(g, 64, 6, 12) for _ in range(K)]
        got[K] = z = pool_gain(s, 8, 1)
        print(f"     K={K:<3} {z[0]:>5} /{z[1]:>5} /{z[2]:>5}   sizing {z[0] / z[1]:.2f}x, pooling {z[1] / z[2]:.2f}x, together {z[0] / z[2]:.2f}x")
    twin = pool_gain([burst_stream(LCG(14), 64, 6, 12)] * 8, 8, 1)
    ck("X3.3 pooling gains grow with independent streams and vanish when bursts line up", got[64][1] / got[64][2] > got[4][1] / got[4][2] > 1 and twin[1] == twin[2], f"8 copies in phase: {twin}")

    big = [loop_plan(Machine(1 << k, 8, 4, 1, 1, 1)).descriptors for k in range(6, 21)]
    ck("X5.1 descriptor count does not grow with N (separate ports)", max(big) <= 32 and big[-1] == 22, f"N=2^6..2^20 -> {min(big)}..{max(big)} descriptors, against 2N")
    worst = max((loop_plan(Machine(1000, saturating_buffers(a, b, P), a, b, P, P)).descriptors, P * (a + b)) for a in range(1, 9) for b in range(1, 5) for P in (1, 2, 4))
    ck("X5.2 ... and is at most 6 P(a+b)", all(loop_plan(Machine(n, B_, a, b, P, P)).descriptors <= 6 * P * (a + b) for n in (999, 1000) for a in range(1, 9) for b in range(1, 5) for P in (1, 2, 4) for B_ in (1, 3, P * (a + b))), f"largest seen {worst[0]} at P(a+b)={worst[1]}")
    return ck.done()


if __name__ == "__main__":
    sys.exit(selftest())
