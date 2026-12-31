"""Exhaustive exact test suite. No assert statements: every check is `if not ...: raise`.
Deterministic results go to stdout as RESULT lines; wall-clock data as TIMING lines."""
import ast
import os
import random
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
from itertools import product

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import qpbo_knapsack_exact as Q
import diophantine_wave_scheduler as D
import weighted_tree_stopping_exact as W

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise RuntimeError(msg)


def out(*a):
    print("RESULT", *a)


def median(v):
    return sorted(v)[len(v) // 2]


# ================================================================= Problem 1
def lagr(inst, lam):
    """Instance whose unconstrained value is q*(L(x,lam) + lam*B)."""
    lam = F(lam)
    p, q = lam.numerator, lam.denominator
    return Q.Instance([q * c + p * a for c, a in zip(inst.c, inst.a)],
                      {e: q * w for e, w in inst.edges.items()}, inst.a, inst.B), q


def rand_inst(rng, n, cm=6, wm=6, dens=(1, 2), sign=None):
    edges = {}
    for i in range(n):
        for j in range(i + 1, n):
            if rng.randrange(dens[1]) < dens[0]:
                w = rng.randint(1, wm)
                edges[(i, j)] = w if sign == 1 or (sign is None and rng.randrange(2)) else -w
    a = [rng.randint(1, 7) for _ in range(n)]
    return Q.Instance([rng.randint(-cm, cm) for _ in range(n)], edges, a, rng.randint(0, sum(a)))


def p1_roof():
    rng = random.Random(1)
    strong_total = weak_total = nodes = exact = 0
    for t in range(400):
        I = rand_inst(rng, rng.randint(2, 9))
        for lam in (F(0), F(rng.randint(0, 12), rng.randint(1, 5))):
            r = Q.roof_dual(I, lam, want_weak=True)
            J, q = lagr(I, lam)
            best, land, lor = Q.brute_force(J, constrained=False)
            true = F(best, q) - lam * I.B
            check(r.value <= true, "roof dual exceeds min L")
            exact += r.value == true
            check((r.value == true) == (len(r.weak) == I.n), "exact iff weak labels cover all nodes")
            gap_cap = F(Q.frustration(I), 2)
            check(true - r.value <= gap_cap, "gap exceeds half the frustration index")
            for i, v in r.strong.items():
                check((land >> i & 1) if v else not (lor >> i & 1), "strong persistency")
            # weak labels: overlay never increases L, for every x
            check(set(r.strong.items()) <= set(r.weak.items()), "weak extends strong")
            if t < 60:
                for bits in product((0, 1), repeat=I.n):
                    y = [r.weak.get(i, b) for i, b in enumerate(bits)]
                    check(J.f(y) <= J.f(bits), "weak autarky")
            strong_total += len(r.strong)
            weak_total += len(r.weak)
            nodes += I.n
            # LP value of the half-integral point equals the cut value
            lp = sum((I.c[i] + lam * I.a[i]) * F(h, 2) for i, h in r.half.items())
            for (i, j), w in I.edges.items():
                xi, xj = F(r.half[i], 2), F(r.half[j], 2)
                lp += w * (min(xi, xj) if w < 0 else max(F(0), xi + xj - 1))
            check(lp - lam * I.B == r.value, "half-integral LP point")
    out("P1 roof dual: 800 cuts; exact", exact, "strong labels", strong_total, "weak labels",
        weak_total, "of", nodes)


def p1_balanced_and_tight():
    rng = random.Random(2)
    for _ in range(150):                      # balanced graphs: switch a submodular one
        n = rng.randint(2, 9)
        side = [rng.randrange(2) for _ in range(n)]
        e = {(i, j): (-1 if side[i] == side[j] else 1) * rng.randint(1, 6)
             for i in range(n) for j in range(i + 1, n) if rng.randrange(2)}
        I = Q.Instance([rng.randint(-8, 8) for _ in range(n)], e, [1] * n, n)
        check(Q.frustration(I) == 0, "balanced has zero frustration")
        check(Q.roof_dual(I, 0).value == Q.brute_force(I, False)[0], "balanced => exact roof dual")
    for k in range(1, 9):
        for w in (1, 2, 5):
            I = Q.odd_cycle_trap(k, w)
            r = Q.roof_dual(I, 0, want_weak=True)
            check(not r.strong and not r.weak, "odd cycle must be unlabelled")
            check(Q.brute_force(I, False)[0] - r.value == F(w, 2), "odd cycle gap w/2")
            if I.n <= 12:
                check(Q.frustration(I) == w, "odd cycle frustration w")
    for m in range(1, 6):                      # disjoint triangles: gap m/2, bound attained
        e = {}
        for t in range(m):
            e.update({(3 * t, 3 * t + 1): 1, (3 * t + 1, 3 * t + 2): 1, (3 * t, 3 * t + 2): 1})
        I = Q.Instance([-1] * (3 * m), e, [1] * (3 * m), 3 * m)
        check(Q.brute_force(I, False)[0] - Q.roof_dual(I, 0).value == F(m, 2), "additive gap")
    # hub conditioning: path band + h hubs => exact after 2^h cuts
    lifted = 0
    for t in range(60):
        I, hubs, b = Q.band_hub_instance(rng.randint(6, 11), 1, 2, 6, 6, 1000 + t, hub_every=1)
        cond = min(Q.roof_dual(I, 0, dict(zip(hubs, bits))).value for bits in product((0, 1), repeat=2))
        true = Q.brute_force(I, False)[0]
        check(cond == true, "hub conditioning exact on a forest band")
        lifted += Q.roof_dual(I, 0).value < true
    out("P1 balanced exactness 150/150; odd-cycle gap w/2 for C_3..C_17; hub conditioning 60/60 exact,",
        lifted, "of them had a positive unconditioned roof gap")


def p1_sweep():
    rng = random.Random(3)
    total = 0
    for _ in range(80):
        I = rand_inst(rng, rng.randint(2, 10))
        pts, lines, flows = Q.sweep(I)
        K = len(lines)
        check(all(u[1] > v[1] for u, v in zip(lines, lines[1:])), "slopes strictly decrease")
        check(all((2 * s).denominator == 1 for _, s in lines), "slopes half-integral")
        check(K <= 2 * sum(I.a) + 1, "breakpoint bound")
        check(flows <= 2 * K + 1, "flow count bound")
        for _ in range(6):
            lam = F(rng.randint(0, 40), rng.randint(1, 7))
            if lam <= pts[-1]:
                check(Q.roof_dual(I, lam).value == min(a + lam * s for a, s in lines), "envelope")
        lam, val = Q.dual_max(pts, lines)
        check(val <= Q.brute_force(I)[0], "weak duality")
        total += K - 1
    I = Q.nonmonotone_label()
    seq = [Q.roof_dual(I, l).strong.get(1) for l in (0, 1, 4)]
    check(seq == [0, 1, 0], "non-monotone label")
    out("P1 sweep: 80 instances,", total, "breakpoints; signed label of x_2 at lambda=0,1,4:", seq)


def p1_transfer():
    I = Q.label_transfer_trap()
    lam, dual = Q.dual_max(*Q.sweep(I)[:2])
    r = Q.roof_dual(I, lam)
    best, land, lor = Q.brute_force(I)
    check(lam == 1 and dual == -2 and best == -1, "trap numbers")
    check(r.strong == {0: 0, 1: 0} and lor == 3 and land == 0, "trap labels")
    # tightness: |c_i(lambda)| = Gamma = 1 and x_1 is genuinely not fixable
    check(I.c[0] + lam * I.a[0] == best - dual == 1, "margin equals gap")
    rng = random.Random(4)
    bad = tested = zero_gap = 0
    for _ in range(500):
        I = rand_inst(rng, rng.randint(4, 10), 8, 4, (1, 3))
        lam, dual = Q.dual_max(*Q.sweep(I)[:2])
        r = Q.roof_dual(I, lam)
        best, land, lor = Q.brute_force(I)
        ok = all((land >> i & 1) if v else not (lor >> i & 1) for i, v in r.strong.items())
        if best == dual:
            zero_gap += 1
            check(ok, "zero gap => labels transfer")
        tested += 1
        # restrict to raw labels and re-solve exactly
        fixed = r.strong
        resid = I.B - sum(I.a[i] for i, v in fixed.items() if v)
        val = None
        if resid >= 0:
            val = Q.Residual(I, fixed, lam).solve(10 ** 9)[0]
        bad += val != best
    out("P1 naive transfer of raw labels at lambda*: wrong optimum/infeasible on", bad, "of", tested,
        "random knapsack instances; zero-gap cases", zero_gap, "all transfer")
    check(bad > 0, "naive transfer should fail somewhere")


def p1_margin():
    rng = random.Random(5)
    fired = 0
    for _ in range(150):
        I = rand_inst(rng, rng.randint(3, 9), 12, 4, (1, 3))
        lam = F(rng.randint(0, 8), rng.randint(1, 4))
        UB, land, lor = Q.brute_force(I)
        rho = Q.roof_dual(I, lam).value
        gam = UB - rho
        for i in range(I.n):
            wsum = sum(w for _, w in I.adj[i])
            dsum = sum(abs(w) for _, w in I.adj[i])
            m = I.c[i] + lam * I.a[i] + F(wsum, 2)
            if abs(m) > F(dsum, 2) + gam:
                fired += 1
                v = 0 if m > 0 else 1
                check(Q.roof_dual(I, lam, {i: 1 - v}).value > UB, "margin => probe")
                check((land >> i & 1) if v else not (lor >> i & 1), "margin => all optima")
    out("P1 local margin test fired", fired, "times, every one confirmed by probe and oracle")


def p1_solver_small():
    rng = random.Random(6)
    fam = {"random": [], "all-positive": [], "all-negative": [], "odd-cycle": [], "deceptive-hub": [],
           "transfer-trap": [Q.label_transfer_trap()], "band-hub-n18": [], "dense-frustrated-n18": []}
    for _ in range(250):
        fam["random"].append(rand_inst(rng, rng.randint(2, 12)))
    for _ in range(50):
        fam["all-positive"].append(rand_inst(rng, rng.randint(3, 11), 9, 5, sign=1))
        fam["all-negative"].append(rand_inst(rng, rng.randint(3, 11), 9, 5, sign=-1))
    for k in range(1, 9):
        for B in (k // 2 + 1, k, 2 * k + 1):
            fam["odd-cycle"].append(Q.odd_cycle_trap(k, 2, B))
    fam["deceptive-hub"] = [Q.deceptive_hub(m) for m in range(5, 14)]
    for s in range(6):
        fam["band-hub-n18"].append(Q.band_hub_instance(18, 2, 2, 8, 6, 50 + s)[0])
    for s in range(4):
        fam["dense-frustrated-n18"].append(rand_inst(rng, 18, 5, 7))
    for name, insts in fam.items():
        umax = nmax = inc = 0
        for I in insts:
            r = Q.solve(I)
            best, land, lor = Q.brute_force(I)
            check(r["value"] == best, name + ": solver != brute force")
            check(I.f(r["x"]) == best and I.weight(r["x"]) <= I.B, "solution certificate")
            check(r["dual"] <= best, "dual bound")
            for i, v in r["strict"].items():
                check((land >> i & 1) if v else not (lor >> i & 1), "strict fixing holds in all optima")
            check(r["nodes"] <= 2 ** (r["U"] + 1) - 1, "node bound")
            umax, nmax, inc = max(umax, r["U"]), max(nmax, r["nodes"]), inc + (r["incumbent"] != best)
        out("P1 oracle", name, "instances", len(insts), "all exact; max |U|", umax, "max nodes", nmax,
            "incumbent suboptimal", inc)


REGIMES = {"weak": (20, 3), "medium": (10, 5), "frustrated": (4, 9)}


def p1_large(*names):
    for name in names:
        cm, wm = REGIMES[name]
        raw, strict, final, U, nodes, gaps, times, full = [], [], [], [], [], [], [], []
        for n in (28, 40, 52, 64):
            for seed in range(8):
                I, hubs, b = Q.band_hub_instance(n, 2, 2, cm, wm, 100 * n + seed)
                t0 = time.perf_counter_ns()
                r = Q.solve(I)
                full.append(time.perf_counter_ns() - t0)
                check(r["value"] == Q.band_hub_dp(I, hubs, b), "solver != band-hub DP")
                raw.append(F(len(r["raw_strong"]), n))
                strict.append(F(len(r["strict"]), n))
                final.append(F(len(r["fixed"]), n))
                U.append(r["U"])
                nodes.append(r["nodes"])
                gaps.append(r["gap"])
                best = r["bb_ns"]
                v = (r["value"],)
                for _ in range(5 if r["nodes"] < 20000 else 0):   # long searches: one timing is enough
                    t0 = time.perf_counter_ns()
                    v = r["residual"].solve(r["incumbent"])
                    t1 = time.perf_counter_ns()
                    best = min(best, t1 - t0)
                check(v[0] == r["value"], "B&B replay")
                times.append(best)
        N = len(U)
        th = F(85, 100)
        out("P1 large", name, "instances", N, "all = DP;", "fraction >= 85%: raw labels",
            sum(x >= th for x in raw), "strict", sum(x >= th for x in strict), "exact-search",
            sum(x >= th for x in final), "| min/median exact-search fixed", min(final), median(final),
            "| |U| median/max", median(U), max(U), "| nodes median/max", median(nodes), max(nodes),
            "| gap median/max", median(gaps), max(gaps), "zero-gap", sum(g == 0 for g in gaps))
        print("TIMING P1", name, "B&B-only microseconds median/max",
              median(times) // 1000, max(times) // 1000, "sub-ms", sum(t < 10 ** 6 for t in times), "of", N,
              "| whole pipeline ms median/max", median(full) // 10 ** 6, max(full) // 10 ** 6)


# ================================================================= Problem 2
def p2_split():
    cases = 0
    alphas = [F(0), F(1, 1000), F(1, 100), F(1, 50), F(1, 10), F(1, 3), F(1), F(7, 2)]
    for P in D.PS:
        for w in D.WIDTHS:
            for S in (1, 2, 5, 8, 16, 32, 64, P, 2 * P):
                rec = D.slack_records(w, P, S)
                scan, low = [], None
                for s in range(1, S + 1):
                    if low is None or D.slack(w, s, P) < low:
                        low = D.slack(w, s, P)
                        scan.append((s, low))
                check(rec == scan, "Stern-Brocot records = running minima")
                pd = D.phase_diagram(w, P, S)
                grid = set(alphas)
                for _, lo, hi in pd:
                    grid |= {lo, lo + F(1, 10 ** 6), max(F(0), lo - F(1, 10 ** 6))}
                for al in grid:
                    s = D.optimal_split(w, P, S, al)
                    check(s == D.optimal_split_exhaustive(w, P, S, al), "closed form s*")
                    cases += 1
                check(D.cost(w, D.optimal_split(w, P, S, 0), P, 0) == D.upper_farey_neighbour(w, P, S),
                      "alpha=0 optimum = upper Farey neighbour")
                g = D.gcd(P, w)
                s0 = D.optimal_split(w, P, S, 0)
                check((D.efficiency(w, s0, P) == 1) == (S >= P // g), "rho=1 iff P/g reachable")
                if S >= P // g:
                    check(s0 == P // g, "s* = P/g")
    small = 0
    for P in range(2, 31):
        for w in range(1, 2 * P + 1):
            for al in (F(0), F(1, 37), F(1, 5), F(4, 3)):
                for S in (3, 7, P + 1):
                    check(D.optimal_split(w, P, S, al) == D.optimal_split_exhaustive(w, P, S, al), "small P")
                    small += 1
    out("P2 closed-form s* = exhaustive:", cases, "canonical cases (incl. exact alpha breakpoints),",
        small, "cases over all P<=30")
    for S, al in ((32, F(0)), (32, F(1, 50))):
        rows = D.table(S, al)
        non2 = [r for r in rows if r[3] & (r[3] - 1)]
        strictly = [r for r in rows if r[9] > 1]
        top = max(rows, key=lambda r: r[9])
        out("P2 table S_max", S, "alpha", al, ": non-power-of-2 s* in", len(non2), "of 30; strictly beats best power of 2 in",
            len(strictly), "; largest ratio", top[9], "at P,w,s*,pow2 =", top[0], top[1], top[3], top[7])
    out("P2 phase diagram P=142 w=64 S=32:", [(s, str(lo), str(hi)) for s, lo, hi in D.phase_diagram(64, 142, 32)])


def p2_upgrade():
    total = 0
    for P in D.PS:
        cnt = free = sub = 0
        for w in D.WIDTHS:
            for s in range(1, 33):
                W0 = D.waves(w, s, P)
                for r in range(2, 7):
                    d = D.waves(r * w, s, P) - W0
                    check(d == D.delta_waves(w, s, P, r) == D.delta_waves_general(w, r * w, s, P), "delta waves")
                    check((d == 0) == D.is_free(w, s, P, r), "free iff r w s <= P")
                    check((d < (r - 1) * W0) == D.is_subproportional(w, s, P, r), "sub-proportional iff")
                    total += 1
                for w2 in range(w, 2 * w + 1, 3):
                    d = D.waves(w2, s, P) - W0
                    check(d == D.delta_waves_general(w, w2, s, P), "general width")
                    check((d == 0) == ((w2 - w) * s <= D.slack(w, s, P)), "free iff slack covers")
                cnt += 1
                free += D.is_free(w, s, P)
                sub += D.is_subproportional(w, s, P)
        lst = [(w, P // (2 * w)) for w in D.WIDTHS if 2 * w <= P]
        out("P2 doubling P", P, ": free", free, "sub-proportional", sub, "of", cnt,
            "(w,s) with s<=32; free iff s <= floor(P/2w):", lst)
    for P in range(2, 41):
        for w in range(1, 3 * P):
            for r in (2, 3, 5):
                check((D.waves(r * w, 1, P) == D.waves(w, 1, P)) == (r * w <= P), "free iff, all x")
    out("P2 upgrade identities checked on", total, "canonical (P,w,s,r)")


def p2_dp():
    rng = random.Random(8)
    greedy_bad = 0
    for _ in range(300):
        m = rng.randint(1, 10)
        P = rng.choice(D.PS)
        jobs, two = [], []
        for _ in range(m):
            w, s, v = rng.choice(D.WIDTHS), rng.randint(1, 8), rng.randint(1, 20)
            jobs.append((D.delta_waves(w, s, P), v))
            two.append((D.delta_waves(w, s, P), w // 4, v))
        B = rng.randint(0, 20)
        val, ch = D.allocate(jobs, B)
        check(val == D.allocate_exhaustive(jobs, B), "wave DP")
        check(sum(jobs[j][0] for j in ch) <= B and sum(jobs[j][1] for j in ch) == val, "DP certificate")
        check({j for j, t in enumerate(jobs) if t[0] == 0} <= set(ch), "free jobs all taken")
        M = rng.randint(0, 80)
        check(D.allocate_two_budgets(two, B, M) == D.allocate_two_exhaustive(two, B, M), "two-budget DP")
        left, g = B, 0
        for d, v in sorted(jobs, key=lambda t: (t[0] > 0, -F(t[1], max(1, t[0])))):
            if d <= left:
                left -= d
                g += v
        greedy_bad += g < val
        if m <= 7:
            al = F(rng.randint(0, 3), 40)
            opts = [D.job_options(rng.choice(D.WIDTHS), rng.randint(1, 20), P, 16, al) for _ in range(m)]
            bud = sum(o[0][0] for o in opts) + F(rng.randint(0, 60), 7)
            ex = max(sum(o[1] for o in c) for c in product(*opts) if sum(o[0] for o in c) <= bud)
            check(D.allocate_multichoice(opts, bud) == ex, "multichoice DP")
    # hardness embedding: w s = k P  =>  delta = k exactly
    for P in D.PS:
        for k in range(1, 30):
            check(D.delta_waves(k * P, 1, P) == k, "every knapsack weight is realised")
    # two budgets: a free-in-waves job may be rejected in every optimum
    j2 = [(0, 5, 1), (1, 5, 9)]
    check(D.allocate_two_budgets(j2, 1, 5) == 9, "free job not dominant with a block budget")
    out("P2 allocation: 300 instances DP = exhaustive (1 budget, 2 budgets, multichoice); density greedy suboptimal on",
        greedy_bad)


# ================================================================= Problem 3
def rand_tree(rng, n, path_model=False):
    parent, room, p = [None], [F(1)], [F(1)]
    for v in range(1, n):
        u = rng.randrange(max(0, v - 5), v)
        q = F(rng.randint(1, 10), 10)
        if path_model:
            q = room[u] * F(rng.randint(1, 10), 11)
            room[u] -= q
        parent.append(u)
        p.append(q)
        room.append(F(1))
    return W.Tree(parent, p)


def p3_greedy():
    rng = random.Random(9)
    subs = 0
    for _ in range(150):
        T = rand_tree(rng, rng.randint(2, 11))
        S = W.rooted_subtrees(T)
        subs += len(S)
        check(W.greedy_is_exact(T, T.R, S), "greedy optimal for every M")
        order = sorted(T.R, reverse=True)
        for A in S:                       # exact description of all optima
            M = len(A)
            th = order[M - 1]
            opt = sum(T.R[v] for v in A) == sum(order[:M])
            desc = all(T.R[v] >= th for v in A) and all(v in A for v in range(T.n) if T.R[v] > th)
            check(opt == desc, "optimal set characterisation")
    # converse: a child heavier than its non-root parent breaks greedy after adding one leaf
    viol = 0
    for a in range(1, 6):
        for b in range(a + 2, 9):
            T = W.Tree([None, 0, 1, 0], [1, 1, 1, 1])       # 0->1->2 and leaf 3
            g = [F(10), F(a), F(b), F(2 * a + 1, 2)]
            check(not W.greedy_is_exact(T, g), "non-monotone weight must break greedy")
            viol += 1
    out("P3 greedy: 150 trees,", subs, "rooted subtrees, optimal for every M;", viol, "converse gadgets all break greedy")


def p3_joint():
    rng = random.Random(10)
    beat = 0
    for _ in range(150):
        T = rand_tree(rng, rng.randint(2, 11), True)
        nu = F(rng.randint(1, 6), 10)
        c = [F(rng.randint(1, 9), 10) for _ in range(T.height)]
        linear = rng.randrange(2)
        knots = [(1, 3), (2, 3 + nu)] if linear else [(1, 3), (4, 3 + 3 * nu), (6, 5 + 3 * nu), (9, 6 + 3 * nu)]
        C = W.Cost(knots, c)
        val, M, dep = W.best_subtree(T, C)
        S = W.rooted_subtrees(T)

        def ratio(A):
            return sum(T.R[v] for v in A) / C.T(len(A), max(T.depth[v] for v in A))
        rs = [ratio(A) for A in S]
        check(val == max(rs), "joint optimum over all rooted subtrees")
        if linear:                        # shape theorem: S* = {depth <= K, R > lambda* nu} up to ties
            for A, r in zip(S, rs):
                if r == val:
                    K = max(T.depth[v] for v in A)
                    check(all(T.R[v] >= val * nu for v in A if v != 0), "shape: nothing below threshold")
                    check(all(v in A for v in range(T.n) if T.depth[v] <= K and T.R[v] > val * nu),
                          "shape: everything above threshold included")
        E, Ms = T.levels()
        full = max(e / C.T(m, k) for k, (e, m) in enumerate(zip(E, Ms)))
        beat += full < val
    out("P3 joint size/depth optimum = exhaustive on 150 path-model trees; strictly beats best full-level depth on", beat)


def p3_stop():
    n = 0
    grid = (F(1, 10), F(1, 2), F(9, 10), F(1))
    for p in product(grid, repeat=5):     # every non-monotone profile on the grid
        E = W.chain(p)
        for V0, c in ((F(1), F(1, 2)), (F(5), F(1)), (F(2), F(3))):
            for dv in ((0, 0, 0, 0, 0), (0, 0, 1, 1, 3)):   # convex T
                T = [V0]
                for d in dv:
                    T.append(T[-1] + c + d)
                k = W.myopic_stop(E, T)
                check(E[k] / T[k] == max(W.ratios(E, T)), "myopic optimal on every chain with convex T")
                check(k == W.global_stop(E, T), "first maximiser")
                if not any(dv):
                    check(W.literal_rule_stop(E, [V0] * 6, c) == k, "literal rule = myopic for constant V")
                n += 1
    rng = random.Random(11)
    miss, worst = 0, F(1)
    for _ in range(3000):                 # arbitrary positive cost increments
        E = W.chain([F(rng.randint(1, 10), 10) for _ in range(8)])
        T = [F(rng.randint(1, 8))]
        for _ in range(8):
            T.append(T[-1] + F(rng.randint(1, 20), 10))
        k = W.myopic_stop(E, T)
        best, got = max(W.ratios(E, T)), E[k] / T[k]
        kap = W.loss_factor(E, T)
        d = [b - a for a, b in zip(T, T[1:])]
        cost_only = max([F(1)] + [d[k] / x for x in d[k + 1:]]) if k < len(d) else F(1)
        check(best <= kap * got, "loss bound")
        check(kap <= cost_only, "a-priori cost-ratio bound")
        miss += best > got
        worst = max(worst, best / got)
    out("P3 stopping:", n, "exhaustive chain/cost cases exact; nonconvex cost: myopic suboptimal on", miss,
        "of 3000, worst ratio", worst, "all within bound")
    N, K = 1000, 4                        # tightness family
    E = [F(1 + j) for j in range(N + 1)]
    T = [F(1), F(2)] + [2 + F(j, K) for j in range(1, N)]
    check(W.myopic_stop(E, T) == 0 and W.loss_factor(E, T) == K, "tightness family")
    r = max(W.ratios(E, T))
    check(r < K, "supremum not attained")
    out("P3 tightness: kappa=4 family N=1000 attains", r, "of 4")
    # literal denominator V_0 + k c is wrong once V has grown
    bad = None
    for p in product(grid, repeat=4):
        for v in product((F(0), F(1, 2), F(2)), repeat=4):
            E = W.chain(p)
            V = [F(2)]
            for x in sorted(v):
                V.append(V[-1] + x)
            T = [V[k] + k * F(1, 10) for k in range(5)]
            i, j = W.literal_rule_stop(E, V, F(1, 10)), W.myopic_stop(E, T)
            check(i <= j, "literal rule never stops later")
            check(E[j] / T[j] == max(W.ratios(E, T)), "corrected rule optimal, convex V")
            q = (E[j] / T[j]) / (E[i] / T[i])
            if bad is None or q > bad[0]:
                bad = (q, i, j, [str(t) for t in p], [str(t) for t in V])
    check(bad[0] > 1, "literal rule should fail")
    out("P3 literal denominator V_0+k*c: worst loss on grid", bad[0], "stops", bad[1], "instead of", bad[2],
        "p =", bad[3], "V =", bad[4])
    # growing level mass (needs child probabilities summing above 1)
    T = W.Tree([None, 0] + [1] * 10, [1, F(1, 10)] + [1] * 10)
    E, M = T.levels()
    tt = [F(4 + k) for k in range(3)]
    check(not T.is_path_model() and W.myopic_stop(E, tt) == 0 and W.global_stop(E, tt) == 2, "mass growth trap")
    out("P3 level-mass growth trap: myopic 1/4, optimum", max(W.ratios(E, tt)))
    for _ in range(200):
        T = rand_tree(rng, 14, True)
        E, _ = T.levels()
        e = [b - a for a, b in zip(E, E[1:])]
        check(all(x >= y for x, y in zip(e, e[1:])) and e[0] <= 1, "path model => level mass nonincreasing")


def p3_random():
    rng = random.Random(12)
    strict = 0
    for _ in range(150):
        types, q = [], [rng.randint(1, 5) for _ in range(3)]
        for x in q:
            E = W.chain([F(rng.randint(1, 10), 10) for _ in range(5)])
            types.append((F(x, sum(q)), E, [F(3) + k * F(1, 2) for k in range(6)]))
        lam, ks = W.adaptive_optimum(types)
        check(lam == max(W.throughput(types, k) for k in product(range(6), repeat=3)), "Dinkelbach = exhaustive")
        thr = [sum(1 for a, b in zip(E, E[1:]) if b - a > lam * F(1, 2)) for _, E, _ in types]
        check(W.throughput(types, thr) == lam, "non-anticipating threshold policy optimal")
        st, _ = W.static_optimum(types)
        check((st == lam) == W.static_matches_adaptive(types), "static = adaptive criterion")
        strict += st < lam
    out("P3 observed random profiles: 150 mixtures, static strictly worse on", strict)
    ty = W.two_type_profile()
    lam, ks = W.adaptive_optimum(ty)
    st, k = W.static_optimum(ty)
    own = [W.myopic_stop(E, T) for _, E, T in ty]
    check(W.throughput(ty, own) < lam, "per-profile ratio rule is not throughput optimal")
    out("P3 two-type: adaptive", lam, "depths", ks, "| best fixed", st, "K", k, "| gain", lam / st,
        "| per-profile ratio rule depths", own, "value", W.throughput(ty, own))
    prev = F(0)
    for v, N in ((5, 40), (10, 80), (20, 160)):
        ht = W.heavy_tail_types(N, v)
        lam, _ = W.adaptive_optimum(ht)
        st, k = W.static_optimum(ht)
        check(lam / st > prev, "advantage grows")
        prev = lam / st
        out("P3 heavy tail V_0", v, "N", N, "best fixed K", k, "adaptive/static in thousandths (floor)", int(1000 * prev))
    # one known heterogeneous tree: strong spine + weak siblings
    parent, p, spine = [None], [F(1)], 0
    for _ in range(8):
        parent += [spine, spine, spine]
        p += [F(9, 10), F(1, 25), F(1, 25)]
        spine = len(parent) - 3
    T = W.Tree(parent, p)
    C = W.Cost([(1, 4), (2, F(17, 4))], [F(1, 4)] * 8)
    val, M, dep = W.best_subtree(T, C)
    E, Ms = T.levels()
    lv = [e / C.T(m, k) for k, (e, m) in enumerate(zip(E, Ms))]
    out("P3 spine tree: best subtree", val, "size", M, "depth", dep, "| best full-level", max(lv), "K",
        lv.index(max(lv)), "| gain", val / max(lv))


def hygiene():
    for name in ("qpbo_knapsack_exact.py", "diophantine_wave_scheduler.py",
                 "weighted_tree_stopping_exact.py", "test_all_exact.py"):
        with open(os.path.join(HERE, name), encoding="utf-8") as fh:
            tree = ast.parse(fh.read())
        for node in ast.walk(tree):
            check(not isinstance(node, ast.Assert), name + ": bare assert")
            check(not (isinstance(node, ast.Constant) and isinstance(node.value, float)), name + ": float literal")
    out("hygiene: no assert statements, no float literals in 4 files")


PARTS = {
    "p1a": (hygiene, p1_roof, p1_balanced_and_tight, p1_sweep, p1_transfer, p1_margin),
    "p1b": (p1_solver_small,),
    "p1c-weak": (lambda: p1_large("weak"),),
    "p1c-medium": (lambda: p1_large("medium"),),
    "p1c-frustrated": (lambda: p1_large("frustrated"),),
    "p2": (p2_split, p2_upgrade, p2_dp),
    "p3": (p3_greedy, p3_joint, p3_stop, p3_random),
}


def run_part(name):
    t0 = time.perf_counter()
    for fn in PARTS[name]:
        fn()
    print("TIMING part", name, "ms", int(1000 * (time.perf_counter() - t0)))
    print("CHECKS", CHECKS)


def run_all(jobs):
    """Run every part in its own interpreter with the parent's flags; fail if any part fails."""
    flags = ["-I"] * bool(sys.flags.isolated) + ["-B"] * bool(sys.flags.dont_write_bytecode)
    flags += ["-O"] * sys.flags.optimize
    for w in sys.warnoptions:
        flags += ["-W", w]

    def one(name):
        return subprocess.run([sys.executable, *flags, os.path.abspath(__file__), name],
                              capture_output=True, text=True)
    with ThreadPoolExecutor(jobs) as pool:
        results = list(zip(PARTS, pool.map(one, PARTS)))
    total, failed = 0, []
    for name, r in results:
        for line in r.stdout.splitlines():
            if line.startswith("CHECKS "):
                total += int(line.split()[1])
            else:
                print(line)
        if r.returncode != 0 or r.stderr or "CHECKS " not in r.stdout:
            failed.append(name)
            print("FAILED", name, r.stderr)
    if failed:
        raise RuntimeError("failed parts: " + ", ".join(failed))
    out("ALL PASSED; parts", len(results), "checks", total)


if __name__ == "__main__":
    if len(sys.argv) > 1:
        for part in sys.argv[1:]:
            run_part(part)
    else:
        run_all(max(1, min(5, (os.cpu_count() or 2) // 3)))
