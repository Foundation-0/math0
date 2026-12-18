#!/usr/bin/env python3
# verify_q3_and_neighbors.py — Consolidated verification for:
#   Goal A: Erdős #361 Q3 — F_{1/2}(n) = ceil(n/6)+1 for even n >= 32
#           via the reflected-model charging lemma (BnB verification)
#   Goal B: neighbor excavation of V_G(nu; d) = (d-1/2) + B_G(nu; 1-d)
#           (i)  non-abelian groups S_3, D_4, Q_8 — does the reflection law survive?
#           (ii) two-target avoidance {(1,nu1),(1,nu2)} on Z/mZ
#           (iii) discrete cylinder defect |G_cyl(nu;m) - L*|G|*V_G(nu;d)|
#
# R4 parity: zero bare asserts, exact int/Fraction, deterministic stdout
# (wall-clock timings go to stderr only; all search caps are node counts).
# Run: python3 -I -B verify_q3_and_neighbors.py
import sys
import time
from math import isqrt
from fractions import Fraction
from itertools import combinations

GATES_PASSED = 0
GATES_FAILED = 0

def _ck(cond, msg):
    """Explicit gate — replaces bare assert (survives -O)."""
    global GATES_PASSED, GATES_FAILED
    if cond:
        GATES_PASSED += 1
    else:
        GATES_FAILED += 1
        sys.stderr.write("GATE FAIL: %s\n" % msg)
        raise SystemExit(1)

# ============================================================
# PART A: Q3 via reflected-model charging lemma (BnB)
# ============================================================

def max_q_bnb(T, U, h, cap_nodes=500000):
    """Exact max |B| subset of [1,h] minus U, no two distinct elements summing to T."""
    forbidden_single = 0
    for u in U:
        if 1 <= u <= h:
            forbidden_single |= 1 << (u - 1)
    partners = [0] * (h + 1)
    for c in range(1, h + 1):
        m = 0
        for v in T:
            p = v - c
            if 1 <= p <= h and p != c:
                m |= 1 << (p - 1)
        partners[c] = m
    best = [0]
    nodes = [0]
    capped = [False]

    def dfs(c, chosen_count, banned_mask):
        nodes[0] += 1
        if nodes[0] > cap_nodes:
            capped[0] = True
            return
        if c < 1:
            if chosen_count > best[0]:
                best[0] = chosen_count
            return
        avail = 0
        for x in range(1, c + 1):
            bit = 1 << (x - 1)
            if not (forbidden_single & bit) and not (banned_mask & bit):
                avail += 1
        if chosen_count + avail <= best[0]:
            return
        bit = 1 << (c - 1)
        if not (forbidden_single & bit) and not (banned_mask & bit):
            dfs(c - 1, chosen_count + 1, banned_mask | partners[c])
        if capped[0]:
            return
        dfs(c - 1, chosen_count, banned_mask)

    dfs(h, 0, 0)
    return best[0], nodes[0], capped[0]


def verify_charging_N(N, node_cap=80_000_000):
    """Verify no A ⊆ [1,N] with |A| >= h+2 avoids 2N (charging lemma at N).
    The only cut-off is the deterministic node cap (no wall-clock cap), so
    whether the lemma is verified does not depend on the machine."""
    t = (2 * N) // 3
    h = N - t
    target = 2 * N
    incumbent = h + 1
    t0 = time.time()
    nodes = [0]
    capped = [False]
    counterexample = [None]
    full_mask = (1 << (target + 1)) - 1

    def dfs(x, sigma, r, T, U):
        nodes[0] += 1
        if nodes[0] > node_cap:
            capped[0] = True
            return
        if counterexample[0] is not None or capped[0]:
            return
        if (sigma >> target) & 1:
            return
        rem = x
        cheap = h - max((len(T) + 1) // 2, len(U))
        if r + rem + cheap <= incumbent:
            return
        mq, _, mqcapped = max_q_bnb(T, U, h, cap_nodes=100000)
        if mqcapped:
            capped[0] = True
            return
        if r + rem + mq <= incumbent:
            return
        if x == 0:
            if r + mq > incumbent:
                counterexample[0] = (r, mq)
            return
        dfs(x - 1, sigma, r, T, U)
        if capped[0] or counterexample[0] is not None:
            return
        new_sigma = (sigma | (sigma << x)) & full_mask
        newT = set(T)
        newU = set(U)
        ss = new_sigma & ~sigma
        m = ss
        while m:
            lsb = m & (-m)
            v = lsb.bit_length() - 1
            if 1 <= v <= 2 * h - 3:
                newT.add(v + 2)
            if N <= v <= N + h - 1:
                newU.add(v - N + 1)
            m ^= lsb
        dfs(x - 1, new_sigma, r + 1, newT, newU)

    dfs(t, 1, 0, set(), set())
    ok = counterexample[0] is None and not capped[0]
    return ok, nodes[0], capped[0], counterexample[0], time.time() - t0


def lower_bound_construction(N):
    """A = [floor(2N/3), N] avoids 2N, size ceil(N/3)+1."""
    t = (2 * N) // 3
    A = list(range(t, N + 1))
    R = 1
    for a in A:
        R |= R << a
    avoids = not ((R >> (2 * N)) & 1)
    return A, len(A), avoids


def part_A():
    print("=== PART A: Q3 charging lemma (reflected-model BnB) ===")
    for N in range(16, 25):
        A, sz, avoids = lower_bound_construction(N)
        expected = -(-N // 3) + 1
        _ck(avoids, "lower bound avoids 2N at N=%d" % N)
        _ck(sz == expected, "lower bound size == ceil(N/3)+1 at N=%d" % N)
    print("  lower bound [floor(2N/3),N] verified N=16..24")

    all_ok = True
    for N in range(24, 31):
        ok, nodes, capped, cx, dt = verify_charging_N(N)
        t = (2 * N) // 3
        h = N - t
        status = "OK" if ok else ("CAPPED" if capped else "COUNTEREXAMPLE")
        print("  N=%3d (n=%3d) h=%2d: %s nodes=%d" % (N, 2*N, h, status, nodes))
        sys.stderr.write("  [timing] N=%d: %.1fs\n" % (N, dt))
        _ck(ok, "charging lemma holds at N=%d" % N)
        if not ok:
            all_ok = False
    _ck(all_ok, "charging lemma verified for all N in [24,30]")
    print("  charging lemma q+r <= h+1 VERIFIED for N=24..30 (n=48..60)")

# ============================================================
# PART B: neighbor excavation
# ============================================================

def make_abelian(modulus):
    elems = list(range(modulus))
    def mul(a, b): return (a + b) % modulus
    def inv(a): return (-a) % modulus
    return elems, mul, inv, 0


def make_S3():
    import itertools
    elems = list(itertools.permutations(range(3)))
    def mul(p, q):
        return tuple(p[q[i]] for i in range(3))
    def inv(p):
        r = [0]*3
        for i in range(3):
            r[p[i]] = i
        return tuple(r)
    return elems, mul, inv, (0, 1, 2)


def make_D4():
    elems = [(a, x) for a in range(4) for x in range(2)]
    def mul(g, h):
        a, x = g
        b, y = h
        return ((a + (b if x == 0 else -b)) % 4, (x + y) % 2)
    def inv(g):
        a, x = g
        if x == 0:
            return ((-a) % 4, 0)
        return (a, 1)
    return elems, mul, inv, (0, 0)


def make_Q8():
    BASE_MUL = [
        [0, 1, 2, 3],
        [1, 0, 3, 2],
        [2, 3, 0, 1],
        [3, 2, 1, 0],
    ]
    BASE_SIGN = [
        [1, 1, 1, 1],
        [1, -1, 1, -1],
        [1, -1, -1, 1],
        [1, 1, -1, -1],
    ]
    elems = [(s, b) for s in (1, -1) for b in range(4)]
    def mul(g, h):
        s1, b1 = g
        s2, b2 = h
        return (s1 * s2 * BASE_SIGN[b1][b2], BASE_MUL[b1][b2])
    def inv(g):
        s, b = g
        if b == 0:
            return (s, 0)
        return (-s, b)
    return elems, mul, inv, (1, 0)

# ---------- Fast cylinder reachability (bitset BFS) ----------

def cylinder_reachable_fast(A, L, elems, mul, identity):
    """BFS over reachable (time, group_idx) states. Returns list of bitsets."""
    idx = {g: i for i, g in enumerate(elems)}
    nG = len(elems)
    reach = [0] * (L + 1)  # reach[t] = bitmask over group indices
    reach[0] = 1 << idx[identity]
    changed = True
    while changed:
        changed = False
        for t in range(L + 1):
            if reach[t] == 0:
                continue
            mask = reach[t]
            for (s, h) in A:
                nt = t + s
                if nt > L:
                    continue
                hi = idx[h]
                # for each g in reach[t], add mul(g, h)
                new_mask = 0
                m = mask
                while m:
                    lsb = m & (-m)
                    gi = lsb.bit_length() - 1
                    ng = mul(elems[gi], h)
                    new_mask |= 1 << idx[ng]
                    m ^= lsb
                if new_mask & ~reach[nt]:
                    reach[nt] |= new_mask
                    changed = True
    return reach


def cylinder_avoids_fast(A, L, nu, elems, mul, identity):
    idx = {g: i for i, g in enumerate(elems)}
    reach = cylinder_reachable_fast(A, L, elems, mul, identity)
    return not ((reach[L] >> idx[nu]) & 1)


def max_cylinder_enum(m, L, nu, elems, mul, identity, max_size=None):
    """Exhaustive max |A| ⊆ {1..m}×G avoiding (L,nu). For small spaces only."""
    candidates = [(t, g) for t in range(1, m + 1) for g in elems]
    n = len(candidates)
    if max_size is None:
        max_size = n
    for r in range(min(n, max_size), 0, -1):
        for combo in combinations(range(n), r):
            A = [candidates[i] for i in combo]
            if cylinder_avoids_fast(A, L, nu, elems, mul, identity):
                return r
    return 0

# ---------- Part B1: Non-abelian reflection ----------

def part_B1_nonabelian():
    print("=== PART B1: Non-abelian reflection law (S_3, D_4, Q_8) ===")
    groups = [
        ("S_3", make_S3(), (1, 0, 2)),   # nu = transposition (non-central)
        ("D_4", make_D4(), (1, 1)),       # nu = reflection (non-central)
        ("Q_8", make_Q8(), (1, 1)),       # nu = i (non-central; center = {±1})
    ]
    L = 5
    for name, (elems, mul, inv, identity), nu in groups:
        nG = len(elems)

        # Test 1: Is phi(g) = g^{-1}*nu an involution on the group coordinate?
        # phi(phi(g)) = (g^{-1}*nu)^{-1} * nu = nu^{-1}*g*nu. Equals g iff [g,nu]=e.
        noncomm = sum(1 for g in elems if mul(inv(mul(inv(g), nu)), nu) != g)
        phi_invol = (noncomm == 0)
        print("  %s: |G|=%d, phi=g^{-1}nu involution? %s (%d/%d non-commuting)"
              % (name, nG, phi_invol, noncomm, nG))

        # Test 2: Pair exclusivity — z * phi(z) = (L, nu) always?
        # (s,g)*(L-s, g^{-1}nu) = (L, g*g^{-1}*nu) = (L,nu). YES.
        pair_ok = all(mul(g, mul(inv(g), nu)) == nu for g in elems)
        _ck(pair_ok, "%s pair exclusivity" % name)
        print("  %s: pair exclusivity z*phi(z)=(L,nu): %s" % (name, pair_ok))

        # Test 3: Reverse order — phi(z) * z = (L, nu)?
        # (L-s, g^{-1}nu)*(s,g) = (L, g^{-1}*nu*g). Equals nu iff [g,nu]=e.
        rev_ok_count = sum(1 for g in elems if mul(mul(inv(g), nu), g) == nu)
        print("  %s: reverse order phi(z)*z=(L,nu) for %d/%d elements" % (name, rev_ok_count, nG))

        # Test 4: phi-graph cycle structure on {1..L-1}×G (excluding midpoint)
        # phi(s,g) = (L-s, g^{-1}*nu). Cycles in the undirected graph z—phi(z).
        # phi^2(s,g) = (s, nu^{-1}*g*nu). Cycle length = 2 * ord(conj by nu on g).
        seen = set()
        cycle_lengths = []
        for s in range(1, L):
            if s == L - s:
                continue  # midpoint
            for g in elems:
                if (s, g) in seen:
                    continue
                # trace cycle
                cycle = []
                cs, cg = s, g
                while (cs, cg) not in seen:
                    seen.add((cs, cg))
                    cycle.append((cs, cg))
                    cs, cg = L - cs, mul(inv(cg), nu)
                cycle_lengths.append(len(cycle))
        all_even = all(cl % 2 == 0 for cl in cycle_lengths)
        max_cl = max(cycle_lengths) if cycle_lengths else 0
        print("  %s: phi-graph cycles: count=%d, all_even=%s, max_len=%d"
              % (name, len(cycle_lengths), all_even, max_cl))
        # MIS bound: sum floor(cl/2) over cycles
        mis_bound = sum(cl // 2 for cl in cycle_lengths)
        half_vertices = sum(cycle_lengths) // 2
        print("  %s: MIS bound=%d, half_vertices=%d, equal=%s"
              % (name, mis_bound, half_vertices, mis_bound == half_vertices))

        # Test 5: Exact G_cyl on tiny instance — does reflection identity hold?
        # L=5, m=3: G_cyl(nu;3) =? |G|*(3-2) + G_cyl(nu;1) = |G| + G_cyl(nu;1)
        # G_cyl(nu;1): A ⊆ {1}×G, avoid (5,nu). Max = |G| (take all, since 5*1=5, need 5 copies of same element to reach time 5 — but repetition allowed!)
        # Actually with repetition, taking all of {1}×G: can we hit (5,nu)?
        # Need g1*g2*g3*g4*g5 = nu with each gi ∈ G. Since we have all elements, yes if nu is a product of 5 elements.
        # For most groups this is always possible. So G_cyl(nu;1) < |G| typically.
        # Let me just compute small cases exactly.
        m_small = 2
        g_cyl_2 = max_cylinder_enum(m_small, L, nu, elems, mul, identity, max_size=nG * m_small)
        # Reflection identity prediction for m=2, L=5: floor(L/2)=2, so m=2 is NOT > floor(L/2).
        # Identity applies for floor(L/2) <= m < L, i.e., m ∈ {2,3,4}.
        # m=2: G_cyl(nu;2) =? |G|*(2-2) + G_cyl(nu;5-2-1) = 0 + G_cyl(nu;2). Trivial.
        # m=3: G_cyl(nu;3) =? |G|*(3-2) + G_cyl(nu;1) = |G| + G_cyl(nu;1)
        # m=4: G_cyl(nu;4) =? |G|*(4-2) + G_cyl(nu;0) = 2|G|
        # Compute G_cyl(nu;1) and G_cyl(nu;3) exactly (small enough)
        g_cyl_1 = max_cylinder_enum(1, L, nu, elems, mul, identity, max_size=nG)
        print("  %s: G_cyl(nu;1)=%d (of %d possible)" % (name, g_cyl_1, nG))

        # For m=3, candidates = 3*nG. For S_3: 18, D_4/Q_8: 24. Too many for full enum.
        # Use the MIS upper bound from pair exclusivity instead.
        # Pairs: {(s,g), (L-s, g^{-1}nu)} for s ∈ {1,2} (s < L/2=2.5).
        # s=1 pairs with s=4, s=2 pairs with s=3. So {1,2,3,4}×G partitioned into 2|G| pairs.
        # MIS <= 2|G| (one per pair). But phi is not involution — pairs overlap!
        # Actually the graph z—phi(z) on {1,2,3,4}×G: each vertex has degree 2 (phi and phi^{-1}).
        # Wait, phi is a bijection, so the graph is a union of cycles. MIS on even cycles = half.
        # Total vertices = 4|G|. Half = 2|G|. So MIS <= 2|G|.
        # For m=3 (A ⊆ {1,2,3}×G), the relevant subgraph has 3|G| vertices.
        # Pairs within {1,2,3}: s=1↔4 (4 not in range), s=2↔3 (both in range), s=3↔2.
        # So within {1,2,3}×G: s=1 elements pair with s=4 (outside), s=2↔s=3 pair internally.
        # MIS on {1,2,3}×G <= |G| (all s=1) + |G| (one from each s=2/s=3 pair) = 2|G|.
        # But wait, s=1 elements also have phi-partners at s=4 which are NOT in A (since m=3).
        # So s=1 elements are unconstrained by pair exclusivity within the cutoff!
        # Hmm, but they could combine with other elements to hit (L,nu) via longer products.
        print("  %s: (skipping exact G_cyl for m>=3 — too large for enumeration)" % name)
        print()

    # Abelian baseline for comparison
    print("  --- Abelian baseline (Z/4Z) ---")
    elems, mul, inv, identity = make_abelian(4)
    nu = 1
    nG = 4
    noncomm = sum(1 for g in elems if mul(inv(mul(inv(g), nu)), nu) != g)
    print("  Z/4Z: phi involution? %s (%d non-commuting)" % (noncomm == 0, noncomm))
    g_cyl_1 = max_cylinder_enum(1, 5, nu, elems, mul, identity, max_size=nG)
    print("  Z/4Z: G_cyl(nu=1;1)=%d (of %d)" % (g_cyl_1, nG))
    print()

# ---------- Part B2: Two-target avoidance on Z/mZ ----------

def part_B2_two_target():
    print("=== PART B2: Two-target avoidance on Z/mZ ===")
    for modulus in [4, 6]:
        elems, mul, inv, identity = make_abelian(modulus)
        nG = len(elems)
        L = 5

        for nu1, nu2 in [(1, 2), (1, 3)]:
            if nu1 >= modulus or nu2 >= modulus or nu1 == nu2:
                continue

            def avoids_both(A):
                return (cylinder_avoids_fast(A, L, nu1, elems, mul, identity)
                        and cylinder_avoids_fast(A, L, nu2, elems, mul, identity))

            m = 2
            candidates = [(t, g) for t in range(1, m + 1) for g in elems]
            best = 0
            for r in range(len(candidates), 0, -1):
                found = False
                for combo in combinations(range(len(candidates)), r):
                    A = [candidates[i] for i in combo]
                    if avoids_both(A):
                        best = r
                        found = True
                        break
                if found:
                    break

            best1 = max_cylinder_enum(m, L, nu1, elems, mul, identity, max_size=len(candidates))
            best2 = max_cylinder_enum(m, L, nu2, elems, mul, identity, max_size=len(candidates))

            print("  Z/%dZ L=%d m=%d targets=(%d,%d): two-target max=%d, single=(%d,%d)"
                  % (modulus, L, m, nu1, nu2, best, best1, best2))
            _ck(best <= min(best1, best2), "two-target <= min single-target")

            # Key question: is two-target max STRICTLY less than min single?
            # If yes, the second target costs extra beyond the first.
            if best < min(best1, best2):
                print("    -> second target costs %d extra" % (min(best1, best2) - best))
        print()

# ---------- Part B3: Cylinder defect bound ----------

def S_env(d):
    """S(d) = sup_k Leb(U_k ∩ [0,d])."""
    best = Fraction(0)
    for k in range(1, 20):
        total = Fraction(0)
        for j in range(1, k + 2):
            lo = Fraction(j, k + 1)
            hi = Fraction(j, k)
            if lo >= d:
                break
            total += min(d, hi) - lo
        if total > best:
            best = total
    return best


def P_prime(p, d):
    if p < 2:
        return Fraction(0)
    total = Fraction(0)
    for j in range(p):
        term = d - Fraction(j, p - 1)
        if term > 0:
            total += term
    return total / p


def B_G_abelian(nu, d, modulus):
    """B_G(nu; d) = max{S(d), d*delta_G(nu), max_p P_p(d)} for G = Z/modulus."""
    best_delta = Fraction(0)
    for d_div in range(1, modulus + 1):
        if modulus % d_div == 0:
            if nu % d_div != 0:
                val = Fraction(1, d_div)
                if val > best_delta:
                    best_delta = val
    best_P = Fraction(0)
    for p in range(2, modulus + 1):
        is_prime = all(p % q != 0 for q in range(2, isqrt(p) + 1))
        if is_prime and modulus % p == 0:
            if nu % p != 0:
                val = P_prime(p, d)
                if val > best_P:
                    best_P = val
    s_val = S_env(d)
    d_delta = d * best_delta
    return max(s_val, d_delta, best_P)


def part_B3_defect():
    print("=== PART B3: Discrete cylinder defect |G_cyl - L*|G|*V_G| ===")
    max_defect = Fraction(0)
    n_inst = 0
    for modulus in [2, 3]:
        elems, mul, inv, identity = make_abelian(modulus)
        nG = len(elems)
        L = 5
        half = L // 2

        for nu in range(modulus):
            for m_cut in range(half + 1, L):
                d = Fraction(m_cut, L)
                if d <= Fraction(1, 2):
                    continue
                g_cyl = max_cylinder_enum(m_cut, L, nu, elems, mul, identity,
                                           max_size=nG * m_cut)
                B_val = B_G_abelian(nu, 1 - d, modulus)
                V_cont = (d - Fraction(1, 2)) + B_val
                predicted = L * nG * V_cont
                defect = abs(Fraction(g_cyl) - predicted)
                print("  Z/%dZ nu=%d L=%d m=%d: G_cyl=%d, L*|G|*V=%s, |defect|=%s"
                      % (modulus, nu, L, m_cut, g_cyl, predicted, defect))
                max_defect = max(max_defect, defect)
                n_inst += 1
                # Only a sanity gate for THESE L=5 instances; it is not a general
                # bound (the wall script's Part 1b has defects > |G| at larger L).
                _ck(defect <= nG, "defect <= |G| at Z/%dZ nu=%d m=%d" % (modulus, nu, m_cut))
        print()
    print("  max |defect| over the %d instances above = %s" % (n_inst, max_defect))

# ---------- Main ----------

def main():
    part_A()
    print()
    part_B1_nonabelian()
    part_B2_two_target()
    part_B3_defect()
    print()
    print("GATES: %d passed, %d failed" % (GATES_PASSED, GATES_FAILED))
    _ck(GATES_FAILED == 0, "zero gate failures")
    print("ALL CHECKS PASSED")

if __name__ == "__main__":
    main()
