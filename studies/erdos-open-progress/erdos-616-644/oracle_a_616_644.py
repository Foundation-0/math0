"""
oracle_a_616_644.py — Independent Exact-Rational (fractions.Fraction) Verifier
for Erdős Problem #616 (Helly-Order & Pairwise-Overlap Closure + Star Rigidity)
and Erdős Problem #644 (Fano plane / P(7,2) ingredients; gamma(r) and the complete-hypergraph lower bound).

Rules enforced:
  - Pure Python stdlib (fractions.Fraction + itertools) only.
  - Zero floats, zero bare asserts, zero shared imports with oracle_b_616_644.py.
  - Adversarial negative controls included.
"""

from fractions import Fraction
from itertools import combinations, product


def require(cond, msg):
    if not cond:
        raise RuntimeError(f"ORACLE_A_FAILURE: {msg}")


# ============================================================================
# 1. Exact Rational Simplex (Phase I + Phase II, Bland's Rule)
# ============================================================================
def exact_simplex_min(obj, eqs, geqs):
    n = len(obj)
    rows = []
    for row, rhs in eqs:
        if rhs < 0:
            row = [-x for x in row]
            rhs = -rhs
        rows.append((list(row), rhs, None, True))
    for row, rhs in geqs:
        if rhs > 0:
            rows.append((list(row), rhs, -1, True))
        elif rhs == 0:
            rows.append(([-x for x in row], Fraction(0), +1, False))
        else:
            rows.append(([-x for x in row], -rhs, +1, False))

    m = len(rows)
    col = n
    s_cols = []
    for i, (_, _, st, _) in enumerate(rows):
        if st is not None:
            s_cols.append((i, col, st))
            col += 1
    art_start = col
    a_cols = []
    for i, (_, _, _, na) in enumerate(rows):
        if na:
            a_cols.append((i, col))
            col += 1
    tot = col
    tab = [[Fraction(0)] * (tot + 1) for _ in range(m + 1)]
    basis = [-1] * m
    for i, (rv, rhs, _, _) in enumerate(rows):
        for j in range(n):
            tab[i][j] = rv[j]
        tab[i][tot] = rhs
    for i, c, st in s_cols:
        tab[i][c] = Fraction(st)
        if st == 1:
            basis[i] = c
    for i, c in a_cols:
        tab[i][c] = Fraction(1)
        basis[i] = c
        tab[m][c] = Fraction(1)
    for i, _ in a_cols:
        for c in range(tot + 1):
            tab[m][c] -= tab[i][c]

    def pivot_loop(limit_col):
        for _ in range(1000):
            enter = -1
            for c in range(limit_col):
                if tab[m][c] < 0:
                    enter = c
                    break
            if enter == -1:
                return True
            leave = -1
            best = None
            for r in range(m):
                a = tab[r][enter]
                if a > 0:
                    rat = tab[r][tot] / a
                    if leave == -1 or rat < best or (rat == best and basis[r] < basis[leave]):
                        leave = r
                        best = rat
            if leave == -1:
                return False
            piv = tab[leave][enter]
            tab[leave] = [v / piv for v in tab[leave]]
            for r in range(m + 1):
                if r != leave and tab[r][enter] != 0:
                    fac = tab[r][enter]
                    tab[r] = [tab[r][c] - fac * tab[leave][c] for c in range(tot + 1)]
            basis[leave] = enter
        raise RuntimeError("Simplex iteration limit")

    ok1 = pivot_loop(tot)
    if not ok1 or -tab[m][tot] > 0:
        return None, None
    for r in range(m):
        if basis[r] >= art_start:
            pc = -1
            for c in range(art_start):
                if tab[r][c] != 0:
                    pc = c
                    break
            if pc != -1:
                piv = tab[r][pc]
                tab[r] = [v / piv for v in tab[r]]
                for rr in range(m):
                    if rr != r and tab[rr][pc] != 0:
                        fac = tab[rr][pc]
                        tab[rr] = [tab[rr][c] - fac * tab[r][c] for c in range(tot + 1)]
                basis[r] = pc
    tab[m] = [Fraction(0)] * (tot + 1)
    for j in range(n):
        tab[m][j] = obj[j]
    for r in range(m):
        bc = basis[r]
        if bc < art_start and tab[m][bc] != 0:
            fac = tab[m][bc]
            tab[m] = [tab[m][c] - fac * tab[r][c] for c in range(tot + 1)]
    ok2 = pivot_loop(art_start)
    if not ok2:
        return None, None
    sol = [Fraction(0)] * n
    for r in range(m):
        if basis[r] < n:
            sol[basis[r]] = tab[r][tot]
    return -tab[m][tot], sol


# ============================================================================
# 2. Verify #616 Universal Helly-Order Farkas LP for m = 4..8
# ============================================================================
def verify_616_helly_lp():
    for m in range(4, 9):
        for q in (Fraction(1), Fraction(10, 9), Fraction(6, 5), Fraction(3, 2), Fraction(2)):
            # Vars: [W0, W1, W2, Yt, Yo]
            obj = [Fraction(m - 3), Fraction(m - 3), Fraction(m - 3), Fraction(m - 2), Fraction(m - 2)]
            eqs = [([Fraction(1), Fraction(0), Fraction(0), Fraction(1), Fraction(0)], q)]
            geqs = [
                ([Fraction(0), Fraction(1), Fraction(0), Fraction(m - 2), Fraction(2)], Fraction(2 * (m - 2)) * q),
                ([Fraction(0), Fraction(0), Fraction(1), Fraction(0), Fraction(m - 3)],
                 Fraction((m - 2) * (m - 3), 2) * q),
                ([Fraction(0), Fraction(0), Fraction(0), Fraction(-1), Fraction(0)], -2 * (q - 1)),
            ]
            z_opt, _ = exact_simplex_min(obj, eqs, geqs)
            expected_z = Fraction(m - 1) * q + Fraction(m * m - 4 * m + 2)
            require(z_opt == expected_z,
                    f"m={m}, q={q}: z_opt={z_opt} != expected={expected_z}")
            r_min = z_opt / Fraction(m - 3)
            if m >= 5:
                require(Fraction(1) / r_min <= Fraction(2, 11),
                        f"m={m}, q={q}: 1/r_min={Fraction(1)/r_min} > 2/11")
            if m == 4 and q >= Fraction(10, 9):
                require(Fraction(1) / r_min <= Fraction(3, 16),
                        f"m=4, q={q}: 1/r_min={Fraction(1)/r_min} > 3/16")
    print("[PASS] Oracle A: #616 Universal Helly-Order Farkas LP exact match for m=4..8, q in {1, 10/9, 6/5, 3/2, 2}.")


# ============================================================================
# 3. Verify #616 k-Edge Symmetric All-4-Empty Venn LP Formula: r_min(k) = 6 - 4/(k-2)
# ============================================================================
def verify_616_symmetric_all4_empty():
    # Exact simplex optimum of the k-edge all-4-empty Venn LP (every vertex lies in at most 3 of the k
    # edges; every edge has size r; pairwise intersections >= 1; every 4 edges have union >= 3r).
    # k = 8 takes about half a minute in pure-Fraction arithmetic; k = 9 exceeds the simplex
    # iteration cap, so for k >= 9 only primal witnesses (upper bounds on r_min) are checked below.
    for k in (4, 5, 6, 7, 8):
        vmasks = [mask for mask in range(1, 1 << k) if mask.bit_count() <= 3]
        nv = len(vmasks)
        obj = [Fraction(0)] * nv + [Fraction(1)]
        eqs = []
        geqs = []
        for i in range(k):
            eqs.append(([Fraction(1 if ((mask >> i) & 1) else 0) for mask in vmasks] + [Fraction(-1)], Fraction(0)))
        for i, j in combinations(range(k), 2):
            bit = (1 << i) | (1 << j)
            geqs.append(([Fraction(1 if ((mask & bit) == bit) else 0) for mask in vmasks] + [Fraction(0)], Fraction(1)))
        for quad in combinations(range(k), 4):
            sub = sum(1 << x for x in quad)
            geqs.append(([Fraction(1 if (mask & sub) else 0) for mask in vmasks] + [Fraction(-3)], Fraction(0)))
        r_opt, _ = exact_simplex_min(obj, eqs, geqs)
        expected = Fraction(6) - Fraction(4, k - 2)
        require(r_opt == expected, f"k={k}: r_opt={r_opt} != expected={expected}")
    # For k = 9..12 ONLY the primal side is checked: an explicit feasible symmetric point
    # (triple/private weights) attains r = 6 - 4/(k-2), i.e. r_min(k) <= 6 - 4/(k-2).
    # No dual/optimality certificate is computed for k >= 9.
    for k in range(9, 13):
        x3 = Fraction(1, k - 2)
        tri_hit = Fraction(k * (k - 1) * (k - 2) // 6 - (k - 4) * (k - 5) * (k - 6) // 6)
        x1 = Fraction(3 * (k - 1), 2) - tri_hit * x3
        require(x1 > 0, f"k={k}: x1={x1} <= 0")
        r_val = x1 + Fraction(k - 1, 2)
        expected = Fraction(6) - Fraction(4, k - 2)
        require(r_val == expected, f"k={k}: r_val={r_val} != expected={expected}")
        # Verify 4-union == 3*r_val and pairwise == 1
        require((k - 2) * x3 == Fraction(1), f"k={k}: pairwise != 1")
        require(4 * x1 + tri_hit * x3 == 3 * r_val, f"k={k}: 4-union != 3r")
    print("[PASS] Oracle A: #616 k-edge all-4-empty Venn LP optimum r_min(k) = 6 - 4/(k-2) verified by exact simplex for k=4..8 (k=8: 16/3 = 1/(3/16)); primal witnesses only (r_min(k) <= 6 - 4/(k-2)) for k=9..12.")


# ============================================================================
# 4. Verify Concrete EHT91 (3/16) & 4-Intersecting (8/45 < 2/11) Realizations + Negative Control
# ============================================================================
def verify_616_constructions_and_neg_control():
    # EHT91 construction for m_param = 1..6:
    # Core A of size 9*m - 1? Wait: for 3-intersecting on core A of size b, edge takes s from A and p = r - s private.
    # Take b = 9*q - 1, s = 6*q, r = 16*q - 2? Let's test exact finite integer parameters!
    # Condition:
    #   (1) 3-intersecting: 3*s > 2*b  <=>  3*s >= 2*b + 1
    #   (2) 4-union > 3*r - 3: ceil(4*s/3) + 4*(r - s) >= 3*r - 2  <=>  r >= 4*s - ceil(4*s/3) - 2
    #   (3) m-union (m >= 5): ceil(m*s/(m-1)) + m*(r - s) >= 3*r - 2
    #   (4) tau = b - s + 1
    for q in range(1, 10):
        s = 6 * q
        b = 9 * q - 1
        require(3 * s > 2 * b, f"q={q}: not 3-intersecting")
        u4_core = (4 * s + 2) // 3 # ceil(4*s/3) = 8*q
        r = 4 * s - u4_core - 2    # = 16*q - 2
        if r < s:
            r = s
        # Verify ALL m >= 4:
        for m_edges in range(4, 25):
            um_core = (m_edges * s + (m_edges - 2)) // (m_edges - 1)
            um_total = um_core + m_edges * (r - s)
            require(um_total >= 3 * r - 2, f"EHT91 q={q}, m={m_edges}: union {um_total} < {3*r-2}")
        tau = b - s + 1  # = 3*q
        # Check ratio approaches 3/16 and satisfies 5*tau <= r + 4!
        require(5 * tau <= r + 4, f"EHT91 q={q}: violates 5*tau <= r + 4")
        require(16 * tau == 3 * r + 6, f"EHT91 q={q}: exact 16*tau = {16*tau} vs 3*r+6 = {3*r+6}")
    # Concrete 4-intersecting construction (8/45 < 2/11 < 3/16):
    for q in range(1, 10):
        s = 12 * q
        b = 16 * q - 1
        require(4 * s > 3 * b, f"4-int q={q}: not 4-intersecting")
        # Smallest empty intersection has m = 5 edges: ceil(5*s/4) = 15*q
        # 5*(r - s) + 15*q >= 3*r - 2  <=>  2*r >= 45*q - 2  <=>  r = ceil((45*q - 2)/2)
        r = (45 * q - 1) // 2
        for m_edges in range(5, 30):
            um_core = (m_edges * s + (m_edges - 2)) // (m_edges - 1)
            um_total = um_core + m_edges * (r - s)
            require(um_total >= 3 * r - 2, f"4-int q={q}, m={m_edges}: union {um_total} < {3*r-2}")
        tau = b - s + 1  # = 4*q
        # MUST obey our new Theorem 616.1: 11 * tau <= 2 * r + 9!
        require(11 * tau <= 2 * r + 9, f"4-int q={q}: violates 11*tau <= 2*r + 9")
    # ADVERSARIAL NEGATIVE CONTROL 1 (#616):
    # Shrink r by 1 in EHT91 (q=2: s=12, b=17, r=29 instead of 30) => 4-union = 16 + 4*(17) = 84 < 3*29 - 2 = 85!
    s_bad, b_bad, r_bad = 12, 17, 29
    u4_bad = ((4 * s_bad + 2) // 3) + 4 * (r_bad - s_bad)
    require(u4_bad <= 3 * r_bad - 3, "Adversarial negative control 1 failed to violate HasLocal3r3!")
    # ADVERSARIAL NEGATIVE CONTROL 2 (#616 Star Rigidity):
    # At N = 3*t = 6 (t = 2, NOT 3*t - 1 = 5!), H = K_3 cup K_3 is 2-uniform, covers all 1-subsets,
    # has NO 3 edges covering [6], AND IS NOT A STAR (no common center vertex)!
    edges_k3k3 = [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5)]
    # Check covers all 1-subsets
    covered_v = set(v for e in edges_k3k3 for v in e)
    require(covered_v == set(range(6)), "K3+K3 negative control must cover all 6 vertices")
    # Check no 3 edges cover all 6 vertices
    for e1, e2, e3 in combinations(edges_k3k3, 3):
        require(len(set(e1) | set(e2) | set(e3)) < 6, "K3+K3 had 3-edge cover!")
    # Check NOT a star (intersection of all edges is empty)
    common = set(range(6))
    for e in edges_k3k3:
        common &= set(e)
    require(len(common) == 0, "K3+K3 negative control unexpectedly had common center!")
    print("[PASS] Oracle A: #616 EHT91 (3/16), 4-int (8/45 <= 2/11), and 2 adversarial negative controls verified.")


# ============================================================================
# 5a. gamma(r) and the complete-hypergraph lower bound for f(k, r)
# ============================================================================
# Complete hypergraph ([N] choose k) has tau = N - k + 1.  It FAILS P(r, 2) iff there are r sets
# C_1..C_r of size c = N - k (the complements of r edges) such that every pair {x, y} of [N] lies
# inside some C_i (then no pair {x, y} meets every one of the r edges).  For v in [N] let
# S_v = {i : v in C_i}.  Covering all pairs means S_u & S_v != {} for all u != v, and S_v != {}
# (N >= 2); so the empirical distribution of S_v is supported on a pairwise intersecting family
# F on [r] and each marginal P(i in S) equals |C_i| / N = c / N.  Hence covering forces
# c / N >= gamma(r), where
#     gamma(r) := min over intersecting families F on [r] and probability weights on F
#                 of the largest marginal max_i P(i in S).
# So ([N] choose k) satisfies P(r, 2) whenever (N - k) / N < gamma(r).


def maximal_intersecting_families(r):
    """All maximal intersecting families on [r] (up-sets containing exactly one set of each
    complementary pair), by backtracking.  Every intersecting family lies in one of them, so the
    minimum defining gamma(r) may be taken over these."""
    full = (1 << r) - 1
    status = [None] * (1 << r)
    out = []

    def set_in(s0, trail):
        stack = [s0]
        while stack:
            x = stack.pop()
            if status[x] is True:
                continue
            if status[x] is False:
                return False
            status[x] = True
            trail.append(x)
            y = full ^ x
            if status[y] is True:
                return False
            if status[y] is None:
                status[y] = False
                trail.append(y)
            for i in range(r):
                if not (x >> i) & 1:
                    stack.append(x | (1 << i))
        return True

    def rec(idx):
        while idx <= full and status[idx] is not None:
            idx += 1
        if idx > full:
            out.append([x for x in range(1 << r) if status[x] is True])
            return
        for pick in (idx, full ^ idx):
            trail = []
            if set_in(pick, trail):
                rec(idx + 1)
            for x in trail:
                status[x] = None

    rec(0)
    return out


def gamma_of_family(fam, r):
    """min over probability weights w on fam of max_i sum_{S in fam, i in S} w_S (exact LP)."""
    n = len(fam)
    obj = [Fraction(0)] * n + [Fraction(1)]
    eqs = [([Fraction(1)] * n + [Fraction(0)], Fraction(1))]
    geqs = []
    for i in range(r):
        geqs.append(([Fraction(-1 if (s >> i) & 1 else 0) for s in fam] + [Fraction(1)], Fraction(0)))
    val, _ = exact_simplex_min(obj, eqs, geqs)
    require(val is not None, f"gamma LP infeasible for r={r}")
    return val


def gamma_exact_by_enumeration(r):
    fams = maximal_intersecting_families(r)
    for fam in fams:
        require(len(fam) == 1 << (r - 1), f"r={r}: family is not maximal intersecting")
        for a in fam:
            for b in fam:
                require((a & b) != 0, f"r={r}: family is not intersecting")
    return len(fams), min(gamma_of_family(fam, r) for fam in fams)


def coverable(n_pts, c, r):
    """Exact search: do r subsets of [n_pts], each of size c, cover every pair {x, y} (x < y)
    (i.e. every pair lies inside one of the subsets)?  Branches on the first uncovered pair."""
    sets_with = {}
    for x in range(n_pts):
        for y in range(x + 1, n_pts):
            sets_with[(x, y)] = [m for m in (sum(1 << z for z in comb) for comb in combinations(range(n_pts), c))
                                 if (m >> x) & 1 and (m >> y) & 1]
    all_pairs = [(x, y) for x in range(n_pts) for y in range(x + 1, n_pts)]
    per_set = c * (c - 1) // 2

    def search(chosen, left):
        unc = [p for p in all_pairs if not any(((m >> p[0]) & 1) and ((m >> p[1]) & 1) for m in chosen)]
        if not unc:
            return True
        if left == 0 or len(unc) > left * per_set:
            return False
        for m in sets_with[unc[0]]:
            if search(chosen + [m], left - 1):
                return True
        return False

    return search([], r)


def verify_644_gamma_and_lower_bound():
    # gamma(r) for r = 3..6: exhaustive exact LP over ALL maximal intersecting families on [r].
    expected_gamma = {3: Fraction(2, 3), 4: Fraction(3, 5), 5: Fraction(5, 9), 6: Fraction(1, 2)}
    expected_count = {3: 4, 4: 12, 5: 81, 6: 2646}
    gamma = {}
    for r in (3, 4, 5, 6):
        count, g = gamma_exact_by_enumeration(r)
        require(count == expected_count[r], f"r={r}: found {count} maximal intersecting families")
        require(g == expected_gamma[r], f"r={r}: gamma={g} != {expected_gamma[r]}")
        gamma[r] = g
    # gamma(7) = 3/7.  Upper bound: the Fano plane (uniform weights on its 7 lines, checked in
    # verify_644_exact: lines pairwise intersect, every point on 3 of 7 lines).  Lower bound: let m be
    # the minimum size of a set S0 in F.  Every set of F meets S0, so sum_{i in S0} p_i >= 1 and
    # max p_i >= 1/m; and sum_i p_i = E|S| >= m so max p_i >= m/7.  Hence
    # gamma(7) >= min_m max(m/7, 1/m) = 3/7 (attained at m = 3).  The same two-line argument gives
    # the exact value 1/2 at r = 6 and 2/3 at r = 3 (cross-checked against the LP values above).
    def size_bound(r):
        return min(max(Fraction(m, r), Fraction(1, m)) for m in range(1, r + 1))
    require(size_bound(7) == Fraction(3, 7), "size-argument lower bound for r=7 is not 3/7")
    require(size_bound(6) == gamma[6] and size_bound(3) == gamma[3], "size argument disagrees with LP at r=3 or 6")
    for r in (4, 5):
        require(size_bound(r) <= gamma[r], f"size argument exceeds LP gamma at r={r}")
    gamma[7] = Fraction(3, 7)

    for r, g in gamma.items():
        one_minus_g = 1 - g
        num, den = one_minus_g.numerator, one_minus_g.denominator
        c_exp = g / one_minus_g
        c_num, c_den = c_exp.numerator, c_exp.denominator
        for k in range(4, 25):
            # Largest N with (N - k) / N < gamma(r), i.e. N * (1 - gamma) < k.
            n_max = (k * den - 1) // num
            require(Fraction(n_max - k, n_max) < g, f"r={r}, k={k}: (N-k)/N >= gamma(r)")
            require(Fraction(n_max + 1 - k, n_max + 1) >= g, f"r={r}, k={k}: N not maximal")
            tau_lb = n_max - k + 1
            ceil_ck = (c_num * k + c_den - 1) // c_den
            require(tau_lb == ceil_ck, f"r={r}, k={k}: tau={tau_lb} != ceil(gamma k/(1-gamma))={ceil_ck}")
    # Direct brute-force confirmation of the covering lemma on small instances: at the largest N
    # with (N - k) / N < gamma(r), no r sets of size N - k cover all pairs of [N], i.e.
    # ([N] choose k) really has P(r, 2).
    checked = 0
    for r in (3, 4, 5, 6, 7):
        g = gamma[r]
        num, den = (1 - g).numerator, (1 - g).denominator
        for k in range(2, 5):
            n_max = (k * den - 1) // num
            if n_max < k:
                continue
            require(not coverable(n_max, n_max - k, r), f"r={r}, k={k}, N={n_max}: pairs coverable, P(r,2) fails")
            checked += 1
    require(checked >= 10, "too few brute-force covering checks ran")
    # Tightness witnesses for the gamma values themselves: r = 3 (three disjoint complements) and r = 7 (Fano).
    require(coverable(6, 4, 3), "r=3: three 4-sets must cover all pairs of [6]")
    require(coverable(7, 3, 7), "r=7: seven 3-sets (Fano lines) must cover all pairs of [7]")
    print("[PASS] Oracle A: #644 gamma(r) computed (r=3..6 by exact LP over all maximal intersecting families: "
          "2/3, 3/5, 5/9, 1/2; r=7: 3/7 by the size argument + Fano witness) and lower bound "
          "tau >= ceil(gamma k/(1-gamma)) for ([N] choose k) with brute-force P(r,2) confirmation on small k.")


# ============================================================================
# 5. Verify #644 Fano 7-Line Intersection / degrees 3/7 & P(7, 2) Negative Control
# ============================================================================
def verify_644_exact():
    fano = [
        0b0000111, 0b0011001, 0b1100001,
        0b0101010, 0b1010010, 0b1001100, 0b0110100,
    ]
    # Verify Fano plane achieves max marginal = 3/7
    for a in fano:
        for b in fano:
            require((a & b) != 0, "Fano lines must pairwise intersect")
    for j in range(7):
        deg = sum(1 for line in fano if (line >> j) & 1)
        require(Fraction(deg, 7) == Fraction(3, 7), f"Fano degree at {j} != 3/7")

    # gamma(r) is computed (not hard-coded) below by verify_644_gamma_and_lower_bound().
    # ADVERSARIAL NEGATIVE CONTROL 3 (#644):
    # Complete hypergraph ([7] choose 4) has k=4, tau=4, alpha = (4+4-7)/4 = 1/4 < 1/2,
    # AND FAILS P(7, 2) via the 7 complements of Fano lines!
    comp_fano = [0b1111111 ^ line for line in fano]
    for e in comp_fano:
        require(e.bit_count() == 4, "Fano complement must have size 4")
    has_2_trans = False
    for u in range(7):
        for v in range(u, 7):
            mask_uv = (1 << u) | (1 << v)
            if all((e & mask_uv) != 0 for e in comp_fano):
                has_2_trans = True
    require(not has_2_trans, "Adversarial negative control 3 failed: Fano complements unexpectedly had 2-transversal!")
    print("[PASS] Oracle A: #644 Fano plane (pairwise-intersecting lines, all degrees 3/7) and Fano-complement negative control verified.")


if __name__ == "__main__":
    verify_616_helly_lp()
    verify_616_symmetric_all4_empty()
    verify_616_constructions_and_neg_control()
    verify_644_exact()
    verify_644_gamma_and_lower_bound()
    print("ORACLE_A_ALL_CHECKS_PASSED")
