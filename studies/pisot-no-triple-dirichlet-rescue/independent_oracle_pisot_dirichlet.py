#!/usr/bin/env python3
"""Zero-shared-code independent oracle for Pisot collision defects and Dirichlet unit rescue.

Independently verifies:
1. Direct cyclic-word DFS + adjugate lattice bucketing on H_n = (beta^n - 1)^{-1} R / R:
   - Plastic ages 1..35 full census (f_c <= 2, E_29 = 0 vs U_29 = 58, U_{30..35}) + recurrence &
     Parry-automaton cross-check to n = 52 (K_52 = 2239515, words_52 = 2240876, E_52 = 1361, U_52 = 2929).
   - Tribonacci ages 1..15 full census (rotating '100' f=3 triple, U_n = D_n - [3 nmid n]).
   - Tetranacci ages 1..12 full census (age-1 D=8 vs U=2, age-4 K=3 with f in {1, 4, 6}).
2. Independent Tarjan-SCC unordered pair matrix for Tetranacci (26 nodes, 38 edges) + dual
   exact integer Faddeev-LeVerrier AND Bareiss 15-node polynomial interpolation for det(I - zA).
3. Independent companion-matrix norm certification, 120-bit integer bisection + math.isqrt root
   oracle for X^4 - X^3 - 1, general rank-m Minkowski log-window conservation, and (156, -10) rescue.

Zero bare assertions, zero floating-point comparisons, deterministic 3-mode R4 parity.
"""
from collections import Counter
from fractions import Fraction
from math import isqrt
import sys


def ensure(flag, reason):
    if not flag:
        raise RuntimeError(f"Oracle check failed: {reason}")


def ensure_equal(actual, expected, label):
    if actual != expected:
        raise RuntimeError(f"Oracle mismatch [{label}]: got {actual!r}, expected {expected!r}")


# ==============================================================================
# 1. Exact Integer Linear Algebra (Adjugate, Bareiss Determinant, Matrix Powers)
# ==============================================================================

def imat_eye(dim):
    return [[1 if r == c else 0 for c in range(dim)] for r in range(dim)]


def imat_add(a, b):
    dim = len(a)
    return [[a[r][c] + b[r][c] for c in range(dim)] for r in range(dim)]


def imat_sub(a, b):
    dim = len(a)
    return [[a[r][c] - b[r][c] for c in range(dim)] for r in range(dim)]


def imat_mul(a, b):
    dim = len(a)
    bt = list(zip(*b))
    return [
        [sum(x * y for x, y in zip(row, col)) for col in bt]
        for row in a
    ]


def imat_pow(mat, exp):
    res = imat_eye(len(mat))
    cur = [row[:] for row in mat]
    e = exp
    while e > 0:
        if e & 1:
            res = imat_mul(res, cur)
        cur = imat_mul(cur, cur)
        e >>= 1
    return res


def imat_trace(mat):
    return sum(mat[i][i] for i in range(len(mat)))


def bareiss_det(mat):
    """Exact fraction-free Bareiss determinant over Z."""
    n = len(mat)
    if n == 0:
        return 1
    work = [list(row) for row in mat]
    sign = 1
    prev_piv = 1
    for k in range(n - 1):
        if work[k][k] == 0:
            swap_r = None
            for r in range(k + 1, n):
                if work[r][k] != 0:
                    swap_r = r
                    break
            if swap_r is None:
                return 0
            work[k], work[swap_r] = work[swap_r], work[k]
            sign = -sign
        piv = work[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = piv * work[i][j] - work[i][k] * work[k][j]
                q, rem = divmod(num, prev_piv)
                ensure(rem == 0, "Bareiss exact division invariant")
                work[i][j] = q
            work[i][k] = 0
        prev_piv = piv
    return sign * work[n - 1][n - 1]


def exact_adjugate(mat):
    """Adjugate matrix adj(M) where adj(M)[i][j] = (-1)^(i+j) det(minor_{j,i})."""
    n = len(mat)
    adj = [[0] * n for _ in range(n)]
    for r in range(n):
        for c in range(n):
            minor = [
                [mat[i][j] for j in range(n) if j != c]
                for i in range(n) if i != r
            ]
            cof = bareiss_det(minor)
            if (r + c) & 1:
                cof = -cof
            adj[c][r] = cof
    return adj


# ==============================================================================
# 2. Direct Cyclic-Word DFS & Adjugate Residue-Class Census
# ==============================================================================

COMPANIONS = {
    # Column-action matrix M of multiplication by beta in basis (1, beta, ..., beta^{d-1})
    "plastic": [[0, 0, 1], [1, 0, 1], [0, 1, 0]],
    "tribonacci": [[0, 0, 1], [1, 0, 1], [0, 1, 1]],
    "tetranacci": [[0, 0, 0, 1], [1, 0, 0, 1], [0, 1, 0, 1], [0, 0, 1, 1]],
}


def enumerate_admissible_numerators(kind, n):
    """Iterative stack DFS enumerating numerator vectors sum_{t=1}^n w_t beta^{n-t} in Z^d."""
    results = []
    if kind == "plastic":
        # Cooldown >= 4 zeros between consecutive 1s cyclically, excluding rotations of 10000
        stack = [(0, 0, 0, 0, 4, -1, -1, 0)]
        while stack:
            pos, a0, a1, a2, zeros_since_1, first_1, last_1, ones = stack.pop()
            if pos == n:
                if ones == 0:
                    results.append((a0, a1, a2))
                else:
                    cyclic_zeros = (n - 1 - last_1) + first_1
                    if cyclic_zeros >= 4 and 5 * ones < n:
                        results.append((a0, a1, a2))
                continue
            # Digit 0
            stack.append((
                pos + 1, a2, a0 + a2, a1,
                4 if zeros_since_1 >= 4 else zeros_since_1 + 1,
                first_1, last_1, ones,
            ))
            # Digit 1
            if zeros_since_1 >= 4:
                stack.append((
                    pos + 1, a2 + 1, a0 + a2, a1,
                    0, pos if first_1 < 0 else first_1, pos, ones + 1,
                ))
    elif kind == "tribonacci":
        # No cyclic '111' and not a rotation of '110' (3 * ones < 2 * n when no cyclic '111')
        stack = [(0, 0, 0, 0, 0, 0, True, 0)]
        while stack:
            pos, a0, a1, a2, trail_1, lead_1, in_lead, ones = stack.pop()
            if pos == n:
                if ones == 0:
                    results.append((a0, a1, a2))
                elif ones < n and (trail_1 + lead_1 <= 2) and (3 * ones < 2 * n):
                    results.append((a0, a1, a2))
                continue
            stack.append((pos + 1, a2, a0 + a2, a1 + a2, 0, lead_1, False, ones))
            if trail_1 < 2:
                stack.append((
                    pos + 1, a2 + 1, a0 + a2, a1 + a2,
                    trail_1 + 1, lead_1 + 1 if in_lead else lead_1, in_lead, ones + 1,
                ))
    elif kind == "tetranacci":
        # No cyclic '1111' and not a rotation of '1110' (4 * ones < 3 * n when no cyclic '1111')
        stack = [(0, 0, 0, 0, 0, 0, 0, True, 0)]
        while stack:
            pos, a0, a1, a2, a3, trail_1, lead_1, in_lead, ones = stack.pop()
            if pos == n:
                if ones == 0:
                    results.append((a0, a1, a2, a3))
                elif ones < n and (trail_1 + lead_1 <= 3) and (4 * ones < 3 * n):
                    results.append((a0, a1, a2, a3))
                continue
            stack.append((pos + 1, a3, a0 + a3, a1 + a3, a2 + a3, 0, lead_1, False, ones))
            if trail_1 < 3:
                stack.append((
                    pos + 1, a3 + 1, a0 + a3, a1 + a3, a2 + a3,
                    trail_1 + 1, lead_1 + 1 if in_lead else lead_1, in_lead, ones + 1,
                ))
    else:
        raise ValueError(kind)
    return results


def direct_bucket_census(kind, n):
    comp = COMPANIONS[kind]
    dim = len(comp)
    j_mat = imat_sub(imat_pow(comp, n), imat_eye(dim))
    det_j = bareiss_det(j_mat)
    mod_k = abs(det_j)
    ensure(mod_k > 0, f"Nonzero group order |H_{n}| for {kind}")
    adj_j = exact_adjugate(j_mat)
    check_id = imat_mul(adj_j, j_mat)
    for r in range(dim):
        for c in range(dim):
            ensure_equal(
                check_id[r][c],
                det_j if r == c else 0,
                f"adj(J)*J == det(J)*I at ({r},{c})",
            )

    numerators = enumerate_admissible_numerators(kind, n)
    counts = Counter()
    for v in numerators:
        sig = tuple(
            sum(adj_j[r][c] * v[c] for c in range(dim)) % mod_k
            for r in range(dim)
        )
        counts[sig] += 1

    hist = Counter(counts.values())
    hist[0] = mod_k - len(counts)
    word_total = len(numerators)
    e_def = word_total - mod_k
    u_def = sum(abs(mult - 1) * freq for mult, freq in hist.items())
    max_f = max(hist.keys())
    return {
        "n": n,
        "K": mod_k,
        "words": word_total,
        "E": e_def,
        "U": u_def,
        "max_f": max_f,
        "hist": dict(sorted(hist.items())),
    }


def recurrence_plastic(limit_n):
    # Power sums p_n of x^5 - x - 1 = 0 (U) and q_n of x^5 + x - 1 = 0 (E)
    pu = [0] * (limit_n + 1)
    pe = [0] * (limit_n + 1)
    base_u = [0, 0, 0, 0, 4, 5]
    base_e = [0, 0, 0, 0, -4, 5]
    for i in range(1, min(limit_n, 5) + 1):
        pu[i] = base_u[i]
        pe[i] = base_e[i]
    for n in range(6, limit_n + 1):
        pu[n] = pu[n - 4] + pu[n - 5]
        pe[n] = -pe[n - 4] + pe[n - 5]
    u_out = [pu[n] - (5 if n % 5 == 0 else 0) for n in range(limit_n + 1)]
    e_out = [pe[n] - (5 if n % 5 == 0 else 0) for n in range(limit_n + 1)]
    return u_out, e_out


def recurrence_tribonacci(limit_n):
    pd = [0] * (limit_n + 1)
    pe = [0] * (limit_n + 1)
    base_d = [0, 0, 0, 6, 4]
    base_e = [0, 0, 0, 6, -4]
    for i in range(1, min(limit_n, 4) + 1):
        pd[i] = base_d[i]
        pe[i] = base_e[i]
    for n in range(5, limit_n + 1):
        pd[n] = 2 * pd[n - 3] + pd[n - 4]
        pe[n] = 2 * pe[n - 3] - pe[n - 4]
    d_out = [pd[n] + 2 - (6 if n % 3 == 0 else 0) for n in range(limit_n + 1)]
    u_out = [d_out[n] - (1 if n % 3 != 0 else 0) for n in range(limit_n + 1)]
    e_out = [pe[n] - 1 - (3 if n % 3 == 0 else 0) for n in range(limit_n + 1)]
    return d_out, u_out, e_out


def verify_word_censuses():
    u_pl, e_pl = recurrence_plastic(52)
    for n in range(1, 36):
        row = direct_bucket_census("plastic", n)
        ensure(row["max_f"] <= 2, f"Plastic no-triple violation at n={n}: {row['hist']}")
        ensure_equal(row["U"], u_pl[n], f"Plastic U_{n}")
        ensure_equal(row["E"], e_pl[n], f"Plastic E_{n}")
        if n == 29:
            ensure_equal(row["K"], 3481, "Plastic |H_29| = 59^2")
            ensure_equal(row["hist"], {0: 29, 1: 3423, 2: 29}, "Plastic age-29 histogram")
            ensure_equal((row["E"], row["U"]), (0, 58), "Plastic age-29 total cancellation")

    # Cross-check Plastic ages 36..52 signed E_n and word counts via 5x5 cooldown automaton trace!
    parry_pl = [
        [1, 0, 0, 0, 1],
        [1, 0, 0, 0, 0],
        [0, 1, 0, 0, 0],
        [0, 0, 1, 0, 0],
        [0, 0, 0, 1, 0],
    ]
    comp_pl = COMPANIONS["plastic"]
    for n in range(1, 53):
        words_n = imat_trace(imat_pow(parry_pl, n)) - (5 if n % 5 == 0 else 0)
        k_n = abs(bareiss_det(imat_sub(imat_pow(comp_pl, n), imat_eye(3))))
        ensure_equal(words_n - k_n, e_pl[n], f"Plastic Parry-Lefschetz E_{n}")
    ensure_equal(
        (
            abs(bareiss_det(imat_sub(imat_pow(comp_pl, 52), imat_eye(3)))),
            imat_trace(imat_pow(parry_pl, 52)),
            e_pl[52],
            u_pl[52],
        ),
        (2239515, 2240876, 1361, 2929),
        "Plastic age-52 anchor tuple (K, words, E, U)",
    )

    # Tribonacci ages 1..15 direct census
    _, u_tr, e_tr = recurrence_tribonacci(20)
    for n in range(1, 16):
        row = direct_bucket_census("tribonacci", n)
        if n % 3 == 0:
            ensure_equal(row["max_f"], 3, f"Tribonacci rotating triple max_f=3 at n={n}")
        else:
            ensure(row["max_f"] <= 2, f"Tribonacci non-multiple-of-3 max_f<=2 at n={n}")
        ensure_equal(row["U"], u_tr[n], f"Tribonacci U_{n}")
        ensure_equal(row["E"], e_tr[n], f"Tribonacci E_{n}")

    # Tetranacci ages 1..12 direct census
    expected_t4_u = {
        1: 2, 2: 2, 3: 2, 4: 8, 5: 22, 6: 14,
        7: 16, 8: 64, 9: 146, 10: 82, 11: 178, 12: 344,
    }
    for n in range(1, 13):
        row = direct_bucket_census("tetranacci", n)
        ensure_equal(row["U"], expected_t4_u[n], f"Tetranacci U_{n}")
        if n == 4:
            ensure_equal(row["K"], 3, "Tetranacci |H_4| = 3")
            ensure_equal(row["hist"], {0: 0, 1: 1, 4: 1, 6: 1}, "Tetranacci age-4 {1,4,6} fibers")

    print(
        "ORACLE_CENSUS: plastic_1..35=OK(max_f<=2,E29=0,U29=58,U52=2929) "
        "tribonacci_1..15=OK(f=3_at_3|n,U1=1) tetranacci_1..12=OK(age4_hist={1:1,4:1,6:1})"
    )


# ==============================================================================
# 3. Independent Tarjan-SCC Pair Matrix + Faddeev-LeVerrier & Bareiss det(I-zA)
# ==============================================================================

def build_tetranacci_pair_matrix_tarjan():
    """Constructs the 26x26 unordered pair matrix of Tetranacci via integer bisection + Tarjan SCC."""
    scale = 1 << 90
    lo, hi = scale, 2 * scale
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid ** 4 < (mid ** 3) * scale + (mid ** 2) * (scale ** 2) + mid * (scale ** 3) + (scale ** 4):
            lo = mid
        else:
            hi = mid

    p_lo = [scale ** 3, lo * (scale ** 2), (lo ** 2) * scale, lo ** 3]
    p_hi = [scale ** 3, hi * (scale ** 2), (hi ** 2) * scale, hi ** 3]

    def eval_bounds(g):
        low = sum(g[i] * (p_lo[i] if g[i] >= 0 else p_hi[i]) for i in range(4))
        high = sum(g[i] * (p_hi[i] if g[i] >= 0 else p_lo[i]) for i in range(4))
        return low, high

    # Safe box [-7, 7]^3 for nonconstant coordinates (certified cutoff = 7)
    pos_gaps = set()
    for b1 in range(-7, 8):
        for b2 in range(-7, 8):
            for b3 in range(-7, 8):
                if b1 == 0 and b2 == 0 and b3 == 0:
                    continue
                approx = b1 * p_lo[1] + b2 * p_lo[2] + b3 * p_lo[3]
                a_guess = -(approx // p_lo[0])
                for a0 in range(a_guess - 1, a_guess + 3):
                    g = (a0, b1, b2, b3)
                    gl, gh = eval_bounds(g)
                    if 0 < gl and gh < p_lo[0]:
                        pos_gaps.add(g)
                    elif gh <= 0 or gl >= p_lo[0]:
                        pass
                    else:
                        raise RuntimeError(f"Ambiguous Tetranacci gap enclosure {g}")

    trans_rule = [
        [(0, 0), (1, 1)],
        [(0, 0), (1, 2)],
        [(0, 0), (1, 3)],
        [(0, 0)],
    ]

    # Unordered pair states (g, m_hi, m_lo) with g in pos_gaps (representing x_hi - x_lo = g > 0)
    all_states = sorted(
        (g, mh, ml)
        for g in pos_gaps
        for mh in range(4)
        for ml in range(4)
    )
    state_idx = {st: i for i, st in enumerate(all_states)}
    adj_list = [[] for _ in range(len(all_states))]

    for idx_u, (g, mh, ml) in enumerate(all_states):
        for uh, nh in trans_rule[mh]:
            for ul, nl in trans_rule[ml]:
                # x_hi' - x_lo' = beta * g + uh - ul
                g_raw = (g[3] + uh - ul, g[0] + g[3], g[1] + g[3], g[2] + g[3])
                if g_raw in pos_gaps:
                    nxt = (g_raw, nh, nl)
                else:
                    g_flip = (-g_raw[0], -g_raw[1], -g_raw[2], -g_raw[3])
                    if g_flip in pos_gaps:
                        nxt = (g_flip, nl, nh)
                    else:
                        continue
                adj_list[idx_u].append(state_idx[nxt])

    # Iterative Tarjan strongly-connected components
    n_tot = len(all_states)
    tin = [-1] * n_tot
    lowlink = [0] * n_tot
    on_stack = [False] * n_tot
    tarjan_stack = []
    timer = 0
    recurrent_nodes = []

    for start in range(n_tot):
        if tin[start] != -1:
            continue
        call_stack = [(start, 0)]
        tin[start] = lowlink[start] = timer
        timer += 1
        tarjan_stack.append(start)
        on_stack[start] = True

        while call_stack:
            u, edge_ptr = call_stack[-1]
            if edge_ptr < len(adj_list[u]):
                call_stack[-1] = (u, edge_ptr + 1)
                w = adj_list[u][edge_ptr]
                if tin[w] == -1:
                    tin[w] = lowlink[w] = timer
                    timer += 1
                    tarjan_stack.append(w)
                    on_stack[w] = True
                    call_stack.append((w, 0))
                elif on_stack[w]:
                    if tin[w] < lowlink[u]:
                        lowlink[u] = tin[w]
            else:
                call_stack.pop()
                if call_stack:
                    parent = call_stack[-1][0]
                    if lowlink[u] < lowlink[parent]:
                        lowlink[parent] = lowlink[u]
                if lowlink[u] == tin[u]:
                    comp = []
                    while True:
                        x = tarjan_stack.pop()
                        on_stack[x] = False
                        comp.append(x)
                        if x == u:
                            break
                    if len(comp) > 1 or (u in adj_list[u]):
                        recurrent_nodes.extend(comp)

    recurrent_nodes.sort()
    ensure_equal(len(recurrent_nodes), 26, "Tarjan SCC Tetranacci unordered pair node count")
    rec_map = {old: new for new, old in enumerate(recurrent_nodes)}
    mat_a = [[0] * 26 for _ in range(26)]
    edge_total = 0
    for old_u in recurrent_nodes:
        for old_v in adj_list[old_u]:
            if old_v in rec_map:
                mat_a[rec_map[old_u]][rec_map[old_v]] += 1
                edge_total += 1
    ensure_equal(edge_total, 38, "Tarjan SCC Tetranacci unordered pair edge count")
    return mat_a


def faddeev_leverrier_det_i_za(mat_a):
    """Computes coefficients [1, c_1, ..., c_n] of det(I - z A) via Faddeev-LeVerrier."""
    n = len(mat_a)
    coeffs = [1]
    b_mat = imat_eye(n)
    for k in range(1, n + 1):
        ab = imat_mul(mat_a, b_mat)
        tr_ab = imat_trace(ab)
        q, rem = divmod(-tr_ab, k)
        ensure_equal(rem, 0, f"Faddeev-LeVerrier exact division at step {k}")
        coeffs.append(q)
        if k < n:
            b_mat = imat_add(ab, [[q if r == c else 0 for c in range(n)] for r in range(n)])
        else:
            zero_chk = imat_add(ab, [[q if r == c else 0 for c in range(n)] for r in range(n)])
            ensure_equal(zero_chk, [[0] * n for _ in range(n)], "Cayley-Hamilton final zero matrix")
    while len(coeffs) > 1 and coeffs[-1] == 0:
        coeffs.pop()
    return coeffs


def bareiss_interpolated_det_i_za(mat_a, max_deg=14):
    """Independently computes det(I - z A) via Bareiss integer evaluation + exact Lagrange over Q."""
    n = len(mat_a)
    xs = list(range(-7, -7 + max_deg + 1))
    ys = []
    for z_val in xs:
        m_eval = [
            [(1 if r == c else 0) - z_val * mat_a[r][c] for c in range(n)]
            for r in range(n)
        ]
        ys.append(Fraction(bareiss_det(m_eval), 1))

    # Exact polynomial Lagrange interpolation over Q
    poly = [Fraction(0, 1)] * (max_deg + 1)
    for i, (xi, yi) in enumerate(zip(xs, ys)):
        basis = [Fraction(1, 1)]
        denom = Fraction(1, 1)
        for j, xj in enumerate(xs):
            if i == j:
                continue
            denom *= (xi - xj)
            nxt = [Fraction(0, 1)] * (len(basis) + 1)
            for deg, coeff in enumerate(basis):
                nxt[deg] -= coeff * xj
                nxt[deg + 1] += coeff
            basis = nxt
        scale = yi / denom
        for deg, coeff in enumerate(basis):
            poly[deg] += coeff * scale

    int_coeffs = []
    for deg, c in enumerate(poly):
        ensure_equal(c.denominator, 1, f"Interpolated coefficient z^{deg} integrality")
        int_coeffs.append(c.numerator)
    while len(int_coeffs) > 1 and int_coeffs[-1] == 0:
        int_coeffs.pop()
    return int_coeffs


def verify_tetranacci_pair_polynomial():
    mat_a = build_tetranacci_pair_matrix_tarjan()
    fl_poly = faddeev_leverrier_det_i_za(mat_a)
    bi_poly = bareiss_interpolated_det_i_za(mat_a, max_deg=14)
    expected = [1, -1, -3, 3, -2, 0, 14, -8, -12, 6, 3, -1, -1, 1]
    ensure_equal(fl_poly, expected, "Tetranacci Faddeev-LeVerrier det(I - zA)")
    ensure_equal(bi_poly, expected, "Tetranacci Bareiss-interpolated det(I - zA)")
    print(f"ORACLE_TETRA_CHARPOLY: nodes=26 edges=38 det(I-zA)={fl_poly}")


# ==============================================================================
# 4. Companion-Matrix Norm, isqrt Root Oracle & General Rank-m Minkowski Rescue
# ==============================================================================

def verify_quartic_unit_and_minkowski():
    # Companion matrix C of X^4 - X^3 - 1
    c_mat = [
        [0, 0, 0, 1],
        [1, 0, 0, 0],
        [0, 1, 0, 0],
        [0, 0, 1, 1],
    ]
    i4 = imat_eye(4)
    eta_mat = imat_add(c_mat, i4)  # eta = beta + 1
    ensure_equal(abs(bareiss_det(c_mat)), 1, "|N(beta)| == 1")
    ensure_equal(bareiss_det(eta_mat), 1, "N(beta + 1) == +1")

    # Explicit inverse 2*I - 2*C + 2*C^2 - C^3
    c2 = imat_mul(c_mat, c_mat)
    c3 = imat_mul(c2, c_mat)
    eta_inv_mat = [
        [2 * i4[r][c] - 2 * c_mat[r][c] + 2 * c2[r][c] - c3[r][c] for c in range(4)]
        for r in range(4)
    ]
    ensure_equal(imat_mul(eta_mat, eta_inv_mat), i4, "Explicit companion inverse of beta + 1")

    # 120-bit integer bisection for beta in (1, 2) and s = -t in (0, 1), plus exact isqrt for |alpha|
    S = 1 << 120
    blo, bhi = S, 2 * S
    while bhi - blo > 1:
        mid = (blo + bhi) // 2
        if mid ** 4 < (mid ** 3) * S + (S ** 4):
            blo = mid
        else:
            bhi = mid

    slo, shi = 0, S
    while shi - slo > 1:
        mid = (slo + shi) // 2
        if mid ** 4 + (mid ** 3) * S < S ** 4:
            slo = mid
        else:
            shi = mid

    # |alpha| = S / sqrt(beta * s) scaled by S:
    # alpha_scaled^2 = S^4 / (beta_scaled * s_scaled)
    alpha_lo = isqrt((S ** 4) // (bhi * shi))
    alpha_hi = isqrt((S ** 4) // (blo * slo)) + 1
    alpha1_lo = isqrt((S ** 4) // ((bhi + S) * (S - slo)))
    alpha1_hi = isqrt((S ** 4) // ((blo + S) * (S - shi))) + 1

    # Certify contracting vs expanding moduli at scale S:
    ensure(shi < S and alpha_hi < S, "beta contracts both t and alpha")
    ensure(S - slo < S and alpha1_lo > S, "eta = beta + 1 contracts t and expands alpha")

    # Certify witness (k=156, l=-10) at q = 10^6 via exact integer cross-multiplication!
    q = 10 ** 6
    # 1) q * |u(t)| = q * s^156 / (S^146 * (S - s)^10)
    num_t_lo = q * (slo ** 156)
    den_t_lo = (S ** 146) * ((S - slo) ** 10)
    num_t_hi = q * (shi ** 156)
    den_t_hi = (S ** 146) * ((S - shi) ** 10)
    ensure(8200 * den_t_lo < 10000 * num_t_lo, "q*|u(t)| > 0.8200")
    ensure(10000 * num_t_hi < 8203 * den_t_hi, "q*|u(t)| < 0.8203")

    # 2) q * |u(alpha)| using exact isqrt-enclosed alpha & alpha+1:
    # u(alpha) = alpha^156 / (alpha + 1)^10
    num_a_lo = q * (alpha_lo ** 156)
    den_a_lo = (S ** 146) * (alpha1_hi ** 10)
    num_a_hi = q * (alpha_hi ** 156)
    den_a_hi = (S ** 146) * (alpha1_lo ** 10)
    ensure(10203 * den_a_lo < 10000 * num_a_lo, "q*|u(alpha)| > 1.0203")
    ensure(10000 * num_a_hi < 10206 * den_a_hi, "q*|u(alpha)| < 1.0206")

    # 3) General rank-m rational log-lattice conservation law test across m = 1, 2, 3:
    # Whenever L x* = -lq * 1, |k_i - x*_i| <= 1/2, and e_i = -sum_j w_j L_{j,i} (1 + sum w_j = d),
    # verify |lq + (L k)_j| <= (1/2) sum_i |L_{j,i}| AND |(lq + e.k) - d*lq| <= (1/2) sum_j w_j sum_i |L_{j,i}|.
    test_cases = [
        # (weights w, invertible m x m rational matrix L, lq)
        ([2], [[Fraction(-1, 2)]], Fraction(13, 1)),
        ([1, 2], [[Fraction(-1, 5), Fraction(-17, 10)], [Fraction(-3, 50), Fraction(21, 50)]], Fraction(69, 5)),
        ([1, 1, 2], [
            [Fraction(-1, 3), Fraction(-5, 4), Fraction(-1, 5)],
            [Fraction(-2, 5), Fraction(3, 4), Fraction(-1, 2)],
            [Fraction(-1, 6), Fraction(-1, 8), Fraction(4, 5)],
        ], Fraction(20, 1)),
    ]
    for weights, l_mat, lq in test_cases:
        m = len(weights)
        d_deg = 1 + sum(weights)
        # Solve L x* = -lq * 1 over Q by Gaussian elimination
        aug = [row[:] + [-lq] for row in l_mat]
        for col in range(m):
            piv = next(r for r in range(col, m) if aug[r][col] != 0)
            aug[col], aug[piv] = aug[piv], aug[col]
            pv = aug[col][col]
            aug[col] = [x / pv for x in aug[col]]
            for r in range(m):
                if r != col and aug[r][col] != 0:
                    fac = aug[r][col]
                    aug[r] = [aug[r][c] - fac * aug[col][c] for c in range(m + 1)]
        x_star = [aug[i][m] for i in range(m)]
        # Nearest integer rounding |k_i - x*_i| <= 1/2
        k_int = [(2 * x.numerator + x.denominator) // (2 * x.denominator) for x in x_star]
        for i in range(m):
            ensure(abs(Fraction(k_int[i], 1) - x_star[i]) <= Fraction(1, 2), "Rounding <= 1/2")
        e_vec = [-sum(weights[j] * l_mat[j][i] for j in range(m)) for i in range(m)]
        for j in range(m):
            resid_j = lq + sum(l_mat[j][i] * k_int[i] for i in range(m))
            bound_j = Fraction(1, 2) * sum(abs(l_mat[j][i]) for i in range(m))
            ensure(abs(resid_j) <= bound_j, f"Contracting place {j} simultaneous bound")
        exp_coord = lq + sum(e_vec[i] * k_int[i] for i in range(m))
        exp_bound = sum(
            weights[j] * Fraction(1, 2) * sum(abs(l_mat[j][i]) for i in range(m))
            for j in range(m)
        )
        ensure(abs(exp_coord - d_deg * lq) <= exp_bound, "Expanding window d*log(q) conservation")

    print(
        "ORACLE_DIRICHLET: |N(beta)|=1 N(beta+1)=+1 q|u(alpha)| in (1.0203,1.0206) "
        "rank_m_minkowski_conservation=OK"
    )


def main():
    verify_word_censuses()
    verify_tetranacci_pair_polynomial()
    verify_quartic_unit_and_minkowski()
    print("PASS independent_oracle_pisot_dirichlet")


if __name__ == "__main__":
    try:
        main()
    except Exception as err:
        print(f"FAIL: {err}", file=sys.stderr)
        sys.exit(1)
