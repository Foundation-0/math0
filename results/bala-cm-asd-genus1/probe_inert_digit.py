"""Exact probe of the supersingular floor(5r/2)-2 staircase and higher Tate-twist tower.

Standard library only, deterministic, zero bare asserts.
"""
from array import array
from fractions import Fraction
from math import comb


def require(ok, evidence):
    if not ok:
        raise ArithmeticError(evidence)


def vp(x, p, cap):
    if x == 0:
        return cap
    c = 0
    while x % p == 0:
        x //= p
        c += 1
    return c if c < cap else cap


def a_p(p, s):
    # Good-reduction trace for E_3: y^2 = x^3 + 1 (s=3,6) and E_4: y^2 = x^3 - x (s=4).
    rhs_const = 1 if s in (3, 6) else 0
    rhs_lin = 0 if s in (3, 6) else -1
    pts = 0
    for x in range(p):
        val = (x * x * x + rhs_lin * x + rhs_const) % p
        if val == 0:
            pts += 1
        elif pow(val, (p - 1) // 2, p) == 1:
            pts += 2
    return p - pts


def eval_v_exact_int(N, m, s):
    """Independent zero-shared-code exact integer evaluation for small N."""
    M = m * N
    total = 0
    for k in range(N + 1):
        t = s * k
        if M >= 0:
            bn = comb(M + t, t)
        else:
            L = -M
            if t > L - 1:
                bn = 0
            else:
                bn = (-1 if (t & 1) else 1) * comb(L - 1, t)
        total += comb(N, k) * ((-4) ** (N - k)) * comb(2 * k, k) * bn
    return total


class ModFactTable:
    """Reusable p-free factorial and inverse-factorial table modulo p^mod_exp."""

    def __init__(self, p, mod_exp, top):
        self.p = p
        self.mod_exp = mod_exp
        self.q = p ** mod_exp
        self.top = top
        self.p_pows = [p ** i for i in range(mod_exp)]
        fact = [1] * (top + 1)
        ordp = array("I", [0]) * (top + 1)
        q = self.q
        u = 1
        e = 0
        for j in range(1, top + 1):
            x = j
            while x % p == 0:
                x //= p
                e += 1
            u = (u * x) % q
            fact[j] = u
            ordp[j] = e
        rev = [1] * (top + 1)
        u = pow(u, -1, q)
        for j in range(top, 0, -1):
            rev[j] = u
            x = j
            while x % p == 0:
                x //= p
            u = (u * x) % q
        require(u == 1, ("inverse_table", p, mod_exp, top))
        self.fact = fact
        self.ordp = ordp
        self.rev = rev

    def eval_v(self, N, m, s):
        M = m * N
        top_needed = max(2 * N, s * N + M if M >= 0 else -M - 1)
        require(top_needed <= self.top, ("table_too_small", top_needed, self.top))
        q = self.q
        fact = self.fact
        ordp = self.ordp
        rev = self.rev
        p_pows = self.p_pows
        mod_exp = self.mod_exp
        oN = ordp[N]
        fN = fact[N]
        res = 0
        neg_m = M < 0
        for k in range(N + 1):
            res = (-4 * res) % q
            t = s * k
            a = M + t if not neg_m else -M - 1
            if t > a:
                continue
            v = oN + ordp[2 * k] + ordp[a] - 3 * ordp[k] - ordp[N - k] - ordp[t] - ordp[a - t]
            require(v >= 0, ("neg_val", N, k, v))
            if v < mod_exp:
                z = (fN * fact[2 * k] % q) * (fact[a] * rev[N - k] % q) % q
                rk = rev[k]
                rk3 = (rk * rk % q) * rk % q
                z = (z * rk3 % q) * (rev[t] * rev[a - t] % q) % q
                z = (z * p_pows[v]) % q
                if neg_m and (t & 1):
                    res = (res - z) % q
                else:
                    res = (res + z) % q
        return res


def apply_Q(seq, p, a, twist, q):
    out = [0] * len(seq)
    c1 = (p ** twist) * a
    c2 = p ** (2 * twist + 1)
    for r in range(2, len(seq)):
        out[r] = (seq[r] - c1 * seq[r - 1] + c2 * seq[r - 2]) % q
    return out


def apply_lin(seq, p, k, q):
    out = [0] * len(seq)
    pk = p ** k
    for r in range(1, len(seq)):
        out[r] = (seq[r] - pk * seq[r - 1]) % q
    return out


def compute_deltas(tbl, m, s, n, max_r):
    p = tbl.p
    q = tbl.q
    vs = [tbl.eval_v(n * (p ** r), m, s) for r in range(max_r + 1)]
    return [0] + [(vs[r] - vs[r - 1]) % q for r in range(1, max_r + 1)]


def residue_frac(x, q):
    return x.numerator * pow(x.denominator, -1, q) % q


def theta_series(p, s, depth, limit):
    q = p ** depth
    u = 4 ** (p - 1) - 1
    h0 = sum(Fraction((-u) ** i, i * p) for i in range(1, 2 * depth + 10))
    h = residue_frac(h0, q)
    w = [1]
    out = [0]
    for i in range(limit):
        if i and i % s == 0:
            k = i // s
            w.append(w[-1] * Fraction(2 * k - 1, 2 * k))
            h += residue_frac((w[k] - (w[k // p] if k % p == 0 else 0)) / k, q)
        out.append(h % q)
    return out


def paired_linear(N, L, s, q, weights):
    yw = weights[: L + 1]
    for j in range(1, L // s + 1):
        b = -comb(2 * j, j) // (2 * j - 1) * pow(4, -j, q) % q
        for h in range(s * j, L + 1):
            yw[h] = (yw[h] + b * weights[h - s * j]) % q
    g = [((-1) ** i) * comb(L, i) % q for i in range(L + 1)]
    total = 0
    for k in range(min(N - 1, L // s) + 1):
        factor = -4 * comb(N - 1, k) * ((-4) ** (N - 1 - k)) * comb(2 * k, k)
        total += factor * sum(g[i] * yw[i - s * k] for i in range(s * k, L + 1))
    return total % q


def build_tables(case_list, mod_exp):
    needed = {}
    for p, s, m, n, maxr in case_list:
        N = n * (p ** maxr)
        M = m * N
        top = max(2 * N, s * N + M if M >= 0 else -M - 1)
        needed[p] = max(needed.get(p, 0), top)
    return {p: ModFactTable(p, mod_exp, top) for p, top in needed.items()}


def main():
    # 0. Zero-shared-code exact integer parity checks
    t5_16 = ModFactTable(5, 16, 400)
    t7_16 = ModFactTable(7, 16, 400)
    exact_checks = 0
    for tbl, s, m, n, r in [
        (t5_16, 3, 1, 1, 2),
        (t5_16, 3, -1, 1, 2),
        (t5_16, 3, -2, 3, 1),
        (t7_16, 4, 1, 1, 2),
        (t7_16, 4, -1, 2, 1),
        (t5_16, 6, 1, 1, 2),
        (t5_16, 2, 1, 1, 2),
    ]:
        N = n * (tbl.p ** r)
        v_mod = tbl.eval_v(N, m, s)
        v_int = eval_v_exact_int(N, m, s) % tbl.q
        require(v_mod == v_int, ("exact_parity", tbl.p, s, m, n, r, v_mod, v_int))
        exact_checks += 1
    print(f"Check 0 (exact-int parity): {exact_checks} PASS")

    # 1. Deep r <= 8 staircase + higher Tate-twist tower at p=5, s in {3, 4} and s=2
    t5_deep = ModFactTable(5, 32, 5 * (5 ** 8))
    for s, a, exp_q1 in [(3, 0, [3, 5, 8, 10, 13, 15, 18]), (4, -2, [3, 5, 7, 9, 11, 13, 15])]:
        require(a_p(5, s) == a, ("trace_mismatch", 5, s))
        D = compute_deltas(t5_deep, 1, s, 1, 8)
        Q1 = apply_Q(D, 5, a, 1, t5_deep.q)
        Q21 = apply_Q(Q1, 5, a, 2, t5_deep.q)
        Q321 = apply_Q(Q21, 5, a, 3, t5_deep.q)
        L3Q321 = apply_lin(Q321, 5, 3, t5_deep.q)
        v_q1 = [vp(Q1[r], 5, 32) for r in range(2, 9)]
        v_q21 = [vp(Q21[r], 5, 32) for r in range(4, 9)]
        v_l3 = [vp(L3Q321[r], 5, 32) for r in range(7, 9)]
        require(v_q1 == exp_q1, ("deep_q1", s, v_q1, exp_q1))
        require(v_q21 == [3 * r - 4 for r in range(4, 9)], ("deep_q21", s, v_q21))
        require(v_l3[0] >= 18 and v_l3[1] >= 22, ("deep_l3q321", s, v_l3))
        print(f"Check 1 (p=5 s={s} a={a:2d} r<=8): Q1={v_q1} Q2Q1={v_q21} (1-5^3L)Q3Q2Q1={v_l3} PASS")

    D_s2 = compute_deltas(t5_deep, 1, 2, 1, 6)
    L3_s2 = apply_lin(D_s2, 5, 3, t5_deep.q)
    v_s2 = [vp(D_s2[r], 5, 32) for r in range(1, 7)]
    v_l3s2 = [vp(L3_s2[r], 5, 32) for r in range(2, 7)]
    require(v_s2 == [3 * r for r in range(1, 7)], ("s2_base", v_s2))
    require(v_l3s2 == [4 * r - 1 for r in range(2, 7)], ("s2_l3", v_l3s2))
    print(f"Check 1b (genus-0 p=5 s=2 m=1): D={v_s2} (1-5^3L)D={v_l3s2} PASS")

    # 2. Multi-prime inert sweep: s=3 (p=5,11,17,23), s=4 (p=7,11,19,23), s=6 (p=5,11,17)
    inert_cases = []
    for m in (-5, -2, -1, 0, 1, 2, 5):
        for n in (1, 2, 3, 4, 5, 6, 7):
            inert_cases.append((5, 3, m, n, 5))
    for m in (-7, -2, -1, 0, 1, 2, 7):
        for n in (1, 2, 3, 4, 7):
            inert_cases.append((7, 4, m, n, 4 if n >= 3 else 5))
    for p, s, maxr in [
        (11, 3, 5), (17, 3, 4), (23, 3, 4),
        (11, 4, 5), (19, 4, 4), (23, 4, 4),
        (5, 6, 6), (11, 6, 5), (17, 6, 4),
    ]:
        for m in (-1, 1, 2):
            if p >= 17 and m == 2:
                continue
            inert_cases.append((p, s, m, 1, maxr))
        if p <= 11:
            inert_cases.append((p, s, 1, 2, min(maxr, 5 if p == 5 else 4)))

    # 3. Ordinary prime Q2Q1 >= 3r-4 sweep (including p=m=13, n=5)
    ord_cases = []
    for p, s, maxr in [(7, 3, 5), (13, 3, 4), (5, 4, 6), (13, 4, 4)]:
        for m in (-1, 1, 2, p):
            for n in (1, 2, 5):
                if p == 13 and n == 5 and m not in (1, p):
                    continue
                if p == 7 and n == 5 and m == 7:
                    ord_cases.append((p, s, m, n, 4))
                else:
                    ord_cases.append((p, s, m, n, 4 if (p == 13 and n == 5) else maxr))

    tables = build_tables(inert_cases + ord_cases, 24)

    ss_q1_checks = 0
    ss_q21_checks = 0
    ss_min_ex_q1 = {}
    ss_min_ex_q21 = {}
    for p, s, m, n, maxr in inert_cases:
        require(a_p(p, s) == 0, ("not_inert", p, s))
        tbl = tables[p]
        D = compute_deltas(tbl, m, s, n, maxr)
        Q1 = apply_Q(D, p, 0, 1, tbl.q)
        Q21 = apply_Q(Q1, p, 0, 2, tbl.q)
        for r in range(2, maxr + 1):
            v = vp(Q1[r], p, 24)
            bound = (5 * r) // 2 - 2
            require(v >= bound, ("inert_q1_drop", p, s, m, n, r, v, bound))
            ss_min_ex_q1[r] = min(ss_min_ex_q1.get(r, 99), v - bound)
            ss_q1_checks += 1
        for r in range(4, maxr + 1):
            v = vp(Q21[r], p, 24)
            bound = 3 * r - 4
            require(v >= bound, ("inert_q21_drop", p, s, m, n, r, v, bound))
            ss_min_ex_q21[r] = min(ss_min_ex_q21.get(r, 99), v - bound)
            ss_q21_checks += 1
    print(
        f"Check 2 (inert sweep): Q1>=floor(5r/2)-2 ({ss_q1_checks} checks, min_ex={ss_min_ex_q1}), "
        f"Q2Q1>=3r-4 ({ss_q21_checks} checks, min_ex={ss_min_ex_q21}) PASS"
    )

    ord_q21_checks = 0
    ord_min_ex = {}
    for p, s, m, n, maxr in ord_cases:
        a = a_p(p, s)
        require(a != 0, ("not_ord", p, s))
        tbl = tables[p]
        D = compute_deltas(tbl, m, s, n, maxr)
        Q1 = apply_Q(D, p, a, 1, tbl.q)
        Q21 = apply_Q(Q1, p, a, 2, tbl.q)
        for r in range(4, maxr + 1):
            v = vp(Q21[r], p, 24)
            bound = 3 * r - 4
            require(v >= bound, ("ord_q21_drop", p, s, m, n, r, v, bound))
            ord_min_ex[r] = min(ord_min_ex.get(r, 99), v - bound)
            ord_q21_checks += 1
    print(f"Check 3 (ordinary sweep): Q2Q1>=3r-4 ({ord_q21_checks} checks, min_ex={ord_min_ex}) PASS")

    # 4. Linearized e_r = T_r(P*theta) vs full d_r cancellation witness at p=5, s=3, m in {-1, -2}, r=4
    depth = 10
    q = 5 ** depth
    t = theta_series(5, 3, depth, 2 * (5 ** 4) + 5)
    for m, exp_qd, exp_qe, exp_qde in [(-1, 5, 3, 3), (-2, 4, 3, 3)]:
        Lmult = -m
        ds = {}
        es = {}
        for r in (2, 4):
            N = 5 ** r
            L = Lmult * N
            delta = eval_v_exact_int(N, m, 3) - eval_v_exact_int(N // 5, m, 3)
            ds[r] = residue_frac(Fraction(delta, N), q)
            es[r] = paired_linear(N, L, 3, q, t)
        qd4 = (ds[4] + 5 * ds[2]) % q
        qe4 = (es[4] + 5 * es[2]) % q
        qde4 = (qd4 - qe4) % q
        v_qd, v_qe, v_qde = vp(qd4, 5, depth), vp(qe4, 5, depth), vp(qde4, 5, depth)
        require((v_qd, v_qe, v_qde) == (exp_qd, exp_qe, exp_qde), ("cancel_witness", m, v_qd, v_qe, v_qde))
        print(
            f"Check 4 (p=5 s=3 m={m} r=4 cancellation): "
            f"vp(Q0 d4)={v_qd} vs vp(Q0 e4)={v_qe}, vp(Q0(d4-e4))={v_qde} PASS"
        )

    print("ALL PROBE CHECKS PASS")


if __name__ == "__main__":
    main()
