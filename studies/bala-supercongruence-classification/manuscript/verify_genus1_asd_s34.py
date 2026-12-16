"""Exact-Z/Q verification of genus-0/1/2 Bala ASD congruences, CM eta-quotient
newforms, Jacobsthal genus collapse, general binom(dk,k) falsification, and the
4 Ramanujan-Sato elliptic families.

Zero external dependencies; zero bare asserts; 3x -I parity clean.
"""

from collections import Counter
import csv
from fractions import Fraction as Q
from math import comb
import os


def check(condition, evidence):
    if not condition:
        raise ArithmeticError(str(evidence))


def vp(n, p):
    if n == 0:
        return 999
    n = abs(n)
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def choose_int(a, b):
    if b < 0:
        return 0
    if a >= 0:
        return comb(a, b)
    return ((-1) ** b) * comb(b - a - 1, b)


def binom_mod_pk(a, b, p, mod_exp):
    """Exact modular binomial C(a, b) mod p^mod_exp for integer a, b >= 0."""
    if b < 0:
        return 0
    sign = 1
    if a < 0:
        if b & 1:
            sign = -1
        a = b - a - 1
    if b > a:
        return 0
    if b > a - b:
        b = a - b
    mod = p ** mod_exp
    num = 1
    den = 1
    e = 0
    for i in range(1, b + 1):
        x = a - b + i
        while x % p == 0:
            x //= p
            e += 1
        y = i
        while y % p == 0:
            y //= p
            e -= 1
        num = (num * (x % mod)) % mod
        den = (den * (y % mod)) % mod
    if e >= mod_exp:
        return 0
    val = (num * pow(den, -1, mod) * pow(p, e, mod)) % mod
    if sign < 0:
        val = (-val) % mod
    return val


def bala_v_mod(N, m, s, p, mod_exp, c=-4):
    """Compute v_{m,s}(N; c) mod p^mod_exp via exact p-adic incremental binomials.

    Maintains unit part and p-adic valuation of C(N, k), C(2k, k), and
    C(mN + sk, sk) incrementally in O(N) arithmetic steps mod p^mod_exp.
    """
    mod = p ** mod_exp
    c_mod = c % mod
    # Precompute powers of c_mod? Better: accumulate directly from k=0..N.
    # Use direct incremental ratios for C(N, k) and C(2k, k), and C(mN+sk, sk).
    # For negative mN + sk, shift sign cleanly.
    total = 0
    # C(N, k) = u1 * p^e1
    u1, e1 = 1, 0
    # C(2k, k) = u2 * p^e2
    u2, e2 = 1, 0
    # C(mN + sk, sk) = sign3 * u3 * p^e3
    # Actually C(mN + sk, sk) = prod_{j=1}^{sk} (mN + j) / j
    u3, e3, sgn3 = 1, 0, 1
    base_mN = m * N
    # Precompute c_pow[N - k] via backward array or pow
    c_pows = [1] * (N + 1)
    for idx in range(1, N + 1):
        c_pows[idx] = (c_pows[idx - 1] * c_mod) % mod

    def strip_p(x):
        if x == 0:
            return 0, 10**9
        neg = x < 0
        if neg:
            x = -x
        ev = 0
        while x % p == 0:
            x //= p
            ev += 1
        return (-x if neg else x), ev

    zero_count3 = 0
    for k in range(N + 1):
        if zero_count3 == 0:
            etot = e1 + e2 + e3
            if etot < mod_exp:
                term = (u1 * u2) % mod
                term = (term * u3) % mod
                if sgn3 < 0:
                    term = (-term) % mod
                term = (term * c_pows[N - k]) % mod
                if etot > 0:
                    term = (term * (p ** etot)) % mod
                total = (total + term) % mod
        if k == N:
            break
        # Update C(N, k) -> C(N, k+1): * (N - k) / (k + 1)
        nx, ex = strip_p(N - k)
        ny, ey = strip_p(k + 1)
        e1 += ex - ey
        u1 = (u1 * (nx % mod) * pow(ny % mod, -1, mod)) % mod
        # Update C(2k, k) -> C(2k+2, k+1): * 2*(2k+1) / (k+1)
        nx, ex = strip_p(2 * (2 * k + 1))
        e2 += ex - ey
        u2 = (u2 * (nx % mod) * pow(ny % mod, -1, mod)) % mod
        # Update C(mN + sk, sk) -> C(mN + s(k+1), s(k+1)):
        # multiply by (mN + sk + j) / (sk + j) for j = 1..s
        for j in range(1, s + 1):
            num_j = base_mN + s * k + j
            den_j = s * k + j
            if num_j == 0:
                zero_count3 += 1
            else:
                if num_j < 0:
                    sgn3 = -sgn3
                    num_j = -num_j
                nx, ex = strip_p(num_j)
                e3 += ex
                u3 = (u3 * (nx % mod)) % mod
            ny, ey = strip_p(den_j)
            e3 -= ey
            u3 = (u3 * pow(ny % mod, -1, mod)) % mod
    return total


def bala_v_exact(N, m, s, c=-4):
    return sum(
        (c ** (N - k)) * comb(N, k) * comb(2 * k, k) * choose_int(m * N + s * k, s * k)
        for k in range(N + 1)
    )


def ap_elliptic(p, a4, a6):
    """Exact Frobenius trace a_p = p + 1 - #E(F_p) for y^2 = x^3 + a4*x + a6."""
    sq = {}
    for y in range(p):
        r = (y * y) % p
        sq[r] = sq.get(r, 0) + 1
    pts = 1 + sum(sq.get((x * x * x + a4 * x + a6) % p, 0) for x in range(p))
    return p + 1 - pts


def eta_quotient_coeffs(spec, N):
    """Exact q-expansion of prod_i eta(d_i * tau)^{e_i} up to q^N."""
    shift_num = sum(d * e for d, e in spec)
    check(shift_num % 24 == 0, ("eta shift not integral", spec))
    shift = shift_num // 24
    res = [0] * (N + 1)
    res[0] = 1
    for d, e in spec:
        check(e > 0, ("only positive eta exponents supported", spec))
        for n in range(1, N // d + 1):
            step = d * n
            for _ in range(e):
                for k in range(N, step - 1, -1):
                    res[k] -= res[k - step]
    out = [0] * (N + 1)
    for k in range(N + 1 - shift):
        out[k + shift] = res[k]
    return out


def part1_audit_bala_csv():
    csv_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "verification", "bala.1.csv")
    counts = Counter()
    extra_passing = []
    with open(csv_path, newline="", encoding="utf-8") as f:
        for row in csv.DictReader(f):
            s = int(row["s"])
            p = int(row["p"])
            m = int(row["m"])
            n = int(row["n"])
            r = int(row["r"])
            raw_v = row["vp"]
            v = 999 if raw_v == "inf" else int(raw_v)
            if v >= 3 * r:
                counts[(s, n, r)] += 1
                if s >= 3 and m != 0:
                    extra_passing.append((s, p, m, n, r, v))
    # Verify exact 9/81 baseline for s>=3 at (n=1,r=1) comes from m=0 (9 primes)
    check(counts[(1, 1, 1)] == 81 and counts[(2, 1, 1)] == 81, counts)
    check(counts[(3, 1, 1)] == 9, ("s=3 n=1 r=1", counts[(3, 1, 1)]))
    check(counts[(4, 1, 1)] == 10, ("s=4 n=1 r=1", counts[(4, 1, 1)]))
    check(counts[(5, 1, 1)] == 10, ("s=5 n=1 r=1", counts[(5, 1, 1)]))
    # Verify exact s=4, p=7 harmonic cancellation: -binom(4,2)/(2*16) - binom(6,3)/(3*64) = -7/24
    h7 = -Q(comb(4, 2), 2 * (4**2)) - Q(comb(6, 3), 3 * (4**3))
    check(h7 == Q(-7, 24), ("s=4 p=7 harmonic sum", h7))
    print(
        f"[1] bala.1.csv audit PASS: (n=1,r=1) pass counts s=1..6 -> "
        f"{[counts[(s, 1, 1)] for s in range(1, 7)]}; "
        f"non-(m=0) extras={len(extra_passing)}; s=4,p=7 harmonic={h7} == 0 mod 7"
    )


def part2_cm_curves_and_eta():
    primes = (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43)
    fE3 = eta_quotient_coeffs([(6, 4)], 45)
    fE4 = eta_quotient_coeffs([(4, 2), (8, 2)], 45)
    ap3 = {}
    ap4 = {}
    for p in primes:
        a3 = ap_elliptic(p, 0, 1)
        a4 = ap_elliptic(p, -1, 0)
        check(fE3[p] == a3, ("eta(6tau)^4 mismatch", p, fE3[p], a3))
        check(fE4[p] == a4, ("eta(4tau)^2 eta(8tau)^2 mismatch", p, fE4[p], a4))
        # Check exact mod-p binomial threshold formula 4^(-(p-1)/s) * C(2(p-1)/s, (p-1)/s)
        if (p - 1) % 3 == 0:
            k3 = (p - 1) // 3
            rhs3 = (comb(2 * k3, k3) * pow(4, -k3, p)) % p
            check(a3 % p == rhs3, ("E3 mod-p binom mismatch", p, a3, rhs3))
        else:
            check(a3 == 0, ("E3 supersingular mismatch", p, a3))
        if (p - 1) % 4 == 0:
            k4 = (p - 1) // 4
            rhs4 = (comb(2 * k4, k4) * pow(4, -k4, p)) % p
            check(a4 % p == rhs4, ("E4 mod-p binom mismatch", p, a4, rhs4))
        else:
            check(a4 == 0, ("E4 supersingular mismatch", p, a4))
        # Verify central-binomial Fermat-quotient identity sum_{k=1}^{(p-1)/2} C(2k,k)/(k*4^k) == q_p(4) (mod p)
        cb_sum = sum(
            comb(2 * k, k) * pow(k * pow(4, k, p), -1, p)
            for k in range(1, (p - 1) // 2 + 1)
        ) % p
        q4 = ((pow(4, p - 1, p * p) - 1) // p) % p
        check(cb_sum == q4, ("central-binomial Fermat quotient mismatch", p, cb_sum, q4))
        ap3[p] = a3
        ap4[p] = a4
    print(
        f"[2] CM curves & eta-quotients PASS (all 12 primes 5<=p<=43): "
        f"a_p(E_3)=[q^p]eta(6t)^4, a_p(E_4)=[q^p]eta(4t)^2 eta(8t)^2, "
        f"mod-p carry-threshold binom & q_p(4) identities exact"
    )
    return ap3, ap4


def part3_genus1_asd_s34(ap3, ap4):
    # Cross-check incremental modular oracle against direct exact sum on small cases first!
    for p in (5, 7):
        for s in (3, 4):
            for m in (-1, 1, 2):
                ex = bala_v_exact(p, m, s)
                md = bala_v_mod(p, m, s, p, 8)
                check(ex % (p**8) == md, ("oracle mismatch", p, m, s))

    # Test 3-term ASD: Delta_r - p*a_p(E_s)*Delta_{r-1} + p^3*Delta_{r-2} == 0 mod p^(2r-1)
    # across p in {5,7,11,13,17,19,23}, r in {2,3}, m in {1,2,-1}, n=1 (and r=4 for p in {5,7})
    primes_all = (5, 7, 11, 13, 17, 19, 23)
    checked_triples = 0
    ord_min_slack = 999
    ss_min_slack = 999
    for s, ap_map in ((3, ap3), (4, ap4)):
        for p in primes_all:
            rmax = 4 if p in (5, 7) else 3
            mod_exp = 2 * rmax + 2
            mod = p ** mod_exp
            ap = ap_map[p]
            ms = (1, 2, -1) if p <= 13 else (1, -1)
            ns = (1, 2) if p in (5, 7) else (1,)
            for m in ms:
                for n in ns:
                    if p in (5, 7) and n == 2 and rmax == 4:
                        rmax_cur = 3
                    else:
                        rmax_cur = rmax
                    vals = [bala_v_mod(n * (p**r), m, s, p, mod_exp) for r in range(rmax_cur + 1)]
                    deltas = [0] + [(vals[r] - vals[r - 1]) % mod for r in range(1, rmax_cur + 1)]
                    for r in range(2, rmax_cur + 1):
                        asd = (deltas[r] - p * ap * deltas[r - 1] + (p**3) * deltas[r - 2]) % mod
                        v_asd = vp(asd, p)
                        target = 2 * r - 1
                        check(v_asd >= target, ("ASD failed", s, p, m, n, r, v_asd, target))
                        checked_triples += 1
                        if ap != 0:
                            ord_min_slack = min(ord_min_slack, v_asd - target)
                        else:
                            ss_min_slack = min(ss_min_slack, v_asd - target)

    # Negative controls (Law 3):
    # (a) 2-term ratio v_{1,3}(np)/v_{1,3}(n) mod 25 varies with n at p=5
    ratios = []
    for n in (1, 2, 3, 4):
        v1 = bala_v_exact(n, 1, 3)
        vp1 = bala_v_exact(n * 5, 1, 3)
        ratios.append((vp1 * pow(v1, -1, 25)) % 25)
    check(ratios == [16, 11, 16, 11], ("2-term ratio control", ratios))

    # (b) Mod-p lift control: a_7 = +3 (== -4 mod 7) FAILS at s=3, p=7, m=1, n=1, r=3,4
    mod_e = 10
    mod7 = 7**mod_e
    v7 = [bala_v_mod(7**r, 1, 3, 7, mod_e) for r in range(5)]
    d7 = [0] + [(v7[r] - v7[r - 1]) % mod7 for r in range(1, 5)]
    vp_true = [vp((d7[r] - 7 * (-4) * d7[r - 1] + 343 * d7[r - 2]) % mod7, 7) for r in (2, 3, 4)]
    vp_fake = [vp((d7[r] - 7 * (+3) * d7[r - 1] + 343 * d7[r - 2]) % mod7, 7) for r in (2, 3, 4)]
    check(vp_true == [4, 5, 7], ("true a_7=-4 valuations", vp_true))
    check(vp_fake == [3, 4, 5], ("fake a_7=+3 valuations", vp_fake))

    # (c) Wrong-sign control: -p^3 instead of +p^3 FAILS at s=3, p=5, m=1, n=1, r=3,4
    mod5 = 5**10
    v5 = [bala_v_mod(5**r, 1, 3, 5, 10) for r in range(5)]
    d5 = [0] + [(v5[r] - v5[r - 1]) % mod5 for r in range(1, 5)]
    vp_plus = [vp((d5[r] + 125 * d5[r - 2]) % mod5, 5) for r in (2, 3, 4)]
    vp_minus = [vp((d5[r] - 125 * d5[r - 2]) % mod5, 5) for r in (2, 3, 4)]
    check(vp_plus[0] >= 3 and vp_plus[1] >= 5 and vp_plus[2] >= 7, ("supersing +p^3", vp_plus))
    check(vp_minus[1] == 4 and vp_minus[2] == 6, ("wrong sign -p^3 control", vp_minus))

    print(
        f"[3] Genus-1 ASD (s=3,4) PASS: {checked_triples} (s,p,m,n,r) checks all >= 2r-1 "
        f"(ord min_slack={ord_min_slack}, ss min_slack={ss_min_slack}); "
        f"controls: a_7=-4 {vp_true} vs fake +3 {vp_fake}, +p^3 {vp_plus} vs -p^3 {vp_minus}, 2-term ratios {ratios}"
    )


def part4_genus2_and_jacobsthal(ap3):
    # (a) Genus-2 split Jacobian at s=6, p=7, r=4: J(W^2=u^6-1) ~ E_3(+1) x E_3(-1)
    # Degree-4 characteristic polynomial (T^2 + 4*7*T + 7^3)(T^2 - 4*7*T + 7^3)
    #   = T^4 + (2*7^3 - 16*7^2)*T^2 + 7^6 = T^4 - 98*T^2 + 7^6
    # Wait: (T^2 + 28T + 343)(T^2 - 28T + 343) = (T^2 + 343)^2 - 784*T^2 = T^4 - 98*T^2 + 117649
    mod_e = 10
    mod7 = 7**mod_e
    v6 = [bala_v_mod(7**r, 1, 6, 7, mod_e) for r in range(5)]
    d6 = [0] + [(v6[r] - v6[r - 1]) % mod7 for r in range(1, 5)]
    v_e3_plus = vp((d6[4] - 7 * (-4) * d6[3] + 343 * d6[2]) % mod7, 7)
    v_e3_minus = vp((d6[4] - 7 * (+4) * d6[3] + 343 * d6[2]) % mod7, 7)
    # 5-term degree-4 recurrence with Delta_0 = 0: Delta_4 - 98*Delta_2 + 7^6*Delta_0
    v_split = vp((d6[4] + (2 * (7**3) - (7 * ap3[7]) ** 2) * d6[2]) % mod7, 7)
    check(v_e3_plus == 5 and v_e3_minus == 4, ("s=6 single-factor fail", v_e3_plus, v_e3_minus))
    check(v_split == 7, ("s=6 split Jacobian r=4", v_split))

    # (b) s=6 supersingular at p=5, 11 (both twists supersingular => T^2 + p^3 suffices)
    for p in (5, 11):
        rmax = 4 if p == 5 else 3
        me = 2 * rmax + 2
        mp = p**me
        vs = [bala_v_mod(p**r, 1, 6, p, me) for r in range(rmax + 1)]
        ds = [0] + [(vs[r] - vs[r - 1]) % mp for r in range(1, rmax + 1)]
        for r in range(2, rmax + 1):
            check(vp((ds[r] + (p**3) * ds[r - 2]) % mp, p) >= 2 * r - 1, ("s=6 ss", p, r))

    # (c) s=5 supersingular primes p=19, 29 == 4 (mod 5): nu_p(Delta_2) >= 3
    for p in (19, 29):
        mp = p**5
        d2 = (bala_v_mod(p * p, 1, 5, p, 5) - bala_v_mod(p, 1, 5, p, 5)) % mp
        check(vp(d2, p) >= 3, ("s=5 ss", p, vp(d2, p)))

    # (d) Jacobsthal Genus Collapse: s = k*p, p | m => reduces s -> s' = k
    jc_results = {}
    for k in (1, 2, 3, 4):
        s = 5 * k
        me = 8
        mp = 5**me
        v0 = bala_v_mod(1, 5, s, 5, me)
        v1 = bala_v_mod(5, 5, s, 5, me)
        v2 = bala_v_mod(25, 5, s, 5, me)
        jc_results[k] = (vp((v1 - v0) % mp, 5), vp((v2 - v1) % mp, 5))
    check(jc_results[1] == (3, 6), ("Jacobsthal k=1", jc_results[1]))
    check(jc_results[2] == (4, 6), ("Jacobsthal k=2", jc_results[2]))
    check(jc_results[3] == (1, 3), ("Jacobsthal k=3 fails like s'=3", jc_results[3]))
    check(jc_results[4] == (1, 2), ("Jacobsthal k=4 fails like s'=4", jc_results[4]))
    # Also p=7, s=7, m=7
    mp7 = 7**8
    v7_0 = bala_v_mod(1, 7, 7, 7, 8)
    v7_1 = bala_v_mod(7, 7, 7, 7, 8)
    v7_2 = bala_v_mod(49, 7, 7, 7, 8)
    jc7 = (vp((v7_1 - v7_0) % mp7, 7), vp((v7_2 - v7_1) % mp7, 7))
    check(jc7 == (3, 6), ("Jacobsthal p=7", jc7))

    print(
        f"[4] Genus-2 & Jacobsthal Collapse PASS: s=6 p=7 r=4 single-factor=({v_e3_plus},{v_e3_minus}) "
        f"vs split-Jacobian={v_split}; Jacobsthal p=5 m=5 k=1..4 -> {jc_results}; p=7 -> {jc7}"
    )


def part5_general_d_and_ramanujan_sato():
    # (a) Exhaustive mod-125 scan for single binomial C(3k, k) at p=5, s=2, m=1, n=1
    def gen_v(N, m, s, c, coeff_fn):
        return sum(
            (c ** (N - k)) * comb(N, k) * coeff_fn(k) * choose_int(m * N + s * k, s * k)
            for k in range(N + 1)
        )

    # At n=1 alone, d=3 s=1 has spurious Hensel-lifted roots [0, 7, 93] mod 125 for all m;
    # requiring n in (1, 2) kills ALL nonzero residues for d=3 (s=1,2) and d=4 (s=1,2)!
    surv_d3_s1_n1 = [
        c for c in range(125)
        if all(
            (gen_v(5, m, 1, c, lambda k: comb(3 * k, k)) - gen_v(1, m, 1, c, lambda k: comb(3 * k, k))) % 125 == 0
            for m in (0, 1, 2)
        )
    ]
    check(surv_d3_s1_n1 == [0, 7, 93], ("d=3 s=1 n=1 Hensel roots", surv_d3_s1_n1))
    for d in (3, 4):
        for s in (1, 2):
            surv = [
                c for c in range(125)
                if all(
                    (gen_v(5 * n, m, s, c, lambda k, dd=d: comb(dd * k, k))
                     - gen_v(n, m, s, c, lambda k, dd=d: comb(dd * k, k))) % 125 == 0
                    for n in (1, 2) for m in (0, 1)
                )
            ]
            check(surv == [0], ("d=3,4 universal n=1,2 survivors mod 125", d, s, surv))
    surv_d3 = [0]

    # Check d=3 at rational c = -27/4, -27 and d=4 at c = -256/27, -256 all fail mod p^2 at s=2
    for d, c_q in ((3, Q(-27, 4)), (3, Q(-27)), (4, Q(-256, 27)), (4, Q(-256))):
        val5 = sum((c_q ** (5 - k)) * comb(5, k) * comb(d * k, k) * comb(5 + 2 * k, 2 * k) for k in range(6))
        val1 = sum((c_q ** (1 - k)) * comb(1, k) * comb(d * k, k) * comb(1 + 2 * k, 2 * k) for k in range(2))
        diff = val5 - val1
        check(vp(diff.numerator, 5) - vp(diff.denominator, 5) < 2, ("d=3,4 fail", d, c_q, diff))

    # (b) 4 Ramanujan-Sato elliptic families: universal p^(2r) wall at s <= d_alpha, cliff to p^1 at s = d_alpha + 1
    families = [
        ("alpha=1/2", 2, -16, lambda k: comb(2 * k, k) ** 2),
        ("alpha=1/3", 3, -27, lambda k: comb(3 * k, k) * comb(2 * k, k)),
        ("alpha=1/4", 4, -64, lambda k: comb(4 * k, 2 * k) * comb(2 * k, k)),
        ("alpha=1/6", 6, -432, lambda k: comb(6 * k, 3 * k) * comb(3 * k, k)),
    ]
    summary = []
    for name, d_alpha, c_val, afn in families:
        # Check universal p^2 at r=1 for all s in 1..d_alpha, p in (5,7,11,13), m in (-1,1,2)
        for s in range(1, d_alpha + 1):
            for p in (5, 7, 11, 13):
                for m in (-1, 1, 2):
                    diff = gen_v(p, m, s, c_val, afn) - gen_v(1, m, s, c_val, afn)
                    check(vp(diff, p) >= 2, ("RS p^2 fail", name, s, p, m, vp(diff, p)))
        # Check p^4 at r=2 for p=5, m=2, s=d_alpha
        d_r2 = gen_v(25, 2, d_alpha, c_val, afn) - gen_v(5, 2, d_alpha, c_val, afn)
        check(vp(d_r2, 5) >= 4, ("RS r=2 p^4 fail", name, vp(d_r2, 5)))
        # Check sharp cliff to vp == 1 at s = d_alpha + 1 (at first prime where (d_alpha+1)*floor(p/d_alpha) >= p)
        cliff_p = {2: 5, 3: 7, 4: 13, 6: 7}[d_alpha]
        d_cliff = gen_v(cliff_p, 1, d_alpha + 1, c_val, afn) - gen_v(1, 1, d_alpha + 1, c_val, afn)
        v_cliff = vp(d_cliff, cliff_p)
        check(v_cliff == 1, ("RS cliff expected vp=1", name, cliff_p, v_cliff))
        summary.append(f"{name}(d={d_alpha},cliff@p={cliff_p}:vp={v_cliff})")

    # (c) Explicit Law-3 catch: alpha=1/4, s=4, m=1, p=5 gives vp=3 at n=1 but drops to vp=2 at n=2!
    afn4 = families[2][3]
    v_n1 = vp(gen_v(5, 1, 4, -64, afn4) - gen_v(1, 1, 4, -64, afn4), 5)
    v_n2 = vp(gen_v(10, 1, 4, -64, afn4) - gen_v(2, 1, 4, -64, afn4), 5)
    check(v_n1 == 3 and v_n2 == 2, ("alpha=1/4 m=1 n=1 vs n=2 catch", v_n1, v_n2))

    print(
        f"[5] General d & Ramanujan-Sato PASS: single C(3k,k) mod-125 survivors={surv_d3}; "
        f"RS p^(2r) walls: {', '.join(summary)}; alpha=1/4,s=4,m=1 catch n=1->vp={v_n1}, n=2->vp={v_n2}"
    )


def part6_handelman_worst_fiber_witness():
    # Exact 5D worst fiber (h=0, u=2, v=3, l=12) from HypAtiyahSutcliffe norm polynomial Q
    c5d = {
        8: 111284992, 9: 915910528, 10: 3461623152, 11: 7964830328,
        12: 12456648022, 13: 13976251087, 14: 11541001618, 15: 7051409247,
        16: 3138239706, 17: 967868659, 18: 178416202, 19: 6523901,
        20: -5784764, 21: -1522202, 22: -163992, 23: -6612,
    }
    q2 = sum(c * (2**k) for k, c in c5d.items())
    q5 = sum(c * (5**k) for k, c in c5d.items())
    q6 = sum(c * (6**k) for k, c in c5d.items())
    check(q2 > 0 and q5 > 0 and q6 < 0, ("5D worst fiber sign bracket", q2, q5, q6))
    # Verify exact algebraic positive-definite quadratic identity on [a^31 h^0] L=1 boundary forms
    # 192 v^2 - 100 u v + 192 u^2 = 192 (u - v)^2 + 284 u v
    # 2 v^2 - u v + 8 u^2 = 2 (v - u/4)^2 + (63/8) u^2
    for u in range(1, 6):
        for v in range(1, 6):
            check(192 * v * v - 100 * u * v + 192 * u * u == 192 * (u - v) ** 2 + 284 * u * v, (u, v))
            check(8 * (2 * v * v - u * v + 8 * u * u) == (4 * v - u) ** 2 + 63 * u * u, (u, v))
    print(
        f"[6] Handelman worst-fiber witness PASS: Q_(0,2,3,12)(2)>0, Q(5)>0, Q(6)={q6}<0 "
        f"(M*_5D in (5,6)); boundary binary forms strictly positive definite"
    )


def main():
    part1_audit_bala_csv()
    ap3, ap4 = part2_cm_curves_and_eta()
    part3_genus1_asd_s34(ap3, ap4)
    part4_genus2_and_jacobsthal(ap3)
    part5_general_d_and_ramanujan_sato()
    part6_handelman_worst_fiber_witness()
    print("ALL 6 VERIFICATION SUITES PASSED.")


if __name__ == "__main__":
    main()
