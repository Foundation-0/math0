"""Independent zero-shared-code R4 oracle for `RothVojtaConverseMotivesEngine.lean`.

Methodologically orthogonal to `verify_roth_vojta_converse.py`:
- Sparse `(exponent, Fraction)` monomial representation + binomial Taylor expansion + general `k x k`
  matrix determinant expansion for `2x2` and `3x3` Wronskians + power-series Newton/binomial jets.
- `2x2` integer matrix representation `[[a, -b], [b, a]]` of `Z[i]` with matrix-determinant norm.
- Legendre-symbol character sum `a_p(E_B) = -sum_{x in F_p} ((x^3 - B x) / p)` for Frobenius traces.
- `4x4` integer companion-matrix representation of `Phi_12(X) = X^4 - X^2 + 1` for `Z[zeta_12]`.
- `2x2` rational matrix representation of `Q[i]` for critical-strip off-line quartet evaluation.
Zero shared helper code, zero bare `assert` statements, zero float or complex literals.
"""

from fractions import Fraction as Rat
from math import comb
import sys


def must(ok, detail):
    if not ok:
        raise SystemExit(f"ORACLE_FAIL: {detail}")


def abort_mutant(label):
    raise SystemExit(f"TRAP:{label}")


def trap_mutant(label, proc, *params):
    try:
        proc(*params)
    except SystemExit as err:
        msg = str(err)
        must(msg == f"TRAP:{label}", f"wrong trap {msg} vs TRAP:{label}")
        return label
    raise SystemExit(f"ORACLE_FAIL: mutant {label} escaped")


# --- Sparse Polynomials over Q: dict {exp: Rat} with nonzero values ---

def sp_from_dense_list(items):
    out = {}
    for idx, val in enumerate(items):
        q = Rat(val)
        if q != 0:
            out[idx] = q
    return out


def sp_is_zero(poly):
    return len(poly) == 0


def sp_deg(poly):
    return max(poly.keys()) if poly else 0


def sp_ord0(poly):
    must(bool(poly), "ord0 undefined on zero sparse poly")
    return min(poly.keys())


def sp_comb(p1, p2, s2=Rat(1)):
    merged = dict(p1)
    for e, v in p2.items():
        nv = merged.get(e, Rat(0)) + s2 * v
        if nv == 0:
            merged.pop(e, None)
        else:
            merged[e] = nv
    return merged


def sp_prod(p1, p2):
    out = {}
    for e1, v1 in p1.items():
        for e2, v2 in p2.items():
            ee = e1 + e2
            nv = out.get(ee, Rat(0)) + v1 * v2
            if nv == 0:
                out.pop(ee, None)
            else:
                out[ee] = nv
    return out


def sp_exp(poly, power):
    cur = {0: Rat(1)}
    for _ in range(power):
        cur = sp_prod(cur, poly)
    return cur


def sp_diff(poly, order=1):
    cur = dict(poly)
    for _ in range(order):
        nxt = {}
        for e, v in cur.items():
            if e >= 1:
                nxt[e - 1] = Rat(e) * v
        cur = nxt
    return cur


def sp_binomial_shift(poly, center):
    c = Rat(center)
    shifted = {}
    for e, v in poly.items():
        for j in range(e + 1):
            # comb(e, j) * c^(e - j) * T^j
            c_pow = (c ** (e - j)) if (e - j) > 0 else Rat(1)
            term = v * Rat(comb(e, j)) * c_pow
            if term != 0:
                nv = shifted.get(j, Rat(0)) + term
                if nv == 0:
                    shifted.pop(j, None)
                else:
                    shifted[j] = nv
    return shifted


def sp_ord_at(poly, center):
    return sp_ord0(sp_binomial_shift(poly, center))


def poly_det(mat):
    n = len(mat)
    if n == 1:
        return mat[0][0]
    total = {}
    for col in range(n):
        minor = [row[:col] + row[col + 1:] for row in mat[1:]]
        cof = sp_prod(mat[0][col], poly_det(minor))
        sign = Rat(1) if (col % 2 == 0) else Rat(-1)
        total = sp_comb(total, cof, sign)
    return total


def sp_wronskian(polys):
    k = len(polys)
    jet_matrix = [[sp_diff(f, row) for f in polys] for row in range(k)]
    return poly_det(jet_matrix)


def oracle_check_w2(f, g, sites):
    w = sp_wronskian([f, g])
    if sp_is_zero(w):
        abort_mutant("lin_dep_wronskian2")
    must(sp_deg(w) <= max(0, sp_deg(f) + sp_deg(g) - 1), "W2 deg")
    if f and g and sp_deg(f) == sp_deg(g) and sp_deg(f) >= 1:
        must(sp_deg(w) <= max(0, 2 * sp_deg(f) - 2), "W2 equal deg cancellation")
    acc = 0
    for s in sites:
        drop = max(0, sp_ord_at(f, s) + sp_ord_at(g, s) - 1)
        ow = sp_ord_at(w, s)
        must(ow >= drop, "W2 local order")
        acc += drop
    must(acc <= sp_deg(w), "W2 multiplace sum")


def oracle_check_w3(f, g, h, sites):
    w = sp_wronskian([f, g, h])
    if sp_is_zero(w):
        abort_mutant("lin_dep_wronskian3")
    must(sp_deg(w) <= max(0, sp_deg(f) + sp_deg(g) + sp_deg(h) - 3), "W3 deg")
    acc = 0
    for s in sites:
        drop = max(0, sp_ord_at(f, s) + sp_ord_at(g, s) + sp_ord_at(h, s) - 3)
        ow = sp_ord_at(w, s)
        must(ow >= drop, "W3 local order")
        acc += drop
    must(acc <= sp_deg(w), "W3 Cartan sum")


def oracle_kummer_stepanov(d, A, B, p, q, site, target_m):
    # Compute W(A q^d, B p^d) and factor out p^(d-1) q^(d-1) via identity check
    t1 = sp_prod(sp_comb({}, sp_prod(A, B), Rat(d)), sp_wronskian([q, p]))
    t2 = sp_prod(sp_wronskian([B, A]), sp_prod(p, q))
    aux = sp_comb(t1, t2, Rat(-1))
    must(not sp_is_zero(aux), "aux nonzero")
    big_w = sp_wronskian([sp_prod(A, sp_exp(q, d)), sp_prod(B, sp_exp(p, d))])
    factored = sp_prod(sp_prod(sp_exp(p, d - 1), sp_exp(q, d - 1)), aux)
    must(big_w == factored, "factorization mismatch")
    d_budget = sp_deg(p) + sp_deg(q) + sp_deg(A) + sp_deg(B) - 1
    inf_drop = d_budget - sp_deg(aux)
    must(inf_drop >= 0, "inf_drop >= 0")
    if target_m - 1 > sp_deg(aux):
        abort_mutant("coercive_trap_excess")
    diff_poly = sp_comb(sp_prod(B, sp_exp(p, d)), sp_prod(A, sp_exp(q, d)), Rat(-1))
    ord_m = sp_ord_at(diff_poly, site)
    must(ord_m == target_m, "ord_m == target_m")
    # Also cross-check against explicit binomial Taylor jet y_M of (1+t)/(1-c t) at site = 0 when A(0)=B(0)=1
    if site == 0 and A.get(0) == 1 and B == {0: Rat(1)}:
        # Binomial series for (1 + t)^(1/d) truncated to degree target_m + 1
        jet = {}
        alpha = Rat(1, d)
        binom_coeff = Rat(1)
        for k in range(target_m + 2):
            if k > 0:
                binom_coeff = binom_coeff * (alpha - Rat(k - 1)) / Rat(k)
            if binom_coeff != 0:
                jet[k] = binom_coeff
        alg_err = sp_comb(sp_exp(jet, d), A, Rat(-1))
        app_err = sp_comb(p, sp_prod(q, jet), Rat(-1))
        must(sp_ord_at(alg_err, 0) >= target_m and sp_ord_at(app_err, 0) == target_m, "jet order check")
    return ord_m, sp_deg(aux), inf_drop


def oracle_p124_curve(g, eps):
    m = Rat(2) * (Rat(g) - Rat(1)) - Rat(eps)
    if g < 2 or m <= 0:
        abort_mutant("genus1_vojta_noncoercive")
    return m


def verify_section_a(traps):
    sites = [Rat(-2), Rat(-1, 2), Rat(0), Rat(1, 3), Rat(2)]
    n_w2 = 0
    for a in range(1, 5):
        for b in range(a + 1, 6):
            p1 = sp_exp(sp_from_dense_list([Rat(-1, 3), 1]), a)
            p2 = sp_exp(sp_from_dense_list([Rat(1, 2), 1]), b)
            oracle_check_w2(p1, p2, sites)
            n_w2 += 1
    for d in range(1, 5):
        f = {0: Rat(1), d: Rat(2)}
        g = {0: Rat(3), 1: Rat(5)} if d == 1 else {0: Rat(-1), 1: Rat(3), d: Rat(5)}
        oracle_check_w2(f, g, sites)
        n_w2 += 1

    triples = [
        ({0: Rat(1)}, {1: Rat(1)}, {2: Rat(1)}),
        (sp_from_dense_list([1, 1]), sp_from_dense_list([1, -1, 1]), sp_from_dense_list([2, 0, 1, 1])),
        (sp_exp({1: Rat(1)}, 2), sp_exp(sp_from_dense_list([-2, 1]), 3), sp_exp(sp_from_dense_list([2, 1]), 4)),
        (sp_from_dense_list([Rat(1, 2), 1, 0, 1]), sp_from_dense_list([0, -1, 2]), {0: Rat(1), 4: Rat(1)}),
    ]
    for f, g, h in triples:
        oracle_check_w3(f, g, h, sites)
    n_w3 = len(triples)

    A = sp_from_dense_list([1, 1])
    B = {0: Rat(1)}
    must(oracle_kummer_stepanov(3, A, B, sp_from_dense_list([3, 2]), sp_from_dense_list([3, 1]), 0, 3) == (3, 2, 0), "w1")
    must(oracle_kummer_stepanov(5, A, B, sp_from_dense_list([5, 3]), sp_from_dense_list([5, 2]), 0, 3) == (3, 2, 0), "w2")
    must(oracle_kummer_stepanov(2, A, B, sp_from_dense_list([16, 20, 5]), sp_from_dense_list([16, 12, 1]), 0, 5) == (5, 4, 0), "w3")
    must(oracle_kummer_stepanov(3, A, sp_from_dense_list([1, -1]), sp_from_dense_list([3, 1]), sp_from_dense_list([3, -1]), 0, 3) == (3, 2, 1), "w4")
    must(oracle_kummer_stepanov(7, A, B, sp_from_dense_list([7, 4]), sp_from_dense_list([7, 3]), 0, 3) == (3, 2, 0), "w5")

    for g in (2, 3, 4, 5):
        must(oracle_p124_curve(g, Rat(1, 3)) > 0, "p124")

    u = sp_from_dense_list([Rat(1, 2), -3, 5])
    v = sp_from_dense_list([2, 1, 0, -1])
    traps.append(trap_mutant("lin_dep_wronskian2", oracle_check_w2, u, sp_comb({}, u, Rat(7, 3)), sites))
    traps.append(trap_mutant("lin_dep_wronskian3", oracle_check_w3, u, v, sp_comb(sp_comb({}, u, Rat(2)), v, Rat(-1, 2)), sites))
    traps.append(trap_mutant("coercive_trap_excess", oracle_kummer_stepanov,
                             3, A, sp_from_dense_list([1, -1]), sp_from_dense_list([3, 1]), sp_from_dense_list([3, -1]), 0, 4))
    traps.append(trap_mutant("genus1_vojta_noncoercive", oracle_p124_curve, 1, 0))
    return n_w2, n_w3


# --- 2x2 Matrix Representation of Z[i] & Legendre-Sum E_5 Trace Oracle ---

def mat2_zi(a, b):
    return ((a, -b), (b, a))


def mat2_mul(M, N):
    return (
        (M[0][0] * N[0][0] + M[0][1] * N[1][0], M[0][0] * N[0][1] + M[0][1] * N[1][1]),
        (M[1][0] * N[0][0] + M[1][1] * N[1][0], M[1][0] * N[0][1] + M[1][1] * N[1][1]),
    )


def mat2_det(M):
    return M[0][0] * M[1][1] - M[0][1] * M[1][0]


def zi_primary_matrix(M):
    a, b = M[0][0], M[1][0]
    # Test (M - I) = [[2, -2], [2, 2]] * Q in Z^{2x2} by exact divisibility by 4!
    num_u = a + b - 1
    num_v = b - a + 1
    return (num_u % 4 == 0) and (num_v % 4 == 0)


def sieve_primes(limit):
    flags = [True] * (limit + 1)
    flags[0] = flags[1] = False
    for i in range(2, limit + 1):
        if flags[i]:
            for j in range(i * i, limit + 1, i):
                flags[j] = False
    return [i for i, ok in enumerate(flags) if ok]


def legendre_sym(n, p):
    r = n % p
    if r == 0:
        return 0
    e = pow(r, (p - 1) // 2, p)
    return 1 if e == 1 else -1


def ap_by_character_sum(B, p):
    # #E_B(F_p) = p + 1 + sum_{x=0}^{p-1} ((x^3 - B x) / p), so a_p = -sum legendre
    s = 0
    for x in range(p):
        s += legendre_sym(x * x * x - B * x, p)
    return -s


def oracle_e5_prime(p, primes_set, cand_mat=None, cand_ap=None):
    if p == 2:
        abort_mutant("bad_prime_2")
    if p == 5:
        abort_mutant("bad_prime_5")
    must(p in primes_set, "not prime")
    ap5 = ap_by_character_sum(25, p)
    ap1 = ap_by_character_sum(1, p)
    c5 = legendre_sym(5, p)
    must(ap5 == c5 * ap1 and ap5 * ap5 <= 4 * p, "twist/Hasse")
    if p % 4 == 3:
        if cand_mat is not None or (cand_ap is not None and cand_ap != 0):
            abort_mutant("supersingular_nonzero_trace")
        must(ap5 == 0, "ss trace 0")
        return 0, None
    if cand_mat is None:
        found = None
        for a in range(-p, p + 1):
            for b in range(0, p + 1):
                if a * a + b * b == p:
                    M = mat2_zi(a, b)
                    if zi_primary_matrix(mat2_mul(mat2_zi(-c5, 0), M)):
                        found = M
                        break
            if found is not None:
                break
        must(found is not None, f"missing split {p}")
        cand_mat = found
    if mat2_det(cand_mat) != p or not zi_primary_matrix(mat2_mul(mat2_zi(-c5, 0), cand_mat)):
        abort_mutant("non_primary_gaussian_split")
    if -(cand_mat[0][0] + cand_mat[1][1]) != ap5:
        abort_mutant("non_primary_gaussian_split")
    if cand_ap is not None:
        must(ap5 == cand_ap, "ap check")
    return ap5, cand_mat


def verify_section_b1(traps):
    primes_le_200 = sieve_primes(200)
    pset = set(primes_le_200)
    good = [p for p in primes_le_200 if p not in (2, 5)]
    ss = 0
    ordinary = 0
    traces = {}
    unit_mats = [mat2_zi(1, 0), mat2_zi(-1, 0), mat2_zi(0, 1), mat2_zi(0, -1)]
    for p in good:
        ap, M = oracle_e5_prime(p, pset)
        traces[p] = ap
        if p % 4 == 3:
            ss += 1
        else:
            ordinary += 1
            hits = sum(1 for U in unit_mats if zi_primary_matrix(mat2_mul(U, M)))
            must(hits == 1, "matrix primary associate uniqueness")

    for D in (3, 7):
        for p in good[:18]:
            if p != D:
                must(ap_by_character_sum(25 * D * D, p) == legendre_sym(D, p) * traces[p], "twist sum")

    for D, w_ref in ((1, -1), (-7, 1), (13, 1), (17, -1), (-3, -1), (-11, -1)):
        chi_neg2 = {1: 1, 3: 1, 5: -1, 7: -1}[D % 8] if D > 0 else {1: -1, 3: -1, 5: 1, 7: 1}[D % 8]
        # Wait: chi_D(-800) * (-1) = -sgn(D) * chi_D(2)
        sgn = 1 if D > 0 else -1
        chi2 = 1 if (D % 8) in (1, 7) else -1
        must(-sgn * chi2 == w_ref, "root num")

    traps.append(trap_mutant("bad_prime_2", oracle_e5_prime, 2, pset))
    traps.append(trap_mutant("bad_prime_5", oracle_e5_prime, 5, pset))
    traps.append(trap_mutant("supersingular_nonzero_trace", oracle_e5_prime, 19, pset, None, 4))
    traps.append(trap_mutant("non_primary_gaussian_split", oracle_e5_prime, 29, pset, mat2_zi(-5, 2), None))
    return len(good), ss, ordinary, traces


# --- 4x4 Companion Matrix Representation of Z[zeta_12] (X^4 - X^2 + 1 = 0) ---

I4 = (
    (1, 0, 0, 0),
    (0, 1, 0, 0),
    (0, 0, 1, 0),
    (0, 0, 0, 1),
)
Z4 = (
    (0, 0, 0, 0),
    (0, 0, 0, 0),
    (0, 0, 0, 0),
    (0, 0, 0, 0),
)
# Companion matrix C of X^4 - X^2 + 1 = 0 acting on basis (1, zeta, zeta^2, zeta^3)
C12 = (
    (0, 0, 0, -1),
    (1, 0, 0, 0),
    (0, 1, 0, 1),
    (0, 0, 1, 0),
)


def m4_add(A, B):
    return tuple(tuple(A[r][c] + B[r][c] for c in range(4)) for r in range(4))


def m4_scale(k, A):
    return tuple(tuple(k * A[r][c] for c in range(4)) for r in range(4))


def m4_mul(A, B):
    return tuple(
        tuple(sum(A[r][m] * B[m][c] for m in range(4)) for c in range(4))
        for r in range(4)
    )


def m4_pow(A, e):
    cur = I4
    for _ in range(e):
        cur = m4_mul(cur, A)
    return cur


ROOT12_MATS = [m4_pow(C12, k) for k in range(12)]
must(ROOT12_MATS[0] == I4 and m4_mul(ROOT12_MATS[1], ROOT12_MATS[11]) == I4, "C12^12 == I4")


def egcd_val(a, b):
    a, b = abs(a), abs(b)
    while b:
        a, b = b, a % b
    return a


def char_exp12(q, k, n):
    if egcd_val(n, q) != 1:
        return None
    if q in (3, 4):
        e = 0 if (n % q == 1) else 1
        return (6 * k * e) % 12
    if q == 5:
        # Discrete log base 2 mod 5 computed dynamically
        cur, e = 1, 0
        while cur != (n % 5):
            cur = (cur * 2) % 5
            e += 1
        return (3 * k * e) % 12
    if q == 7:
        # Discrete log base 3 mod 7 computed dynamically
        cur, e = 1, 0
        while cur != (n % 7):
            cur = (cur * 3) % 7
            e += 1
        return (2 * k * e) % 12
    if q == 8:
        r = n % 8
        b0 = 1 if r in (3, 7) else 0
        b1 = 1 if r in (5, 7) else 0
        return (6 * ((k & 1) * b0 + ((k >> 1) & 1) * b1)) % 12
    if q == 12:
        r = n % 12
        b0 = 1 if r in (5, 11) else 0
        b1 = 1 if r in (7, 11) else 0
        return (6 * ((k & 1) * b0 + ((k >> 1) & 1) * b1)) % 12
    raise SystemExit("ORACLE_FAIL: modulus")


def char_mat(q, k, n):
    ee = char_exp12(q, k, n)
    return Z4 if ee is None else ROOT12_MATS[ee]


def char_conj_mat(q, k, n):
    ee = char_exp12(q, k, n)
    return Z4 if ee is None else ROOT12_MATS[(-ee) % 12]


def oracle_subfamily_separates(q, subset):
    units = [u for u in range(1, q) if egcd_val(u, q) == 1]
    for idx, u in enumerate(units):
        for v in units[idx + 1:]:
            if all(char_mat(q, k, u) == char_mat(q, k, v) for k in subset):
                abort_mutant("incomplete_twist_aliasing")


def oracle_t4_odd_positivity(w_sign, deriv0, two_sided_pos):
    if w_sign == -1 and two_sided_pos and deriv0 != 0:
        abort_mutant("untwisted_odd_rank_positivity")


def oracle_critical_disc(b_q, c_q):
    delta = Rat(b_q) ** 2 - Rat(4) * Rat(c_q)
    if delta < 0:
        abort_mutant("false_positivity_offline_trap")
    return delta


def qmat2(re_part, im_part):
    r, i = Rat(re_part), Rat(im_part)
    return ((r, -i), (i, r))


def verify_section_b2(traces, traps):
    moduli = (3, 4, 5, 7, 8, 12)
    cells = 0
    hecke = {p: val for p, val in traces.items()}
    for q in moduli:
        phi = sum(1 for u in range(q) if egcd_val(u, q) == 1)
        oracle_subfamily_separates(q, range(phi))
        for a in range(q):
            for b in range(q):
                S = Z4
                for k in range(phi):
                    S = m4_add(S, m4_mul(char_mat(q, k, a), char_conj_mat(q, k, b)))
                target = m4_scale(phi, I4) if (egcd_val(a, q) == 1 and egcd_val(b, q) == 1 and a == b) else Z4
                must(S == target, "matrix orthogonality")
                cells += 1
        # Weil converse matrix projection on E_5 traces up to 200
        twists = []
        for k in range(phi):
            T = Z4
            for n, an in hecke.items():
                if an != 0:
                    T = m4_add(T, m4_scale(an, char_mat(q, k, n)))
            twists.append(T)
        for r in range(1, q):
            if egcd_val(r, q) == 1:
                proj = Z4
                for k in range(phi):
                    proj = m4_add(proj, m4_mul(char_conj_mat(q, k, r), twists[k]))
                expected_scalar = phi * sum(an for n, an in hecke.items() if n % q == r)
                must(proj == m4_scale(expected_scalar, I4), "matrix Weil projection")

    # 2x2 Q-matrix verification of off-line zero quartet Q_{1/4, 1}
    sig, gam = Rat(1, 4), Rat(1)
    b_c = Rat(2) * (gam * gam - sig * sig)
    c_c = (sig * sig + gam * gam) ** 2
    B_mat = qmat2(b_c, 0)
    C_mat = qmat2(c_c, 0)
    Z2 = qmat2(0, 0)
    for sx in (-1, 1):
        for sy in (-1, 1):
            Z = qmat2(sx * sig, sy * gam)
            Z_sq = mat2_mul(Z, Z)
            Z_4 = mat2_mul(Z_sq, Z_sq)
            res = (
                (Z_4[0][0] + mat2_mul(B_mat, Z_sq)[0][0] + C_mat[0][0],
                 Z_4[0][1] + mat2_mul(B_mat, Z_sq)[0][1] + C_mat[0][1]),
                (Z_4[1][0] + mat2_mul(B_mat, Z_sq)[1][0] + C_mat[1][0],
                 Z_4[1][1] + mat2_mul(B_mat, Z_sq)[1][1] + C_mat[1][1]),
            )
            must(res == Z2, "2x2 Q[i] matrix zero")
    must(oracle_critical_disc(5, 4) == Rat(9), "on-line disc")

    traps.append(trap_mutant("incomplete_twist_aliasing", oracle_subfamily_separates, 5, [0, 2]))
    traps.append(trap_mutant("untwisted_odd_rank_positivity", oracle_t4_odd_positivity, -1, Rat(289, 256), True))
    traps.append(trap_mutant("false_positivity_offline_trap", oracle_critical_disc, b_c, c_c))
    return cells


def main():
    traps = []
    n_w2, n_w3 = verify_section_a(traps)
    n_good, n_ss, n_ord, traces = verify_section_b1(traps)
    cells = verify_section_b2(traces, traps)
    sample12 = ",".join(f"{p}:{traces[p]}" for p in (3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43))
    print(f"PASS_PILLAR_A W2_families={n_w2} W3_families={n_w3} Kummer_Pade_witnesses=5 Vojta_P124_genera=4")
    print(f"PASS_PILLAR_B1 E5_good_primes_le_200={n_good} supersingular={n_ss} ordinary={n_ord}")
    print(f"E5_TRACES_12 {sample12}")
    print(f"PASS_PILLAR_B2 moduli=3,4,5,7,8,12 orth_cells={cells} offline_witness=3/4+i disc_off=-1")
    print("KILLS_CAUGHT " + ",".join(sorted(traps)))


if __name__ == "__main__":
    sys.exit(main())
