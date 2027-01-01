"""Primary R4 exact-rational verifier for `RothVojtaConverseMotivesEngine.lean`.

Uses dense low-degree-first polynomial tuples over `fractions.Fraction`, explicit `Z[i]` pairs,
and `Z[zeta_12]` 4-tuples modulo `zeta^4 - zeta^2 + 1 = 0`. Zero shared code, zero bare
`assert` statements, zero floating-point or complex literals.
"""

from fractions import Fraction
import sys


def check(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


def expect_kill(tag, fn, *args):
    try:
        fn(*args)
    except SystemExit as exc:
        text = str(exc)
        check(text == f"KILL:{tag}", f"expected KILL:{tag}, got {text}")
        return tag
    raise SystemExit(f"FAIL: surviving adversarial mutant {tag}")


def reject(tag):
    raise SystemExit(f"KILL:{tag}")


# --- Pillar A: Dense tuple polynomials over Q (low degree first; () is 0) ---

def norm_poly(seq):
    out = [Fraction(c) for c in seq]
    while out and out[-1] == 0:
        out.pop()
    return tuple(out)


def p_deg(f):
    return len(f) - 1 if f else 0


def p_add(f, g, scale_g=Fraction(1)):
    n = max(len(f), len(g))
    res = [Fraction(0)] * n
    for i, c in enumerate(f):
        res[i] += c
    for i, c in enumerate(g):
        res[i] += scale_g * c
    return norm_poly(res)


def p_sub(f, g):
    return p_add(f, g, Fraction(-1))


def p_mul(f, g):
    if not f or not g:
        return ()
    res = [Fraction(0)] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            res[i + j] += a * b
    return norm_poly(res)


def p_pow(f, k):
    acc = (Fraction(1),)
    for _ in range(k):
        acc = p_mul(acc, f)
    return acc


def p_scale(c, f):
    c = Fraction(c)
    if c == 0 or not f:
        return ()
    return norm_poly([c * x for x in f])


def p_deriv(f):
    if len(f) <= 1:
        return ()
    return norm_poly([Fraction(i) * f[i] for i in range(1, len(f))])


def p_deriv_k(f, k):
    cur = f
    for _ in range(k):
        cur = p_deriv(cur)
    return cur


def p_shift(f, a):
    a = Fraction(a)
    lin = norm_poly([a, Fraction(1)])
    acc = ()
    for coeff in reversed(f):
        acc = p_add((coeff,), p_mul(lin, acc))
    return acc


def p_ord_at(f, a):
    check(bool(f), "ordAt of zero polynomial")
    sh = p_shift(f, a)
    for idx, val in enumerate(sh):
        if val != 0:
            return idx
    raise SystemExit("FAIL: unreachable zero shifted polynomial")


def wronskian2(f, g):
    return p_sub(p_mul(f, p_deriv(g)), p_mul(p_deriv(f), g))


def wronskian3(f, g, h):
    df, dg, dh = p_deriv(f), p_deriv(g), p_deriv(h)
    d2f, d2g, d2h = p_deriv(df), p_deriv(dg), p_deriv(dh)
    m1 = p_sub(p_mul(dg, d2h), p_mul(d2g, dh))
    m2 = p_sub(p_mul(df, d2h), p_mul(d2f, dh))
    m3 = p_sub(p_mul(df, d2g), p_mul(d2f, dg))
    return p_add(p_sub(p_mul(f, m1), p_mul(g, m2)), p_mul(h, m3))


def validate_wronskian2_indep(f, g, places):
    w = wronskian2(f, g)
    if not w:
        reject("lin_dep_wronskian2")
    check(p_deg(w) <= max(0, p_deg(f) + p_deg(g) - 1), "W2 degree bound")
    if f and g and p_deg(f) == p_deg(g) and p_deg(f) >= 1:
        check(p_deg(w) <= max(0, p_deg(f) + p_deg(g) - 2), "W2 equal-degree drop")
    total_lhs = 0
    for pt in places:
        of = p_ord_at(f, pt)
        og = p_ord_at(g, pt)
        ow = p_ord_at(w, pt)
        drop = max(0, of + og - 1)
        check(ow >= drop, "W2 local order-drop")
        total_lhs += drop
    check(total_lhs <= p_deg(w), "W2 multiplace defect")
    return w


def validate_wronskian3_indep(f, g, h, places):
    w = wronskian3(f, g, h)
    if not w:
        reject("lin_dep_wronskian3")
    check(p_deg(w) <= max(0, p_deg(f) + p_deg(g) + p_deg(h) - 3), "W3 degree bound")
    total_lhs = 0
    for pt in places:
        of = p_ord_at(f, pt)
        og = p_ord_at(g, pt)
        oh = p_ord_at(h, pt)
        ow = p_ord_at(w, pt)
        drop = max(0, of + og + oh - 3)
        check(ow >= drop, "W3 local order-drop")
        total_lhs += drop
    check(total_lhs <= p_deg(w), "W3 multiplace Cartan-Subspace defect")
    return w


def stepanov_kummer_aux(d, A, B, p, q):
    term1 = p_mul(p_scale(d, p_mul(A, B)), wronskian2(q, p))
    term2 = p_mul(wronskian2(B, A), p_mul(p, q))
    return p_sub(term1, term2)


def validate_kummer_approximant(d, A, B, p, q, a_pt, claimed_order):
    aux = stepanov_kummer_aux(d, A, B, p, q)
    check(bool(aux), "Stepanov aux must be nonzero")
    lhs_w = wronskian2(p_mul(A, p_pow(q, d)), p_mul(B, p_pow(p, d)))
    rhs_w = p_mul(p_mul(p_pow(p, d - 1), p_pow(q, d - 1)), aux)
    check(lhs_w == rhs_w, "Master Kummer Wronskian factorization")
    budget = p_deg(p) + p_deg(q) + p_deg(A) + p_deg(B) - 1
    check(p_deg(aux) <= budget, "Stepanov aux degree budget")
    inf_defect = budget - p_deg(aux)
    check(inf_defect >= 0, "nonnegative infinity defect")
    if claimed_order - 1 > p_deg(aux):
        reject("coercive_trap_excess")
    res = p_sub(p_mul(B, p_pow(p, d)), p_mul(A, p_pow(q, d)))
    actual_m = p_ord_at(res, a_pt)
    check(actual_m == claimed_order, "exact Padé vanishing order")
    check(actual_m + p_ord_at(A, a_pt) <= p_deg(p) + p_deg(q) + p_deg(A) + p_deg(B) - inf_defect,
          "coercivity-sharpened Stepanov-Roth-Vojta bound")
    return actual_m, p_deg(aux), inf_defect


def validate_vojta_p124_curve(genus, eps):
    eps = Fraction(eps)
    margin = Fraction(2) * Fraction(genus - 1) - eps
    if genus < 2 or margin <= 0:
        reject("genus1_vojta_noncoercive")
    return margin


def run_pillar_a(kills):
    places = [Fraction(-2), Fraction(-1, 2), Fraction(0), Fraction(1, 3), Fraction(2)]
    w2_count = 0
    for a in range(1, 5):
        for b in range(a + 1, 6):
            # Shifted powers (t - 1/3)^a and (t + 1/2)^b
            fa = p_pow(norm_poly([Fraction(-1, 3), Fraction(1)]), a)
            gb = p_pow(norm_poly([Fraction(1, 2), Fraction(1)]), b)
            validate_wronskian2_indep(fa, gb, places)
            w2_count += 1
    # Equal-degree linearly independent pairs (top cancellation deg <= 2d - 2)
    for d in range(1, 5):
        f = norm_poly([Fraction(1)] + [Fraction(0)] * (d - 1) + [Fraction(2)])
        g = norm_poly([Fraction(-1), Fraction(1)] + [Fraction(0)] * (d - 2) if d >= 2 else [Fraction(3), Fraction(2)])
        if d >= 2:
            g = norm_poly([Fraction(-1), Fraction(3)] + [Fraction(0)] * (d - 2) + [Fraction(5)])
        else:
            g = norm_poly([Fraction(3), Fraction(5)])
        validate_wronskian2_indep(f, g, places)
        w2_count += 1

    w3_count = 0
    bases = [
        (norm_poly([1]), norm_poly([0, 1]), norm_poly([0, 0, 1])),
        (norm_poly([1, 1]), norm_poly([1, -1, 1]), norm_poly([2, 0, 1, 1])),
        (p_pow(norm_poly([0, 1]), 2), p_pow(norm_poly([-2, 1]), 3), p_pow(norm_poly([2, 1]), 4)),
        (norm_poly([Fraction(1, 2), 1, 0, 1]), norm_poly([0, -1, 2]), norm_poly([1, 0, 0, 0, 1])),
    ]
    for f, g, h in bases:
        validate_wronskian3_indep(f, g, h, places)
        w3_count += 1

    # Four certified rational / Padé witnesses (matching Lean theorems)
    A1 = norm_poly([1, 1])
    B1 = norm_poly([1])
    m_cub, deg_cub, def_cub = validate_kummer_approximant(
        3, A1, B1, norm_poly([3, 2]), norm_poly([3, 1]), 0, 3
    )
    check((m_cub, deg_cub, def_cub) == (3, 2, 0), "cubic witness")

    m_qui, deg_qui, def_qui = validate_kummer_approximant(
        5, A1, B1, norm_poly([5, 3]), norm_poly([5, 2]), 0, 3
    )
    check((m_qui, deg_qui, def_qui) == (3, 2, 0), "quintic witness")

    m_qua, deg_qua, def_qua = validate_kummer_approximant(
        2, A1, B1, norm_poly([16, 20, 5]), norm_poly([16, 12, 1]), 0, 5
    )
    check((m_qua, deg_qua, def_qua) == (5, 4, 0), "quadratic Padé(2,2) witness")

    m_eq, deg_eq, def_eq = validate_kummer_approximant(
        3, norm_poly([1, 1]), norm_poly([1, -1]), norm_poly([3, 1]), norm_poly([3, -1]), 0, 3
    )
    check((m_eq, deg_eq, def_eq) == (3, 2, 1), "equal-degree coerciveTrap witness")

    # Septic y^7 = 1 + t Padé(1,1): p = 7 + 4t, q = 7 + 3t -> m = 3 vs Liouville 8
    m_sep, deg_sep, def_sep = validate_kummer_approximant(
        7, A1, B1, norm_poly([7, 4]), norm_poly([7, 3]), 0, 3
    )
    check((m_sep, deg_sep, def_sep) == (3, 2, 0), "septic witness")

    for g in (2, 3, 4, 5):
        margin = validate_vojta_p124_curve(g, Fraction(1, 3))
        check(margin == Fraction(2 * (g - 1)) - Fraction(1, 3) and margin > 0, "P124 margin")

    # Adversarial kills for Pillar A
    f_dep = norm_poly([Fraction(1, 2), -3, 5])
    kills.append(expect_kill("lin_dep_wronskian2", validate_wronskian2_indep,
                             f_dep, p_scale(Fraction(7, 3), f_dep), places))
    g_dep = norm_poly([2, 1, 0, -1])
    h_dep = p_sub(p_scale(2, f_dep), p_scale(Fraction(1, 2), g_dep))
    kills.append(expect_kill("lin_dep_wronskian3", validate_wronskian3_indep,
                             f_dep, g_dep, h_dep, places))
    kills.append(expect_kill("coercive_trap_excess", validate_kummer_approximant,
                             3, norm_poly([1, 1]), norm_poly([1, -1]),
                             norm_poly([3, 1]), norm_poly([3, -1]), 0, 4))
    kills.append(expect_kill("genus1_vojta_noncoercive", validate_vojta_p124_curve,
                             1, Fraction(0)))
    return w2_count, w3_count


# --- Pillar B.1: Gaussian Integers Z[i] & E_5 : y^2 = x^3 - 25x CM Hecke Structure ---

def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def gi_mul(z, w):
    return (z[0] * w[0] - z[1] * w[1], z[0] * w[1] + z[1] * w[0])


def gi_norm(z):
    return z[0] * z[0] + z[1] * z[1]


def gi_is_primary(z):
    return (z[1] % 2 == 0) and ((z[0] + z[1]) % 4 == 1)


def chi5(p):
    r = p % 5
    if r in (1, 4):
        return 1
    if r in (2, 3):
        return -1
    return 0


def legendre(a, p):
    r = a % p
    if r == 0:
        return 0
    return 1 if pow(r, (p - 1) // 2, p) == 1 else -1


def count_eb_points(B, p):
    # Direct affine grid scan via quadratic residue table mod p
    sq_counts = [0] * p
    for y in range(p):
        sq_counts[(y * y) % p] += 1
    pts = 1
    b_mod = B % p
    for x in range(p):
        rhs = (x * x * x - b_mod * x) % p
        pts += sq_counts[rhs]
    return pts


def ap_eb(B, p):
    return (p + 1) - count_eb_points(B, p)


def find_e5_grossen_split(p):
    c5 = chi5(p)
    for a in range(-p, p + 1):
        b2 = p - a * a
        if b2 < 0:
            continue
        b = 0
        while b * b < b2:
            b += 1
        if b * b == b2 and gi_is_primary((-c5 * a, -c5 * b)):
            return (a, b)
    raise SystemExit(f"FAIL: no E_5 Grossencharacter split found for p={p}")


def validate_e5_prime(p, claimed_split=None, claimed_ap=None):
    if p == 2:
        reject("bad_prime_2")
    if p == 5:
        reject("bad_prime_5")
    check(is_prime(p), f"composite {p}")
    ap = ap_eb(25, p)
    ap1 = ap_eb(1, p)
    check(ap == chi5(p) * ap1, f"E_5 twist identity failed at p={p}")
    check(ap * ap <= 4 * p, f"Hasse bound failed at p={p}")
    if p % 4 == 3:
        if claimed_split is not None or (claimed_ap is not None and claimed_ap != 0):
            reject("supersingular_nonzero_trace")
        check(ap == 0, f"supersingular trace nonzero at p={p}")
        return ap, None
    split_expected = find_e5_grossen_split(p)
    cand = split_expected if claimed_split is None else claimed_split
    if gi_norm(cand) != p or not gi_is_primary((-chi5(p) * cand[0], -chi5(p) * cand[1])):
        reject("non_primary_gaussian_split")
    if -2 * cand[0] != ap:
        reject("non_primary_gaussian_split")
    if claimed_ap is not None:
        check(ap == claimed_ap, f"ap mismatch at p={p}")
    # Local Euler polynomial reciprocal symmetry p * T^2 * L_p(1 / (p * T)) == L_p(T)
    for t_val in (Fraction(1, 3), Fraction(2, 5), Fraction(-3, 7)):
        lp_t = Fraction(1) - Fraction(ap) * t_val + Fraction(p) * t_val * t_val
        inv_arg = Fraction(1) / (Fraction(p) * t_val)
        lp_inv = Fraction(1) - Fraction(ap) * inv_arg + Fraction(p) * inv_arg * inv_arg
        check(Fraction(p) * t_val * t_val * lp_inv == lp_t, "Euler reciprocal symmetry")
    return ap, cand


def root_number_e5_twist(D):
    check(D != 0 and D % 2 != 0 and D % 5 != 0, "twist D must be coprime to 10")
    sgn = 1 if D > 0 else -1
    r8 = D % 8
    chi2 = 1 if r8 in (1, 7) else -1
    w = -sgn * chi2
    check(w in (1, -1), "root number parity")
    return w


def run_pillar_b1(kills):
    good_primes = [p for p in range(3, 201) if is_prime(p) and p != 5]
    ss_count = 0
    ord_count = 0
    ap_table = {}
    for p in good_primes:
        ap, sp = validate_e5_prime(p)
        ap_table[p] = ap
        if p % 4 == 3:
            ss_count += 1
        else:
            ord_count += 1
            # Verify unique primary associate among {1, -1, i, -i}
            units = [(1, 0), (-1, 0), (0, 1), (0, -1)]
            prim_hits = sum(1 for u in units if gi_is_primary(gi_mul(u, sp)))
            check(prim_hits == 1, f"primary uniqueness at p={p}")

    # Quadratic twist traces against direct point counts on y^2 = x^3 - 25 * D^2 * x
    for D in (3, 7):
        for p in good_primes[:18]:
            if p == D:
                continue
            check(ap_eb(25 * D * D, p) == legendre(D, p) * ap_table[p], "quadratic twist ap")

    # Root numbers w(E_5 x chi_D) in {+1, -1}
    expected_roots = [(1, -1), (-7, 1), (13, 1), (17, -1), (-3, -1), (-11, -1)]
    for D, w_exp in expected_roots:
        check(root_number_e5_twist(D) == w_exp, f"root number twist D={D}")

    # Adversarial kills for Pillar B.1
    kills.append(expect_kill("bad_prime_2", validate_e5_prime, 2))
    kills.append(expect_kill("bad_prime_5", validate_e5_prime, 5))
    kills.append(expect_kill("supersingular_nonzero_trace", validate_e5_prime, 19, None, 4))
    # Naive untwisted primary (-5, 2) at p = 29 fails by sign flip (+10 vs -10)
    check(gi_is_primary((-5, 2)), "(-5, 2) is (2+2i)-primary")
    kills.append(expect_kill("non_primary_gaussian_split", validate_e5_prime, 29, (-5, 2), None))
    return len(good_primes), ss_count, ord_count, ap_table


# --- Pillar B.2: Cyclo12 Dirichlet Character Orthogonality, Weil Converse & Continuation Trap ---

def c12_add(x, y):
    return (x[0] + y[0], x[1] + y[1], x[2] + y[2], x[3] + y[3])


def c12_scale(k, x):
    return (k * x[0], k * x[1], k * x[2], k * x[3])


def c12_mul(x, y):
    p0 = x[0] * y[0]
    p1 = x[0] * y[1] + x[1] * y[0]
    p2 = x[0] * y[2] + x[1] * y[1] + x[2] * y[0]
    p3 = x[0] * y[3] + x[1] * y[2] + x[2] * y[1] + x[3] * y[0]
    p4 = x[1] * y[3] + x[2] * y[2] + x[3] * y[1]
    p5 = x[2] * y[3] + x[3] * y[2]
    p6 = x[3] * y[3]
    return (p0 - p4 - p6, p1 - p5, p2 + p4, p3 + p5)


def c12_conj(x):
    return (x[0] + x[2], x[1], -x[2], -x[1] - x[3])


def c12_root(exp12):
    acc = (1, 0, 0, 0)
    zeta = (0, 1, 0, 0)
    for _ in range(exp12 % 12):
        acc = c12_mul(acc, zeta)
    return acc


def gcd_int(a, b):
    a, b = abs(a), abs(b)
    while b:
        a, b = b, a % b
    return a


def dirichlet_char(q, k, n):
    if gcd_int(n, q) != 1:
        return (0, 0, 0, 0)
    if q == 3:
        e = 0 if n % 3 == 1 else 1
        return c12_root(6 * ((k * e) % 2))
    if q == 4:
        e = 0 if n % 4 == 1 else 1
        return c12_root(6 * ((k * e) % 2))
    if q == 5:
        e = {1: 0, 2: 1, 4: 2, 3: 3}[n % 5]
        return c12_root(3 * ((k * e) % 4))
    if q == 7:
        e = {1: 0, 3: 1, 2: 2, 6: 3, 4: 4, 5: 5}[n % 7]
        return c12_root(2 * ((k * e) % 6))
    if q == 8:
        e1 = 1 if (n % 8) in (3, 7) else 0
        e2 = 1 if (n % 8) in (5, 7) else 0
        return c12_root(6 * (((k % 2) * e1 + ((k // 2) % 2) * e2) % 2))
    if q == 12:
        e1 = 1 if (n % 12) in (5, 11) else 0
        e2 = 1 if (n % 12) in (7, 11) else 0
        return c12_root(6 * (((k % 2) * e1 + ((k // 2) % 2) * e2) % 2))
    raise SystemExit(f"FAIL: unsupported modulus {q}")


def validate_twist_family_uniqueness(q, char_indices):
    coprimes = [a for a in range(1, q) if gcd_int(a, q) == 1]
    for i, a in enumerate(coprimes):
        for b in coprimes[i + 1:]:
            if all(dirichlet_char(q, k, a) == dirichlet_char(q, k, b) for k in char_indices):
                reject("incomplete_twist_aliasing")


def validate_untwisted_odd_positivity(root_num, slope_at_center, claims_two_sided_nonneg):
    if root_num == -1 and claims_two_sided_nonneg and slope_at_center != 0:
        reject("untwisted_odd_rank_positivity")


def validate_quartet_on_critical_line(b_coeff, c_coeff):
    disc = Fraction(b_coeff) * Fraction(b_coeff) - Fraction(4) * Fraction(c_coeff)
    if disc < 0:
        reject("false_positivity_offline_trap")
    return disc


def gr_add(z, w):
    return (z[0] + w[0], z[1] + w[1])


def gr_mul(z, w):
    return (z[0] * w[0] - z[1] * w[1], z[0] * w[1] + z[1] * w[0])


def gr_pow(z, k):
    acc = (Fraction(1), Fraction(0))
    for _ in range(k):
        acc = gr_mul(acc, z)
    return acc


def run_pillar_b2(ap_table, kills):
    moduli = (3, 4, 5, 7, 8, 12)
    totients = {3: 2, 4: 2, 5: 4, 7: 6, 8: 4, 12: 4}
    # Build Hecke trace sequence on [1..200] supported on good primes of E_5
    seq = [0] * 201
    for p, val in ap_table.items():
        seq[p] = val

    orth_pairs = 0
    for q in moduli:
        phi = totients[q]
        validate_twist_family_uniqueness(q, list(range(phi)))
        # Multiplicativity and full dual orthogonality
        for k in range(phi):
            for a in range(2 * q):
                check(dirichlet_char(q, k, a + q) == dirichlet_char(q, k, a), "periodicity")
                for b in range(q):
                    check(dirichlet_char(q, k, a * b) ==
                          c12_mul(dirichlet_char(q, k, a), dirichlet_char(q, k, b)),
                          "multiplicativity")
        for a in range(q):
            for b in range(q):
                acc = (0, 0, 0, 0)
                for k in range(phi):
                    acc = c12_add(acc, c12_mul(dirichlet_char(q, k, a),
                                               c12_conj(dirichlet_char(q, k, b))))
                exp = (phi, 0, 0, 0) if (gcd_int(a, q) == 1 and gcd_int(b, q) == 1 and a == b) else (0, 0, 0, 0)
                check(acc == exp, f"orthogonality mod {q}")
                orth_pairs += 1
        # Weil converse residue-class recovery on E_5 traces up to N = 200
        twisted_sums = []
        for k in range(phi):
            s_k = (0, 0, 0, 0)
            for n in range(1, 201):
                if seq[n]:
                    s_k = c12_add(s_k, c12_scale(seq[n], dirichlet_char(q, k, n)))
            twisted_sums.append(s_k)
        for r in range(1, q):
            if gcd_int(r, q) != 1:
                continue
            avg = (0, 0, 0, 0)
            for k in range(phi):
                avg = c12_add(avg, c12_mul(c12_conj(dirichlet_char(q, k, r)), twisted_sums[k]))
            direct_res = sum(seq[n] for n in range(1, 201) if n % q == r)
            check(avg == (phi * direct_res, 0, 0, 0), f"Weil residue projection mod {q} r={r}")

    # Continuation-over-the-line witness: sigma = 1/4, gamma = 1 -> s_0 = 3/4 + i in Re(s) > 1/2
    sigma = Fraction(1, 4)
    gamma = Fraction(1)
    b_off = Fraction(2) * (gamma * gamma - sigma * sigma)
    c_off = (sigma * sigma + gamma * gamma) ** 2
    check(b_off == Fraction(15, 8) and c_off == Fraction(289, 256), "quartet positive coeffs")
    for z_rat in (Fraction(-3), Fraction(-1, 2), Fraction(0), Fraction(1, 4), Fraction(5, 2)):
        q_val = z_rat ** 4 + b_off * (z_rat ** 2) + c_off
        check(q_val >= Fraction(289, 256) > 0, "strict real-axis positivity")
    for sx in (-1, 1):
        for sy in (-1, 1):
            z0 = (sx * sigma, sy * gamma)
            val = gr_add(gr_add(gr_pow(z0, 4), gr_mul((b_off, Fraction(0)), gr_pow(z0, 2))),
                         (c_off, Fraction(0)))
            check(val == (Fraction(0), Fraction(0)), "off-line complex zero")
    # Critical-line quartet (z^2 + 1)(z^2 + 4) = z^4 + 5 z^2 + 4 passes spectral discriminant >= 0
    disc_on = validate_quartet_on_critical_line(Fraction(5), Fraction(4))
    check(disc_on == Fraction(9), "critical-line discriminant")

    # Adversarial kills for Pillar B.2
    kills.append(expect_kill("incomplete_twist_aliasing", validate_twist_family_uniqueness,
                             5, [0, 2]))
    kills.append(expect_kill("untwisted_odd_rank_positivity", validate_untwisted_odd_positivity,
                             -1, Fraction(289, 256), True))
    kills.append(expect_kill("false_positivity_offline_trap", validate_quartet_on_critical_line,
                             b_off, c_off))
    return orth_pairs


def main():
    kills = []
    w2_count, w3_count = run_pillar_a(kills)
    n_good, n_ss, n_ord, ap_table = run_pillar_b1(kills)
    orth_pairs = run_pillar_b2(ap_table, kills)
    ap_sample = ",".join(f"{p}:{ap_table[p]}" for p in (3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43))
    print(f"PASS_PILLAR_A W2_families={w2_count} W3_families={w3_count} Kummer_Pade_witnesses=5 Vojta_P124_genera=4")
    print(f"PASS_PILLAR_B1 E5_good_primes_le_200={n_good} supersingular={n_ss} ordinary={n_ord}")
    print(f"E5_TRACES_12 {ap_sample}")
    print(f"PASS_PILLAR_B2 moduli=3,4,5,7,8,12 orth_cells={orth_pairs} offline_witness=3/4+i disc_off=-1")
    print("KILLS_CAUGHT " + ",".join(sorted(kills)))


if __name__ == "__main__":
    sys.exit(main())
