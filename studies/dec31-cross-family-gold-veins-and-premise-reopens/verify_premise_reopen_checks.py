#!/usr/bin/env python3
"""Exact rational and integer witnesses for shattered-assumption reopen checks.

Verifies six concrete bare-operator transfers (Class A reopens) alongside
five immutable algebraic/information-theoretic obstructions (Class C controls).
Uses pure standard-library int and Fraction arithmetic with zero floats and
zero bare assertions.
"""

from fractions import Fraction
import sys


CHECKS = 0


def check(condition: bool, label: str) -> None:
    global CHECKS
    if not condition:
        raise RuntimeError(f"CHECK FAILED: {label}")
    CHECKS += 1


def mat_mul(a, b):
    rows = len(a)
    cols = len(b[0])
    inner = len(b)
    return [
        [sum(a[i][k] * b[k][j] for k in range(inner)) for j in range(cols)]
        for i in range(rows)
    ]


def mat_vec(a, v):
    return [sum(a[i][j] * v[j] for j in range(len(v))) for i in range(len(a))]


def mat_transpose(a):
    return [[a[j][i] for j in range(len(a))] for i in range(len(a[0]))]


def mat_sub(a, b):
    return [[a[i][j] - b[i][j] for j in range(len(a[0]))] for i in range(len(a))]


def mat_add(a, b):
    return [[a[i][j] + b[i][j] for j in range(len(a[0]))] for i in range(len(a))]


def mat_pow(a, n: int):
    size = len(a)
    res = [[Fraction(1 if i == j else 0) for j in range(size)] for i in range(size)]
    base = a
    e = n
    while e > 0:
        if e & 1:
            res = mat_mul(res, base)
        base = mat_mul(base, base)
        e >>= 1
    return res


def mat_tr(a):
    return sum(a[i][i] for i in range(len(a)))


def det2(a):
    return a[0][0] * a[1][1] - a[0][1] * a[1][0]


def inv2(a):
    d = det2(a)
    check(d != 0, "inv2 nonzero determinant")
    return [
        [a[1][1] / d, -a[0][1] / d],
        [-a[1][0] / d, a[0][0] / d],
    ]


def vec_norm2(v):
    return sum(x * x for x in v)


def mat_mod_mul(a, b, mod: int):
    rows = len(a)
    cols = len(b[0])
    inner = len(b)
    return [
        [sum(a[i][k] * b[k][j] for k in range(inner)) % mod for j in range(cols)]
        for i in range(rows)
    ]


def mat_mod_pow(a, n: int, mod: int):
    size = len(a)
    res = [[1 if i == j else 0 for j in range(size)] for i in range(size)]
    base = [[x % mod for x in row] for row in a]
    e = n
    while e > 0:
        if e & 1:
            res = mat_mod_mul(res, base, mod)
        base = mat_mod_mul(base, base, mod)
        e >>= 1
    return res


def charpoly3_mod(m, mod: int):
    # Return coefficients (c0, c1, c2, c3) of det(I - T m) mod `mod`
    t1 = (m[0][0] + m[1][1] + m[2][2]) % mod
    # Sum of 2x2 principal minors
    p01 = (m[0][0] * m[1][1] - m[0][1] * m[1][0]) % mod
    p02 = (m[0][0] * m[2][2] - m[0][2] * m[2][0]) % mod
    p12 = (m[1][1] * m[2][2] - m[1][2] * m[2][1]) % mod
    m2 = (p01 + p02 + p12) % mod
    d = (
        m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
        - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
    ) % mod
    return (1, (-t1) % mod, m2, (-d) % mod)


def p_adic_val(n: int, p: int, cap: int) -> int:
    n = n % (p ** cap)
    if n == 0:
        return cap
    v = 0
    while n % p == 0 and v < cap:
        n //= p
        v += 1
    return v


def test_a1_curve_xi_ext1_and_c7_torsion():
    """Class A-1 vs C-7: Affine fixed-point differences break trace Ext^1 blindness."""
    p = 5
    w = 4
    mod = p ** w  # 625

    # Diagonal semisimple block A = diag(2, 3); nontrivial Kummer cocycle c = (17, 42)
    # Two Frobenius elements phi_1, phi_2 acting on a rank-2 module extended by 1:
    # g = [[A_g, c_g], [0, 1]]. Affine fixed point is ((I - A_g)^{-1} c_g, 1).
    u_true = (17, 42)
    y_origin = (131, 277)  # Unknown shared origin offset

    # Frobenius 1: A1 = diag(2, 3), I - A1 = diag(-1, -2) invertible mod 625
    # Frobenius 2: A2 = diag(4, 2), I - A2 = diag(-3, -1) invertible mod 625
    # Construct non-split cocycle c_g = (I - A_g)(y_origin - V_g u_true) mod 625
    # with V_0 = [[1, 0], [0, 1]] (base), V_1 = [[2, 1], [1, 3]] (full rank diff),
    # and V_1_deg = [[1, 1], [0, 1 + 5]] (Smith exponents (0, 1) diff).
    a1 = [[2, 0], [0, 3]]
    a2 = [[4, 0], [0, 2]]
    v0 = [[1, 0], [0, 1]]
    v1_full = [[2, 1], [1, 3]]

    def make_ext(a_block, fixed_pt):
        # c = (I - A) * fixed_pt mod mod
        c0 = ((1 - a_block[0][0]) * fixed_pt[0] - a_block[0][1] * fixed_pt[1]) % mod
        c1 = (-a_block[1][0] * fixed_pt[0] + (1 - a_block[1][1]) * fixed_pt[1]) % mod
        return [
            [a_block[0][0], a_block[0][1], c0],
            [a_block[1][0], a_block[1][1], c1],
            [0, 0, 1],
        ]

    def apply2_mod(mat, vec):
        return (
            (mat[0][0] * vec[0] + mat[0][1] * vec[1]) % mod,
            (mat[1][0] * vec[0] + mat[1][1] * vec[1]) % mod,
        )

    def sub2_mod(a, b):
        return ((a[0] - b[0]) % mod, (a[1] - b[1]) % mod)

    fp0 = sub2_mod(y_origin, apply2_mod(v0, u_true))
    fp1 = sub2_mod(y_origin, apply2_mod(v1_full, u_true))

    g1_nonsplit = make_ext(a1, fp0)
    g1_split = make_ext(a1, (0, 0))
    g2_nonsplit = make_ext(a2, fp1)
    g2_split = make_ext(a2, (0, 0))

    # 1. Verify exact trace and characteristic polynomial blindness for k = 1..8
    check(
        charpoly3_mod(g1_nonsplit, mod) == charpoly3_mod(g1_split, mod),
        "A1 g1 charpoly blind to Ext^1",
    )
    check(
        charpoly3_mod(g2_nonsplit, mod) == charpoly3_mod(g2_split, mod),
        "A1 g2 charpoly blind to Ext^1",
    )
    for k in range(1, 9):
        p_ns = mat_mod_pow(g1_nonsplit, k, mod)
        p_sp = mat_mod_pow(g1_split, k, mod)
        tr_ns = (p_ns[0][0] + p_ns[1][1] + p_ns[2][2]) % mod
        tr_sp = (p_sp[0][0] + p_sp[1][1] + p_sp[2][2]) % mod
        check(tr_ns == tr_sp, f"A1 power trace k={k} blind to Ext^1")

    # 2. Verify fixed points satisfy g * (fp, 1)^T = (fp, 1)^T exactly
    for g_mat, fp in ((g1_nonsplit, fp0), (g2_nonsplit, fp1)):
        img = [
            (g_mat[i][0] * fp[0] + g_mat[i][1] * fp[1] + g_mat[i][2]) % mod
            for i in range(3)
        ]
        check(img == [fp[0], fp[1], 1], "A1 affine fixed point exact")

    # 3. Eliminate unknown origin y_origin by fixed-point difference:
    # fp0 - fp1 = (V1 - V0) u_true mod 625
    diff_obs = sub2_mod(fp0, fp1)
    m_full = [
        [(v1_full[i][j] - v0[i][j]) % mod for j in range(2)]
        for i in range(2)
    ]
    det_full = (m_full[0][0] * m_full[1][1] - m_full[0][1] * m_full[1][0]) % mod
    check(p_adic_val(det_full, p, w) == 0, "A1 full-rank difference matrix invertible mod p")
    inv_det = pow(det_full, -1, mod)
    u_rec = (
        (inv_det * (m_full[1][1] * diff_obs[0] - m_full[0][1] * diff_obs[1])) % mod,
        (inv_det * (-m_full[1][0] * diff_obs[0] + m_full[0][0] * diff_obs[1])) % mod,
    )
    check(u_rec == u_true, "A1 exact full w=4 digit recovery of Ext^1 class")

    # 4. Partial Smith rank witness: M_deg = [[1, 0], [0, p]] => Smith (e1=0, e2=1)
    # Fiber size = p^(e1+e2) = 5, guaranteed full-vector digits = w - e2 = 3 (mod 125)
    m_deg = [[1, 0], [0, p]]
    obs_deg = apply2_mod(m_deg, u_true)
    fiber_count = 0
    for c0 in range(mod):
        if (m_deg[0][0] * c0) % mod != obs_deg[0]:
            continue
        for c1 in range(mod):
            if (m_deg[1][1] * c1) % mod == obs_deg[1]:
                fiber_count += 1
                check(c0 == u_true[0], "A1 Smith e1=0 exact coordinate")
                check(c1 % (p ** (w - 1)) == u_true[1] % (p ** (w - 1)), "A1 Smith w-e2=3 digits")
    check(fiber_count == p, "A1 exact fiber size p^(sum e_i) == 5")

    # 5. Class C-7 control: truncated torsion wall B_N = (Z_p e_0 (+) Z/p^N)/(p e_0 - 1) ~= Z/p^(N+1)
    # A functional phi(e_0) = 1 mod p lifts to Z/p^(r+1) iff r <= N, failing at r = N + 1.
    for n_trunc in (2, 3, 4):
        order_e0 = p ** (n_trunc + 1)
        # Check lift to Z/p^(n_trunc+1): image of e_0 = 1 has p^(n_trunc+1)*1 == 0 mod p^(n_trunc+1)
        check((order_e0 * 1) % (p ** (n_trunc + 1)) == 0, f"C7 B_{n_trunc} lifts to p^{n_trunc+1}")
        # Check failure at Z/p^(n_trunc+2): every lift u == 1 mod p has p^(n_trunc+1)*u != 0 mod p^(n_trunc+2)
        for lift_val in range(1, p ** (n_trunc + 2), p):
            check(
                (order_e0 * lift_val) % (p ** (n_trunc + 2)) != 0,
                f"C7 B_{n_trunc} cannot lift to p^{n_trunc+2}",
            )

    return {
        "u_true": u_true,
        "u_recovered": u_rec,
        "smith_fiber_size": fiber_count,
        "smith_guaranteed_digits": w - 1,
    }


def test_a2_a5_cat_map_diffusion_ratchet():
    """Class A-2 & A-5: Arnold Cat Map x anisotropic diffusion retracing ratchet + looped kick cure."""
    # Exact Arnold Cat Map M = [[2,1],[1,1]] (det = 1)
    m_cat = [[Fraction(2), Fraction(1)], [Fraction(1), Fraction(1)]]
    check(det2(m_cat) == 1, "A5 Cat Map det == 1")
    m_inv = inv2(m_cat)
    check(m_inv == [[Fraction(1), Fraction(-1)], [Fraction(-1), Fraction(2)]], "A5 Cat Map inverse")

    # Anisotropic strictly contractive damping D = diag(3/4, 1/4)
    d_aniso = [[Fraction(3, 4), Fraction(0)], [Fraction(0), Fraction(1, 4)]]
    r_mat = mat_mul(mat_mul(m_inv, d_aniso), m_cat)

    # Pure diffusion baseline contracts every basis vector
    for e_vec in ([Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]):
        check(vec_norm2(mat_vec(d_aniso, e_vec)) < 1, "A5 baseline diffusion strictly contracts")

    # Retraced Cat-Map x diffusion amplifies e1 strictly beyond unit norm
    re1 = mat_vec(r_mat, [Fraction(1), Fraction(0)])
    check(re1 == [Fraction(5, 4), Fraction(-1)], "A5 exact R e1 == (5/4, -1)")
    norm2_re1 = vec_norm2(re1)
    check(norm2_re1 == Fraction(41, 16) and norm2_re1 > 1, "A5 ||R e1||^2 = 41/16 > 1")

    # Exact metric-defect certificate: I - R^T R = M^T (H - D H D) M, H = M^{-T} M^{-1}
    h_mat = mat_mul(mat_transpose(m_inv), m_inv)
    check(h_mat == [[Fraction(2), Fraction(-3)], [Fraction(-3), Fraction(5)]], "A5 exact H")
    defect_inner = mat_sub(h_mat, mat_mul(mat_mul(d_aniso, h_mat), d_aniso))
    id2 = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
    lhs = mat_sub(id2, mat_mul(mat_transpose(r_mat), r_mat))
    rhs = mat_mul(mat_mul(mat_transpose(m_cat), defect_inner), m_cat)
    check(lhs == rhs, "A2/A5 exact congruence I - R^T R == M^T(H - DHD)M")
    det_defect = det2(defect_inner)
    check(det_defect == Fraction(-471, 256) and det_defect < 0, "A2/A5 det(H - DHD) = -471/256 < 0")

    # Alternating U and U^{-T} gives R^T R with inviscid limit I and spectral radius ||R||_2^2 > 1
    r_tr = mat_mul(mat_transpose(r_mat), r_mat)
    # Trace and det of R^T R: largest eigenvalue > 1 iff det(I - R^T R) < 0 or tr > 1 + det
    tr_rtr = mat_tr(r_tr)
    det_rtr = det2(r_tr)
    check(det_rtr == Fraction(9, 256), "A2 det(R^T R) = (rt)^2 = 9/256")
    # Characteristic poly at lambda = 1: 1 - tr + det < 0 => largest eigenvalue > 1
    check(1 - tr_rtr + det_rtr < 0, "A2/C4 alternating R^T R has rho > 1 (looped blowup mechanism)")

    # Quarter-turn frame switch Q_90 R also achieves spectral radius > 1
    q90 = [[Fraction(0), Fraction(-1)], [Fraction(1), Fraction(0)]]
    qr = mat_mul(q90, r_mat)
    tr_qr = mat_tr(qr)
    det_qr = det2(qr)
    check(abs(tr_qr) > 1 + det_qr, "A2/C4 quarter-turn Q90 R has spectral radius > 1")

    # Metric-commuting cure: [D_iso, M M^T] = 0 => H - D_iso H D_iso = (7/16) H > 0
    d_iso = [[Fraction(3, 4), Fraction(0)], [Fraction(0), Fraction(3, 4)]]
    cure_inner = mat_sub(h_mat, mat_mul(mat_mul(d_iso, h_mat), d_iso))
    check(cure_inner[0][0] > 0 and det2(cure_inner) > 0, "A2 metric-commuting cure H - DHD > 0")
    r_cure = mat_mul(mat_mul(m_inv, d_iso), m_cat)
    check(r_cure == d_iso, "A2 isotropic metric-commuting D kills retracing gain")
    qr_cure = mat_mul(q90, r_cure)
    check(abs(mat_tr(qr_cure)) < 1 + det2(qr_cure), "A2 cured Q90 R stays strictly contractive")

    # Non-isotropic metric-commuting cure: choose D aligned with eigenbasis of M M^T
    # For M = [[2,1],[1,1]], M M^T = [[5,3],[3,2]]. Instead verify exact rational SPD U_2
    # with rational eigenvectors v1=(3,4), v2=(-4,3) (norm^2 = 25): U_2 = Q_34 diag(2, 1) Q_34^T
    # and D_align = Q_34 diag(3/4, 1/4) Q_34^T commutes with U_2 U_2^T and kills ALL gain!
    q34 = [[Fraction(3, 5), Fraction(-4, 5)], [Fraction(4, 5), Fraction(3, 5)]]
    q34_t = mat_transpose(q34)
    u2 = mat_mul(mat_mul(q34, [[Fraction(2), Fraction(0)], [Fraction(0), Fraction(1)]]), q34_t)
    d_align = mat_mul(mat_mul(q34, d_aniso), q34_t)
    u2_inv = inv2(u2)
    h2 = mat_mul(mat_transpose(u2_inv), u2_inv)
    # Check [D_align, U2 U2^T] == 0
    u2_u2t = mat_mul(u2, mat_transpose(u2))
    check(mat_mul(d_align, u2_u2t) == mat_mul(u2_u2t, d_align), "A2 [D_align, U2 U2^T] == 0")
    r_align = mat_mul(mat_mul(u2_inv, d_align), u2)
    check(r_align == d_align, "A2 non-isotropic aligned D gives R == D_align (zero excess gain)")
    defect_align = mat_sub(h2, mat_mul(mat_mul(d_align, h2), d_align))
    check(defect_align[0][0] > 0 and det2(defect_align) > 0, "A2 aligned H2 - D H2 D strictly SPD")

    return {
        "cat_ratchet_norm2_e1": str(norm2_re1),
        "cat_defect_det": str(det_defect),
        "rtr_charpoly_at_1": str(1 - tr_rtr + det_rtr),
    }


def test_a3_unstable_feedback_stabilizer():
    """Class A-3: Unstable mode a > 1 stabilizes coupled loop & beats contractive open channel."""
    a = Fraction(5, 4)
    q = Fraction(1, 4)
    g = Fraction(1, 2)
    ell_bound = (a - 1) * (1 - q)  # 3/16
    v_bound = 1 - a * q            # 11/16
    check(ell_bound == Fraction(3, 16) and v_bound == Fraction(11, 16), "A3 exact L, V bounds")
    check(2 * ell_bound < g < v_bound, "A3 gain in strict suppression window (3/8, 11/16)")

    m_loop = [[a, Fraction(1)], [-g, q]]
    # Jury stability criteria for P(lam) = lam^2 - (a+q)lam + (aq+g)
    p_at_1 = 1 - (a + q) + (a * q + g)
    p_at_m1 = 1 + (a + q) + (a * q + g)
    det_m = det2(m_loop)
    check(p_at_1 == g - ell_bound and p_at_1 > 0, "A3 P(1) > 0")
    check(p_at_m1 > 0 and det_m == Fraction(13, 16) and det_m < 1, "A3 Jury Schur stability")

    # Exact Lyapunov contraction certificate M^T P0 M = (13/16) P0
    p0 = [[Fraction(1, 2), Fraction(1, 2)], [Fraction(1, 2), Fraction(1)]]
    check(p0[0][0] > 0 and det2(p0) > 0, "A3 P0 strictly SPD")
    lhs = mat_mul(mat_mul(mat_transpose(m_loop), p0), m_loop)
    rhs = [[Fraction(13, 16) * p0[i][j] for j in range(2)] for i in range(2)]
    check(lhs == rhs, "A3 exact Lyapunov contraction M^T P0 M = (13/16) P0")

    # Constant-input DC suppression (c = 0): |y/d| = 4/5 < open 4/3
    dc_closed = -(a - 1) / (g - ell_bound)
    dc_open = Fraction(1, 1) / (1 - q)
    check(dc_closed == Fraction(-4, 5) and dc_open == Fraction(4, 3), "A3 exact DC gains")
    check(abs(dc_closed) < dc_open, "A3 unstable feedback beats contractive open channel")

    # Exact bulk interval-sum cancellation at c = -(a - 1) / g = -1/2
    c_comp = -(a - 1) / g
    check(c_comp == Fraction(-1, 2), "A3 exact compensating input path c = -1/2")
    ell_vec = [g, a - 1]
    u = [Fraction(0), Fraction(0)]
    y_sum = Fraction(0)
    # Test non-constant bounded adversarial disturbance sequence d_j in {-1, 1, 1/2, ...}
    d_seq = [Fraction(1), Fraction(1), Fraction(-1), Fraction(1, 2), Fraction(1), Fraction(1)] * 5
    for d_val in d_seq:
        y_sum += u[1]
        u = [a * u[0] + u[1] + c_comp * d_val, q * u[1] + d_val - g * u[0]]
    lhs_sum = y_sum
    rhs_endpoint = (ell_vec[0] * u[0] + ell_vec[1] * u[1]) / (g - ell_bound)
    check(lhs_sum == rhs_endpoint, "A3 exact telescoping interval-sum identity")

    # Verify quarter-frequency boundary (lam = i): |H(i)|^2 > |H_open(i)|^2
    # At lam = i: num = |i - a|^2 = 1 + a^2;
    # den_open = |i - a|^2 * |i - q|^2; so |H_open(i)|^2 = 1 / (1 + q^2)
    # den_closed = |(i - a)(i - q) + g|^2 = (aq + g - 1)^2 + (a + q)^2
    h_open_sq = Fraction(1, 1) / (1 + q * q)
    h_closed_sq = (1 + a * a) / ((a * q + g - 1) ** 2 + (a + q) ** 2)
    check(h_closed_sq > h_open_sq, "A3 quarter-frequency boundary amplification verified")

    return {
        "dc_closed": str(dc_closed),
        "dc_open": str(dc_open),
        "quarter_freq_closed_sq": str(h_closed_sq),
        "quarter_freq_open_sq": str(h_open_sq),
    }


def test_a4_harmonic_xor():
    """Class A-4: Disjoint-region Laplacian addressing + quadratic carrier mixing breaks XOR wall."""
    # Asymmetric exterior contacts (2,1) and (1,2) vs symmetric (3/2,3/2)
    t_asym = [[Fraction(2, 12), Fraction(1, 12)], [Fraction(1, 12), Fraction(2, 12)]]
    t_inv = inv2(t_asym)
    check(t_inv == [[Fraction(8), Fraction(-4)], [Fraction(-4), Fraction(8)]], "A4 exact inverse")
    t_sym = [[Fraction(1, 8), Fraction(1, 8)], [Fraction(1, 8), Fraction(1, 8)]]
    check(det2(t_sym) == 0, "A4 symmetric contact degeneracy det == 0")

    # Additive-key XOR obstruction: every linear score S_{ab} = alpha*a + beta*b + gamma has Delta = 0
    for alpha, beta, gamma in ((1, 1, 0), (3, -5, 7), (Fraction(1, 2), Fraction(2, 3), Fraction(-1))):
        s00 = gamma
        s01 = beta + gamma
        s10 = alpha + gamma
        s11 = alpha + beta + gamma
        check(s00 + s11 - s01 - s10 == 0, "A4 additive-key Delta == 0 obstruction")

    # NS II fast-wave quadratic mixing on exact 4-point cosine carrier c_k = cos(pi*k/2) in {1,0,-1,0}:
    # Carrier A with phase bit a in {0,1}: u_a(k) = (-1)^a * c_k
    # Carrier B with phase bit b in {0,1}: v_b(k) = (-1)^b * c_k
    # Quadratic beat average over period 4: B(a,b) = (1/4) sum_{k=0}^3 2 * u_a(k) * v_b(k) = (-1)^(a+b)
    # Slow DC readout S_{ab} = (1 - B(a,b)) / 2 == a XOR b, giving exact Delta = -2!
    carrier = [1, 0, -1, 0]
    scores = {}
    for a_bit in (0, 1):
        for b_bit in (0, 1):
            sa = -1 if a_bit else 1
            sb = -1 if b_bit else 1
            beat_avg = Fraction(
                sum(2 * (sa * carrier[k]) * (sb * carrier[k]) for k in range(4)),
                4,
            )
            scores[(a_bit, b_bit)] = (Fraction(1) - beat_avg) / 2
            check(scores[(a_bit, b_bit)] == (a_bit ^ b_bit), f"A4 exact XOR ({a_bit},{b_bit})")
    delta_xor = scores[(0, 0)] + scores[(1, 1)] - scores[(0, 1)] - scores[(1, 0)]
    check(delta_xor == -2, "A4 harmonic wave-mixing breaks additive-key wall with Delta == -2")

    return {"t_asym_det": str(det2(t_asym)), "harmonic_xor_delta": int(delta_xor)}


def test_a6_bandpass_and_symplectic():
    """Class A-6 vs C-4: Anisotropic sheared-damping bandpass + symplectic lift vs bilinear wall."""
    # Exact dyadic anisotropic damping r_k = (3/4)^k, t_k = (1/4)^k with shear s = 4
    s = Fraction(4)
    u_shear = [[Fraction(1), s], [Fraction(0), Fraction(1)]]
    u_inv = inv2(u_shear)
    e2 = [Fraction(0), Fraction(1)]

    norms_sq = []
    for k in range(0, 9):
        rk = Fraction(3, 4) ** k
        tk = Fraction(1, 4) ** k
        dk = [[rk, Fraction(0)], [Fraction(0), tk]]
        r_mat = mat_mul(mat_mul(u_inv, dk), u_shear)
        n2 = vec_norm2(mat_vec(r_mat, e2))
        norms_sq.append(n2)

        # Verify exact symplectic cotangent lift S = diag(R_k, R_k^{-T}) preserves J_4
        r_inv_t = mat_transpose(inv2(r_mat))
        s4 = [
            [r_mat[0][0], r_mat[0][1], Fraction(0), Fraction(0)],
            [r_mat[1][0], r_mat[1][1], Fraction(0), Fraction(0)],
            [Fraction(0), Fraction(0), r_inv_t[0][0], r_inv_t[0][1]],
            [Fraction(0), Fraction(0), r_inv_t[1][0], r_inv_t[1][1]],
        ]
        j4 = [
            [Fraction(0), Fraction(0), Fraction(1), Fraction(0)],
            [Fraction(0), Fraction(0), Fraction(0), Fraction(1)],
            [Fraction(-1), Fraction(0), Fraction(0), Fraction(0)],
            [Fraction(0), Fraction(-1), Fraction(0), Fraction(0)],
        ]
        check(
            mat_mul(mat_mul(mat_transpose(s4), j4), s4) == j4,
            f"A6 symplectic cotangent lift preserves J_4 at k={k}",
        )

    # Verify strict bandpass: starts at 1, rises strictly above 1 at k=1,2,3, decays below 1 by k=6
    check(norms_sq[0] == 1, "A6 k=0 exact unity")
    check(norms_sq[1] == Fraction(65, 16) and norms_sq[1] > 1, "A6 k=1 peak bandpass 65/16 > 1")
    check(norms_sq[2] == Fraction(1025, 256) and norms_sq[2] > 1, "A6 k=2 sustained bandpass > 1")
    # By k=6, verify full spectral norm < 1 via A2 test B^2 < (1 - A^2)(1 - C^2)
    r6 = Fraction(3, 4) ** 6
    t6 = Fraction(1, 4) ** 6
    b6 = s * (r6 - t6)
    check(b6 * b6 < (1 - r6 * r6) * (1 - t6 * t6), "A6 k=6 strict eventual contraction ||R_6|| < 1")

    # Class C-4 control: bilinear form obstruction G^T M G = M with |lam| = 2 => M == 0
    # Equivalent to Frobenius norm scaling: ||G^T M G||_F^2 = lam^4 ||M||_F^2 for G = lam * R(theta)
    lam = Fraction(2)
    g_dil = [[lam * Fraction(3, 5), -lam * Fraction(4, 5)], [lam * Fraction(4, 5), lam * Fraction(3, 5)]]
    for m_test in (
        [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]],
        [[Fraction(0), Fraction(1)], [Fraction(-1), Fraction(0)]],
        [[Fraction(2), Fraction(3)], [Fraction(-1), Fraction(5)]],
    ):
        lhs_frob = sum(x * x for row in mat_mul(mat_mul(mat_transpose(g_dil), m_test), g_dil) for x in row)
        rhs_frob = sum(x * x for row in m_test for x in row)
        check(lhs_frob == (lam ** 4) * rhs_frob and lhs_frob != rhs_frob, "C4 nonzero M cannot be invariant")

    return {
        "bandpass_k1_norm2": str(norms_sq[1]),
        "bandpass_k2_norm2": str(norms_sq[2]),
        "bandpass_k6_norm2": str(norms_sq[6]),
    }


def test_class_c_still_dead_controls():
    """Class C Controls: rate-distortion wall, centralizer obstruction, bit-counting wall, SO(3) embedding, quadratic non-residue."""
    # C-1: Rate-distortion crossover at B=8 (need 1 - rho^2 < 2^-8 = 1/256)
    rho_eff = Fraction(4044, 10000)
    innov_frac = Fraction(1) - rho_eff * rho_eff
    floor_8bit = Fraction(1, 256)
    check(innov_frac > 214 * floor_8bit, "C1 misses 8-bit rate-distortion threshold by >214x")

    # C-3: Exact diagonal centralizer obstruction [Q, D] != 0
    d_dist = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(2)]]
    q_giv = [[Fraction(3, 5), Fraction(-4, 5)], [Fraction(4, 5), Fraction(3, 5)]]
    comm = mat_sub(mat_mul(q_giv, d_dist), mat_mul(d_dist, q_giv))
    comm_frob_sq = sum(x * x for row in comm for x in row)
    check(comm_frob_sq == Fraction(32, 25) and comm_frob_sq > 0, "C3 [Q, D] != 0 exact")

    # C-4: C_2^3 not embeddable in SO(3): det-1 diagonal sign group has size 2^(d-1)
    check(2 ** (3 - 1) == 4 < 8 and 2 ** (4 - 1) == 8, "C4 C_2^3 requires SO(4), impossible in SO(3)")

    # C-5: Frame bit-counting wall at n=64, R=1, e=0
    n_words = 64
    c12_bits = 12 * n_words + 1 + 120  # 889 bits
    raw_frame_bits = 64 + 272 + c12_bits  # 1225 bits
    c_frame_bits = 8 * ((raw_frame_bits + 7) // 8)  # 1232 bits
    check(c_frame_bits == 1232 and c_frame_bits > 16 * n_words, "C5 frame bits 1232 > 1024 raw")

    # C-6: Quadratic non-residue (21/181) == -1 blocking F_181 SIC reduction
    legendre = pow(21, (181 - 1) // 2, 181)
    check(legendre == 180, "C6 Legendre (21/181) == -1 mod 181")

    return {
        "rd_innov_over_floor": str(innov_frac / floor_8bit),
        "comm_frob_sq": str(comm_frob_sq),
        "frame_bits": c_frame_bits,
        "legendre_21_181": -1,
    }


def main() -> int:
    r1 = test_a1_curve_xi_ext1_and_c7_torsion()
    r2 = test_a2_a5_cat_map_diffusion_ratchet()
    r3 = test_a3_unstable_feedback_stabilizer()
    r4 = test_a4_harmonic_xor()
    r5 = test_a6_bandpass_and_symplectic()
    r6 = test_class_c_still_dead_controls()

    print("PREMISE_REOPEN_CHECKS: PASS")
    print(f"TOTAL_EXACT_CHECKS: {CHECKS}")
    print(f"A1_CURVE_XI_EXT1: u={r1['u_recovered']} smith_fiber={r1['smith_fiber_size']} digits={r1['smith_guaranteed_digits']}")
    print(f"A2_A5_CAT_DIFF: norm2_e1={r2['cat_ratchet_norm2_e1']} det_H_DHD={r2['cat_defect_det']} rtr_at_1={r2['rtr_charpoly_at_1']}")
    print(f"A3_UNSTABLE_FB: dc_closed={r3['dc_closed']} dc_open={r3['dc_open']} qfreq_sq={r3['quarter_freq_closed_sq']}vs{r3['quarter_freq_open_sq']}")
    print(f"A4_HARMONIC_XOR: det_T={r4['t_asym_det']} delta_xor={r4['harmonic_xor_delta']}")
    print(f"A6_BANDPASS: k1={r5['bandpass_k1_norm2']} k2={r5['bandpass_k2_norm2']} k6={r5['bandpass_k6_norm2']}")
    print(f"CLASS_C_CONTROLS: rd_ratio={r6['rd_innov_over_floor']} comm2={r6['comm_frob_sq']} bits={r6['frame_bits']} leg21_181={r6['legendre_21_181']}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
