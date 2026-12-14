"""Exact-operator bridge: CHALICE (arXiv:2612.04850), ZenMargin (arXiv:2611.39144),
and Wilkinson-tube discriminant distance Delta_margin = z_(1) - z_(2).

Pure fractions.Fraction arithmetic (zero floats, zero bare asserts).
Verifies exact coincidence regimes, bidirectional strict-tightness separations,
Class-I DC-offset gauge invariance, gap-damped distractor absorption, the
strict Lemma 1 superset chain, and explicit rational failure counterexamples.
"""

from __future__ import annotations

from fractions import Fraction


class BridgeError(RuntimeError):
    """Raised when any exact-operator theorem or counterexample check fails."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise BridgeError(msg)


# =============================================================================
# Pure-Fraction Linear Algebra Helpers
# =============================================================================

def vec_dot(u: tuple[Fraction, ...], v: tuple[Fraction, ...]) -> Fraction:
    require(len(u) == len(v), "dimension mismatch in dot")
    return sum((a * b for a, b in zip(u, v)), Fraction(0))


def vec_norm2_sq(u: tuple[Fraction, ...]) -> Fraction:
    return sum((a * a for a in u), Fraction(0))


def mat_vec(M: tuple[tuple[Fraction, ...], ...], v: tuple[Fraction, ...]) -> tuple[Fraction, ...]:
    return tuple(vec_dot(row, v) for row in M)


def quad_form(d: tuple[Fraction, ...], M: tuple[tuple[Fraction, ...], ...]) -> Fraction:
    return vec_dot(d, mat_vec(M, d))


def mat_inf_norm(M: tuple[tuple[Fraction, ...], ...]) -> Fraction:
    return max((sum((abs(x) for x in row), Fraction(0)) for row in M), default=Fraction(0))


def coord_abs_quad_bound(d: tuple[Fraction, ...], E: tuple[tuple[Fraction, ...], ...]) -> Fraction:
    n = len(d)
    total = Fraction(0)
    for i in range(n):
        for j in range(n):
            total += abs(E[i][j]) * abs(d[i]) * abs(d[j])
    return total


def is_psd_2x2(M: tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]]) -> bool:
    """Sylvester exact PSD test for a symmetric 2x2 rational matrix."""
    require(M[0][1] == M[1][0], "matrix must be symmetric")
    a, b, d = M[0][0], M[0][1], M[1][1]
    return a >= 0 and d >= 0 and (a * d - b * b >= 0)


def verify_sym_2x2_spectral_norm_exact(
    E: tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]], rho: Fraction
) -> None:
    """Certify ||E||_2 <= rho (and exact equality via witness) purely in Q via PSD check:
    ||E||_2 <= rho  <=>  rho I - E >= 0  AND  rho I + E >= 0.
    """
    require(rho >= 0, "spectral bound must be non-negative")
    plus_m = ((rho + E[0][0], E[0][1]), (E[1][0], rho + E[1][1]))
    minus_m = ((rho - E[0][0], -E[0][1]), (-E[1][0], rho - E[1][1]))
    require(is_psd_2x2(plus_m) and is_psd_2x2(minus_m), f"||E||_2 <= {rho} failed PSD check")


# =============================================================================
# Part A: CHALICE Safe Screening (arXiv:2612.04850, Appendix B.5 Thm 1, Eq. C.5.1-C.5.3)
# =============================================================================

def verify_chalice_bridge() -> dict[str, object]:
    """Verify CHALICE Theorem 1 Eq. C.5.3, its Wilkinson-tube isomorphism,
    bidirectional tightness separations, asymmetric-E spectral-radius trap,
    and false-accept guard counterexample.
    """
    # 1. Exact quadratic cancellation identity:
    #    Delta F_P(d) = 2 d^T r_s + d^T P d,  ~Delta F(d) = 2 d^T r_s + d^T ~P d
    #    => Delta F_P(d) - ~Delta F(d) = d^T (P - ~P) d = d_A^T E_{AA} d_A.
    P = (
        (Fraction(10), Fraction(4), Fraction(1)),
        (Fraction(4), Fraction(7), Fraction(-2)),
        (Fraction(1), Fraction(-2), Fraction(5)),
    )
    P_tilde = (
        (Fraction(7), Fraction(0), Fraction(1)),
        (Fraction(0), Fraction(10), Fraction(-2)),
        (Fraction(1), Fraction(-2), Fraction(5)),
    )
    E_full = tuple(
        tuple(P[i][j] - P_tilde[i][j] for j in range(3)) for i in range(3)
    )
    # Active support A = {0, 1}; E_AA = [[3, 4], [4, -3]] has exact eigenvalues +5, -5.
    E_AA = ((E_full[0][0], E_full[0][1]), (E_full[1][0], E_full[1][1]))
    require(E_AA == ((Fraction(3), Fraction(4)), (Fraction(4), Fraction(-3))), "E_AA mismatch")
    rho_A = Fraction(5)
    verify_sym_2x2_spectral_norm_exact(E_AA, rho_A)
    # Eigenvector witness v = (2, 1): E_AA v = (10, 5) = 5 v => ||E_AA||_2 == 5 EXACT.
    eig_v = (Fraction(2), Fraction(1))
    require(mat_vec(E_AA, eig_v) == (Fraction(10), Fraction(5)), "eigenvector check failed")

    r_s = (Fraction(-6), Fraction(-5), Fraction(3))
    eps = Fraction(1)
    # Move d supported on A = {0, 1}: d = (1, 1, 0)
    d_full = (Fraction(1), Fraction(1), Fraction(0))
    d_A = (Fraction(1), Fraction(1))

    delta_f_exact = Fraction(2) * vec_dot(d_full, r_s) + quad_form(d_full, P)
    delta_f_sur = Fraction(2) * vec_dot(d_full, r_s) + quad_form(d_full, P_tilde)
    diff_exact = delta_f_exact - delta_f_sur
    diff_sub = quad_form(d_A, E_AA)
    require(diff_exact == diff_sub == Fraction(8), "quadratic cancellation failed")

    # 2. Envelope hierarchy on d_A = (1, 1):
    #    exact = 8 < spectral = 5*2 = 10 < coord_abs = 14 == Gershgorin = 7*2 = 14.
    b_spec = rho_A * vec_norm2_sq(d_A)
    b_abs = coord_abs_quad_bound(d_A, E_AA)
    b_gersh = mat_inf_norm(E_AA) * vec_norm2_sq(d_A)
    require(
        abs(diff_exact) == Fraction(8)
        and b_spec == Fraction(10)
        and b_abs == Fraction(14)
        and b_gersh == Fraction(14),
        "CHALICE spectral-beats-coord witness mismatch",
    )
    require(abs(diff_exact) < b_spec < b_abs == b_gersh, "ordering check failed")

    # Wilkinson-tube isomorphism on threshold tau = -eps = -1:
    # Surrogate margin to threshold: m_sur = -eps - ~Delta F(d)
    # Here ~Delta F(d) = 2*(-11) + (7 + 10) = -22 + 17 = -5; exact Delta F_P = -5 + 8 = +3 > -1.
    # For a shifted linear term r_s2 = (-8, -8, 0): ~Delta F = -32 + 17 = -15, m_sur = 14.
    # Better: pick ~Delta F = -12 => m_sur = -1 - (-12) = 11:
    #   b_spec = 10 < m_sur = 11 < 14 = b_abs = b_gersh.
    # So CHALICE spectral CERTIFIES safe accept (~Delta F + b_spec = -2 < -1),
    # whereas coordinate-abs & Gershgorin leave the move in the ambiguous tube (-12 + 14 = +2 >= -1)!
    r_s_sep = (Fraction(-19, 2), Fraction(-5, 1), Fraction(0))
    # 2 * (-19/2 - 5) = -29; +17 = -12
    df_sur_sep = Fraction(2) * vec_dot(d_full, r_s_sep) + quad_form(d_full, P_tilde)
    df_ex_sep = Fraction(2) * vec_dot(d_full, r_s_sep) + quad_form(d_full, P)
    m_sur_sep = -eps - df_sur_sep
    require(df_sur_sep == Fraction(-12) and df_ex_sep == Fraction(-4) and m_sur_sep == Fraction(11), "sep witness mismatch")
    require(df_sur_sep + b_spec < -eps, "CHALICE spectral must certify accept")
    require(df_sur_sep + b_abs >= -eps, "coord-abs must be ambiguous")
    require(df_ex_sep < -eps, "certified accept must hold on exact Delta F_P")

    # 3. Sharp coincidence: d_A = eig_v = (2, 1) attains exact equality |d^T E d| == rho_A ||d||^2 = 25.
    coinc_exact = abs(quad_form(eig_v, E_AA))
    coinc_spec = rho_A * vec_norm2_sq(eig_v)
    require(coinc_exact == coinc_spec == Fraction(25), "sharp spectral coincidence failed")

    # 4. Opposite strict separation (coordinate-abs strictly tighter than spectral!):
    #    E_diag = diag(10, 1), ||E_diag||_2 = 10, d_low = (1, 5):
    #    exact = coord_abs = 35 < spectral = 10 * 26 = 260.
    E_diag = ((Fraction(10), Fraction(0)), (Fraction(0), Fraction(1)))
    rho_diag = Fraction(10)
    verify_sym_2x2_spectral_norm_exact(E_diag, rho_diag)
    d_low = (Fraction(1), Fraction(5))
    exact_low = abs(quad_form(d_low, E_diag))
    abs_low = coord_abs_quad_bound(d_low, E_diag)
    spec_low = rho_diag * vec_norm2_sq(d_low)
    require(exact_low == Fraction(35) and abs_low == Fraction(35) and spec_low == Fraction(260), "opposite separation mismatch")
    require(exact_low == abs_low < spec_low, "coord-abs must strictly beat spectral on low-eigenspace move")

    # 5. Asymmetric error matrix trap: E_asym = [[0, 4], [0, 0]] has spectral radius 0,
    #    yet d^T E_asym d = 4 for d = (1, 1). Symmetrized norm ||(E + E^T)/2||_2 = 2 recovers exact bound 4.
    E_asym = ((Fraction(0), Fraction(4)), (Fraction(0), Fraction(0)))
    E_sym = (
        (Fraction(0), Fraction(2)),
        (Fraction(2), Fraction(0)),
    )
    verify_sym_2x2_spectral_norm_exact(E_sym, Fraction(2))
    asym_exact = quad_form(d_A, E_asym)
    asym_sym_bound = Fraction(2) * vec_norm2_sq(d_A)
    require(asym_exact == Fraction(4) and asym_sym_bound == Fraction(4), "asymmetric trap mismatch")

    # 6. Safe-reject & naive-surrogate false-accept guard:
    #    E_guard = diag(5, 5), d_g = (1, 0), eps = 1, ~Delta F = -4 (naive surrogate accepts since -4 < -1),
    #    exact Delta F = -4 + 5 = +1 >= -1 (TRUE REJECT!), CHALICE upper = -4 + 5 = +1 >= -1 (refuses accept!).
    E_guard = ((Fraction(5), Fraction(0)), (Fraction(0), Fraction(5)))
    d_g = (Fraction(1), Fraction(0))
    df_sur_g = Fraction(-4)
    df_ex_g = df_sur_g + quad_form(d_g, E_guard)
    chalice_upper_g = df_sur_g + Fraction(5) * vec_norm2_sq(d_g)
    require(df_sur_g < -eps and df_ex_g >= -eps and chalice_upper_g >= -eps, "false-accept guard failed")

    # Safe-reject witness: ~Delta F = +7, b_spec = 5 => lower = +2 >= -1 => exact >= +2 >= -1 (CERTIFIED REJECT).
    df_sur_rej = Fraction(7)
    chalice_lower_rej = df_sur_rej - Fraction(5) * vec_norm2_sq(d_g)
    df_ex_rej = df_sur_rej - quad_form(d_g, E_guard)  # worst-case negative sign E = -diag(5,5)
    require(chalice_lower_rej >= -eps and df_ex_rej >= -eps, "safe-reject certification failed")

    return {
        "quadratic_diff_exact": str(diff_exact),
        "spectral_beats_coord": {
            "exact": str(abs(diff_exact)),
            "spectral": str(b_spec),
            "coord_abs": str(b_abs),
            "gershgorin": str(b_gersh),
            "m_sur": str(m_sur_sep),
        },
        "sharp_coincidence": str(coinc_exact),
        "coord_beats_spectral": {
            "exact": str(exact_low),
            "coord_abs": str(abs_low),
            "spectral": str(spec_low),
        },
        "asymmetric_spectral_radius_trap": {
            "spectral_radius_bound": "0",
            "exact_quad": str(asym_exact),
            "symmetrized_spectral_bound": str(asym_sym_bound),
        },
        "false_accept_caught": True,
        "safe_reject_certified": True,
    }


# =============================================================================
# Part B: ZenMargin (arXiv:2611.39144 Lemma 1 & Thm 1(a)-(b)) <-> Wilkinson Tube
# =============================================================================

def zenmargin_overshoot(
    s: tuple[Fraction, ...], eta: tuple[Fraction, ...]
) -> tuple[Fraction, int, Fraction]:
    """Compute exact argmax j*, Wilkinson margin Delta_margin = s_(1) - s_(2),
    and ZenMargin gap-damped overshoot eps_+ = max_k [eta_k - (s_max - s_k)].
    """
    require(len(s) == len(eta) and len(s) >= 2, "need at least 2 scores")
    s_sorted = sorted(s, reverse=True)
    s_max = s_sorted[0]
    s_second = s_sorted[1]
    j_star = s.index(s_max)
    delta_margin = s_max - s_second
    eps_plus = max(eta[k] - (s_max - s[k]) for k in range(len(s)))
    # Check identity eps_+ == max_k (s_k + eta_k) - s_max
    s_tilde = tuple(a + b for a, b in zip(s, eta))
    require(eps_plus == max(s_tilde) - s_max, "eps_+ identity failed")
    return eps_plus, j_star, delta_margin


def verify_zenmargin_bridge() -> dict[str, object]:
    """Verify ZenMargin Lemma 1 & Theorem 1(a) against Wilkinson-tube Delta_margin
    purely in Q.
    """
    # 1. Exact Delta = 0 coincidence with Wilkinson-tube pairwise argmax preservation:
    #    For every perturbation on s = (10, 7, 3), Delta_margin = 3:
    #    (a) argmax preserved strictly  <=>  max_{k != j*} [(eta_k - eta_{j*}) - (s_{j*} - s_k)] < 0.
    #    (b) Uniform l_inf Wilkinson tube 2 ||eta||_inf < Delta_margin is sufficient, not necessary.
    s_base = (Fraction(10), Fraction(7), Fraction(3))
    test_etas = (
        (Fraction(0), Fraction(1), Fraction(2)),            # survives
        (Fraction(-1), Fraction(1), Fraction(0)),           # survives (2 < 3)
        (Fraction(-2), Fraction(2), Fraction(0)),           # flips (4 > 3)
        (Fraction(1000), Fraction(1000), Fraction(1000)),   # DC offset: survives
        (Fraction(0), Fraction(0), Fraction(6)),            # far distractor: survives
    )
    for eta in test_etas:
        s_tilde = tuple(a + b for a, b in zip(s_base, eta))
        j_star = 0
        strict_argmax_preserved = all(s_tilde[j_star] > s_tilde[k] for k in range(1, len(s_base)))
        pairwise_lhs = max((eta[k] - eta[j_star]) - (s_base[j_star] - s_base[k]) for k in range(1, len(s_base)))
        require(strict_argmax_preserved == (pairwise_lhs < 0), "Delta=0 equivalence failed")

    # 2. Class-I DC-offset gauge invariance: eta = (1000, 1000, 1000)
    eta_dc = (Fraction(1000), Fraction(1000), Fraction(1000))
    eps_dc, j_dc, dm_dc = zenmargin_overshoot(s_base, eta_dc)
    require(dm_dc == Fraction(3), "base margin must be 3")
    require(eps_dc - eta_dc[j_dc] == Fraction(0), "DC offset must cancel identically in eps_+ - eta_{j*}")
    require(Fraction(2) * max(abs(x) for x in eta_dc) == Fraction(2000) > dm_dc, "l_inf must fail on DC offset")
    require(Fraction(2) * vec_norm2_sq(eta_dc) == Fraction(6000000) > dm_dc * dm_dc, "l_2 must fail on DC offset")

    # 3. Far-distractor gap-damping: s = (10, 9, 0) (Delta_margin = 1), eta = (0, 0, 8)
    s_far = (Fraction(10), Fraction(9), Fraction(0))
    eta_far = (Fraction(0), Fraction(0), Fraction(8))
    eps_far, j_far, dm_far = zenmargin_overshoot(s_far, eta_far)
    require(dm_far == Fraction(1), "far-distractor margin must be 1")
    require(eps_far == Fraction(0) and eps_far - eta_far[j_far] == Fraction(0), "gap-damping must yield 0 overshoot")
    require(Fraction(2) * max(abs(x) for x in eta_far) == Fraction(16) > dm_far, "l_inf must fail on far distractor")
    require(Fraction(2) * vec_norm2_sq(eta_far) == Fraction(128) > dm_far * dm_far, "l_2 must fail on far distractor")

    # 4. Two-tier Delta > 0 retention when single-shot Wilkinson-tube (Delta = 0) flips:
    #    s = (10, 9, 2), eta = (0, 2, 0) -> ~s = (10, 11, 2): single-shot flips to k=1,
    #    yet for Delta = 2, eps_+ - eta_{j*} = 1 <= 2 => j* = 0 retained in ~R_2^{key-global}!
    s_tier = (Fraction(10), Fraction(9), Fraction(2))
    eta_tier = (Fraction(0), Fraction(2), Fraction(0))
    eps_tier, j_tier, dm_tier = zenmargin_overshoot(s_tier, eta_tier)
    s_tilde_tier = tuple(a + b for a, b in zip(s_tier, eta_tier))
    delta_slack = Fraction(2)
    retained_tier = {k for k in range(3) if s_tilde_tier[k] >= max(s_tilde_tier) - delta_slack}
    require(dm_tier == Fraction(1), "tier margin must be 1")
    require(s_tilde_tier.index(max(s_tilde_tier)) == 1, "single-shot argmax must flip to 1")
    require(eps_tier - eta_tier[j_tier] == Fraction(1) <= delta_slack, "Thm 1(a) sufficient condition must hold")
    require(j_tier in retained_tier, "j* must be retained under Delta=2")

    # 5. Small-l_2 adversarial counterexample: narrow margin Delta_margin = 1/1000 in R^100
    s_adv = (Fraction(1), Fraction(999, 1000)) + (Fraction(0),) * 98
    eta_adv = (Fraction(-1, 1000), Fraction(1, 1000)) + (Fraction(0),) * 98
    eps_adv, j_adv, dm_adv = zenmargin_overshoot(s_adv, eta_adv)
    s_tilde_adv = tuple(a + b for a, b in zip(s_adv, eta_adv))
    l2_sq_adv = vec_norm2_sq(eta_adv)
    rms_sq_adv = l2_sq_adv / Fraction(100)
    require(dm_adv == Fraction(1, 1000), "adversarial margin must be 1/1000")
    require(l2_sq_adv == Fraction(1, 500000) and rms_sq_adv == Fraction(1, 50000000), "tiny l2/RMS check failed")
    require(s_tilde_adv[1] > s_tilde_adv[0], "adversarial tiny-l2 perturbation must flip argmax")
    require(eps_adv - eta_adv[j_adv] == Fraction(1, 1000) > Fraction(0), "Thm 1(a) exact violation check failed")

    # 6. Strict ZenMargin Lemma 1 superset chain (arXiv:2611.39144 Eq. 2):
    #    ~R^{key-global}_{Delta,r} (strictly c) ~R^{stage-global}_{Delta,r}
    #      (strictly c) ~R^{online}_{Delta,r} (strictly c) ~R^{warp-online}_{Delta}
    #    Two query rows r=0, r=1 in one warp; 4 keys partitioned into 2 stages:
    #      Stage 0 = {key 0, key 1}, Stage 1 = {key 2, key 3}; threshold Delta = 2.
    #    Row r=0 scores ~s[0] = (5, 7, 10, 6):
    #      key-global max = 10 -> retains {k : ~s >= 8} = {2}
    #      stage-global: stage 0 max = 7 (retains stage-0 keys >= 5 -> {0,1}? Wait: stage-global compares
    #                    stage-max against global max: stage 0 max is 7 < 10 - 2 = 8? No: ZenMargin Lemma 1
    #                    defines:
    #                      key-global:   ~s_{r,j} >= ~s_{r,max} - Delta
    #                      stage-global: ~m_{r,s(j)} >= ~s_{r,max} - Delta (keeps whole stage s if stage max passes!)
    #                      online:       ~m_{r,s(j)} >= ~m^{ref}_r(t_{s(j)}) - Delta (prefix running max <= global max)
    #                      warp-online:  exists r' in warp with ~m_{r',s(j)} >= ~m^{ref}_{r'}(t_{s(j)}) - Delta.
    #    Let Delta = 2, 3 stages of 2 keys each: S0={0,1}, S1={2,3}, S2={4,5}.
    #    Row r=0: S0=(6, 9), S1=(10, 10), S2=(1, 1) -> global max = 10, threshold = 8:
    #      - key-global (r=0):   {1 (9>=8), 2 (10>=8), 3 (10>=8)} -> {1, 2, 3}
    #      - stage-global (r=0): S0 max=9>=8 (keeps ALL of S0={0,1}), S1 max=10>=8 (keeps S1={2,3}), S2 max=1<8 -> {0, 1, 2, 3}
    #        (strictly adds key 0!)
    #      Now add stage order S0 -> S1 -> S2 where S0 has moderate max BEFORE a later larger stage S2!
    #      Try Row r=0 with 4 stages of 2 keys each: S0={0,1}, S1={2,3}, S2={4,5}, S3={6,7}, Delta = 2:
    #        S0 = (5, 5)   -> stage max = 5, prefix ref max = 5  (passes online: 5 >= 3!)
    #        S1 = (6, 9)   -> stage max = 9, prefix ref max = 9  (passes stage-global & online; key 2=6 < 8 fails key-global!)
    #        S2 = (10, 10) -> stage max = 10, prefix ref max = 10 (passes key-global: 10 >= 8!)
    #        S3 = (1, 1)   -> stage max = 1, prefix ref max = 10 (fails online for r=0: 1 < 8!)
    #      Row r=1 in same warp:
    #        S0=(0,0), S1=(0,0), S2=(0,0), S3=(10,10) -> passes S3 online for r=1!
    delta_l1 = Fraction(2)
    stages = ((0, 1), (2, 3), (4, 5), (6, 7))
    row0 = (
        Fraction(5), Fraction(5),
        Fraction(6), Fraction(9),
        Fraction(10), Fraction(10),
        Fraction(1), Fraction(1),
    )
    row1 = (
        Fraction(0), Fraction(0),
        Fraction(0), Fraction(0),
        Fraction(0), Fraction(0),
        Fraction(10), Fraction(10),
    )
    gmax0 = max(row0)
    r_key_global = {j for j in range(8) if row0[j] >= gmax0 - delta_l1}

    stage_max0 = [max(row0[j] for j in st) for st in stages]
    r_stage_global = {j for si, st in enumerate(stages) if stage_max0[si] >= gmax0 - delta_l1 for j in st}

    r_online_0: set[int] = set()
    ref0 = stage_max0[0]
    for si, st in enumerate(stages):
        if stage_max0[si] > ref0:
            ref0 = stage_max0[si]
        if stage_max0[si] >= ref0 - delta_l1:
            r_online_0.update(st)

    stage_max1 = [max(row1[j] for j in st) for st in stages]
    r_online_1: set[int] = set()
    ref1 = stage_max1[0]
    for si, st in enumerate(stages):
        if stage_max1[si] > ref1:
            ref1 = stage_max1[si]
        if stage_max1[si] >= ref1 - delta_l1:
            r_online_1.update(st)
    r_warp_online = r_online_0 | r_online_1

    require(r_key_global == {3, 4, 5}, f"unexpected key-global: {r_key_global}")
    require(r_stage_global == {2, 3, 4, 5}, f"unexpected stage-global: {r_stage_global}")
    require(r_online_0 == {0, 1, 2, 3, 4, 5}, f"unexpected online_0: {r_online_0}")
    require(r_warp_online == {0, 1, 2, 3, 4, 5, 6, 7}, f"unexpected warp-online: {r_warp_online}")
    require(
        r_key_global < r_stage_global < r_online_0 < r_warp_online,
        "Lemma 1 strict superset chain failed",
    )

    # 7. Exact effective support N_eff(lambda) <= 1 / p_max check (arXiv:2611.39144 Eq. 3):
    #    For any probability distribution p_1 >= p_2 >= ... >= p_N >= 0, sum p_k = 1, and integer lambda >= 1:
    #    N_eff(lambda) = sum (p_k / p_max)^lambda <= sum (p_k / p_max) = 1 / p_max, independent of N!
    probs = (Fraction(1, 2), Fraction(1, 4), Fraction(1, 8), Fraction(1, 16), Fraction(1, 16))
    require(sum(probs, Fraction(0)) == Fraction(1), "probs must sum to 1")
    p_max = max(probs)
    n_eff_vals: dict[int, str] = {}
    for lam in (1, 2, 3, 4):
        n_eff = sum(((p / p_max) ** lam for p in probs), Fraction(0))
        require(n_eff <= Fraction(1) / p_max, "N_eff bound failed")
        if lam > 1:
            require(n_eff < Fraction(1) / p_max, "N_eff must decrease strictly for lam > 1")
        n_eff_vals[lam] = str(n_eff)

    return {
        "delta0_equivalence_verified": True,
        "dc_offset_invariance": {
            "eps_plus_minus_eta_jstar": str(eps_dc - eta_dc[j_dc]),
            "uniform_linf_lhs": str(Fraction(2) * max(abs(x) for x in eta_dc)),
            "delta_margin": str(dm_dc),
        },
        "far_distractor_absorption": {
            "eps_plus": str(eps_far),
            "uniform_linf_lhs": str(Fraction(2) * max(abs(x) for x in eta_far)),
            "delta_margin": str(dm_far),
        },
        "two_tier_retention_saves_flipped_argmax": {
            "delta_margin": str(dm_tier),
            "delta_slack": str(delta_slack),
            "eps_plus_minus_eta_jstar": str(eps_tier - eta_tier[j_tier]),
            "retained_set": sorted(retained_tier),
        },
        "small_l2_adversarial_flip": {
            "delta_margin": str(dm_adv),
            "l2_norm_sq": str(l2_sq_adv),
            "rms_sq": str(rms_sq_adv),
            "flipped": True,
        },
        "lemma1_strict_chain_sizes": [
            len(r_key_global),
            len(r_stage_global),
            len(r_online_0),
            len(r_warp_online),
        ],
        "n_eff_exact": n_eff_vals,
    }


def run_margin_stability_bridge() -> dict[str, object]:
    chalice = verify_chalice_bridge()
    zenmargin = verify_zenmargin_bridge()
    return {"chalice": chalice, "zenmargin": zenmargin}
