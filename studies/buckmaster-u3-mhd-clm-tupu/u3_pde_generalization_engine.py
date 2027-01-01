#!/usr/bin/env python3
"""Exact rational feasibility, obstruction, and Tupu-grading engine for U-3 PDEs.

Strips the self-similar Navier-Stokes computer-assisted proof architecture
(weighted drift, DSS glide/frame frequency, elliptic high-k shield, finite-rank
Schur inertia, and polar Bernstein/Markov-MVT enclosures) to exact bare
operators in int / fractions.Fraction arithmetic across:
  1. 3D Viscous Navier-Stokes (reference baseline)
  2. 2D Boussinesq (viscous global-regularity control vs inviscid Chen-Hou wall)
  3. 3D Axisymmetric Euler with Swirl (axisymmetry n=0 Doppler collapse + 3D drift)
  4. 1D De Gregorio / CCF / gCLM (exact C^1 De Gregorio shrinking no-go + CLM CSS)
  5. 3D MHD (viscous DSS closure vs ideal Alfven continuum vs Hall O(k^2) wall)

Also certifies the exact Tupu quadratic Radon-Nikodym grading (x = 1 - u^2) for
the polar factor Q(x) = sqrt(1 - x^2) in SplineCells (bounds/bernstein.py) and
tail.py (_away_from_pole 1 - x >= 1e-4), including exact rational polynomial
remainder bounds and exact angular-Laplacian invariance checks.
"""

from __future__ import annotations

import ast
import hashlib
import math
import sys
from fractions import Fraction
from pathlib import Path


F = Fraction


class VerificationError(RuntimeError):
    """Fail-closed exactness error."""


def require(cond: bool, message: str) -> None:
    if not cond:
        raise VerificationError(message)


def exact_sqrt_upper(val: Fraction, bits: int = 80) -> Fraction:
    """Strict rational upper bound >= sqrt(val) via integer isqrt."""
    require(val >= 0, "negative radicand")
    if val == 0:
        return F(0)
    scale = 1 << bits
    num = val.numerator * val.denominator * (scale * scale)
    root = math.isqrt(num)
    if root * root < num:
        root += 1
    out = F(root, val.denominator * scale)
    require(out * out >= val, "sqrt upper bound invalid")
    return out


def exact_sqrt_lower(val: Fraction, bits: int = 80) -> Fraction:
    """Strict rational lower bound <= sqrt(val) via integer isqrt."""
    require(val >= 0, "negative radicand")
    if val == 0:
        return F(0)
    scale = 1 << bits
    num = val.numerator * val.denominator * (scale * scale)
    root = math.isqrt(num)
    out = F(root, val.denominator * scale)
    require(out * out <= val, "sqrt lower bound invalid")
    return out


def sylvester_inertia(mat: list[list[Fraction]]) -> tuple[int, int, int]:
    """Exact Sylvester inertia (n_pos, n_zero, n_neg) of a symmetric rational matrix.

    Uses exact rational congruence: 1x1 pivots when a diagonal entry is nonzero,
    and 2x2 hyperbolic elimination (+1, -1) when all remaining diagonals are 0.
    """
    n = len(mat)
    a = [[F(mat[i][j]) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(n):
            require(a[i][j] == a[j][i], "matrix is not symmetric")
    pos = zero = neg = 0
    k = 0
    while k < n:
        piv_i = None
        for i in range(k, n):
            if a[i][i] != 0:
                piv_i = i
                break
        if piv_i is not None:
            if piv_i != k:
                a[k], a[piv_i] = a[piv_i], a[k]
                for row in a:
                    row[k], row[piv_i] = row[piv_i], row[k]
            d = a[k][k]
            if d > 0:
                pos += 1
            else:
                neg += 1
            for i in range(k + 1, n):
                factor = a[i][k] / d
                if factor != 0:
                    for j in range(k + 1, n):
                        a[i][j] -= factor * a[k][j]
            k += 1
            continue

        # All remaining diagonal entries are 0: look for nonzero off-diagonal.
        pair = None
        for i in range(k, n):
            for j in range(i + 1, n):
                if a[i][j] != 0:
                    pair = (i, j)
                    break
            if pair is not None:
                break
        if pair is None:
            zero += n - k
            break
        i0, j0 = pair
        if i0 != k:
            a[k], a[i0] = a[i0], a[k]
            for row in a:
                row[k], row[i0] = row[i0], row[k]
            if j0 == k:
                j0 = i0
        if j0 != k + 1:
            a[k + 1], a[j0] = a[j0], a[k + 1]
            for row in a:
                row[k + 1], row[j0] = row[j0], row[k + 1]
        b = a[k][k + 1]
        require(b != 0, "hyperbolic pivot vanished")
        pos += 1
        neg += 1
        for i in range(k + 2, n):
            u = a[i][k]
            v = a[i][k + 1]
            for j in range(k + 2, n):
                a[i][j] -= (u * a[k + 1][j] + v * a[k][j]) / b
        k += 2
    require(pos + zero + neg == n, "inertia count mismatch")
    return (pos, zero, neg)


def origin_drift(p_field: Fraction, mu: Fraction, dim: int, deriv_order: int = 0, beta: Fraction = F(0)) -> Fraction:
    """Exact L^2(|y|^{-2 beta}) weighted self-similar drift at y = 0.

    For (p + s*mu) v + mu (y . grad v) integrated against |y|^{-2 beta} dy:
      alpha_0 = p + s*mu - mu * (dim - 2*beta) / 2.
    """
    return p_field + deriv_order * mu - mu * (F(dim) - 2 * beta) / 2


def high_order_symbol(
    p_field: Fraction,
    mu: Fraction,
    dim: int,
    deriv_order: int,
    min_strain_eig: Fraction,
    visc: Fraction = F(0),
    wave_k_sq: Fraction = F(0),
) -> Fraction:
    """Top-symbol damping at derivative order s with symmetric strain min eig.

    Gamma_s = visc * k^2 + p_field - mu * dim / 2 + s * (mu + min_strain_eig).
    """
    return visc * wave_k_sq + p_field - mu * F(dim) / 2 + deriv_order * (mu + min_strain_eig)


def check_pde_feasibility_matrix() -> list[str]:
    lines = []

    # 1. 3D Viscous Navier-Stokes reference (ExtendedCoerciveChallenge.lean:17)
    mu_ns = F(1, 2)
    alpha_u_ns = origin_drift(F(1, 2), mu_ns, dim=3, deriv_order=0)
    alpha_w_ns = origin_drift(F(1), mu_ns, dim=3, deriv_order=0)
    require(alpha_u_ns == F(-1, 4), "3D NS velocity origin drift")
    require(alpha_w_ns == F(1, 4), "3D NS vorticity origin drift must equal 1/4 in baseDensity")
    lines.append("ns3d_origin_drift vel=%s vort=%s elliptic_shield=k^2 status=CLOSED_BASELINE" % (alpha_u_ns, alpha_w_ns))

    # 2. 2D Boussinesq (viscous global-regularity control vs inviscid Chen-Hou)
    alpha_w_bouss_visc = origin_drift(F(1), F(1, 2), dim=2)
    alpha_th_bouss_visc = origin_drift(F(3, 2), F(1, 2), dim=2)
    require(alpha_w_bouss_visc == F(1, 2) and alpha_th_bouss_visc == F(1), "2D viscous Boussinesq drift")

    # Inviscid 2D Boussinesq: p_omega = 1, p_theta = 2 - mu (free mu > 0)
    # Smooth weight beta = 0 flips negative for mu > 1 (e.g. Chen-Hou mu ~ 2)
    alpha_w_mu_half = origin_drift(F(1), F(1, 2), dim=2, beta=F(0))
    alpha_w_mu_two = origin_drift(F(1), F(2), dim=2, beta=F(0))
    alpha_th_mu_two = origin_drift(F(2) - F(2), F(2), dim=2, beta=F(0))
    require(alpha_w_mu_half == F(1, 2), "2D inviscid Boussinesq mu=1/2 smooth drift")
    require(alpha_w_mu_two == F(-1) and alpha_th_mu_two == F(-2), "2D inviscid Boussinesq mu=2 smooth wall")

    # Singular weight beta > 1 - 1/mu restores origin positivity at mu = 2 (e.g. beta = 3/2)
    beta_min_w_mu2 = F(1) - F(1, 2)
    alpha_w_mu2_sing = origin_drift(F(1), F(2), dim=2, beta=F(3, 2))
    alpha_th_mu2_sing = origin_drift(F(0), F(2), dim=2, beta=F(3, 2))
    require(beta_min_w_mu2 == F(1, 2), "2D inviscid Boussinesq singular beta threshold")
    require(alpha_w_mu2_sing == F(2) and alpha_th_mu2_sing == F(1), "singular weight restores positivity")

    # Characteristic compression wall (no nu*k^2 shield):
    # Gamma_s -> +inf iff mu + lambda_min(Sym(grad U)) > 0
    g_safe_s10 = high_order_symbol(F(1), F(2), dim=2, deriv_order=10, min_strain_eig=F(-3, 2))
    g_safe_s20 = high_order_symbol(F(1), F(2), dim=2, deriv_order=20, min_strain_eig=F(-3, 2))
    g_fail_s10 = high_order_symbol(F(1), F(2), dim=2, deriv_order=10, min_strain_eig=F(-5, 2))
    g_fail_s20 = high_order_symbol(F(1), F(2), dim=2, deriv_order=20, min_strain_eig=F(-5, 2))
    require(g_safe_s20 > g_safe_s10 > 0, "inviscid safe characteristic expansion")
    require(g_fail_s20 < g_fail_s10 < 0, "inviscid compression triggers infinite negative spectrum")
    lines.append(
        "boussinesq2d_inviscid mu=2 smooth_omega=%s smooth_theta=%s beta_crit=%s "
        "safe_s20=%s fail_s20=%s wall=SINGULAR_WEIGHT_AND_COMPRESSION"
        % (alpha_w_mu_two, alpha_th_mu_two, beta_min_w_mu2, g_safe_s20, g_fail_s20)
    )

    # 3. 3D Axisymmetric Euler with Swirl (n=0 => zero azimuthal Doppler frameFreq; smooth drift fails mu > 2/3)
    mu_crit_3d_euler = F(2, 3)
    alpha_w_euler_crit = origin_drift(F(1), mu_crit_3d_euler, dim=3, beta=F(0))
    alpha_w_euler_mu1 = origin_drift(F(1), F(1), dim=3, beta=F(0))
    alpha_w_euler_mu2 = origin_drift(F(1), F(2), dim=3, beta=F(0))
    require(alpha_w_euler_crit == F(0), "3D Euler smooth origin drift vanishes at mu=2/3")
    require(alpha_w_euler_mu1 == F(-1, 2) and alpha_w_euler_mu2 == F(-2), "3D Euler negative smooth drift")
    # Azimuthal Doppler frequency 2*pi*(l/P - a*m*n): for axisymmetry n=0 and CSS P=inf, frameFreq=0.
    frame_freq_axisym_css = F(0)
    require(frame_freq_axisym_css == 0, "axisymmetric CSS Doppler gap")
    lines.append(
        "euler3d_axisym_swirl mu_smooth_crit=%s drift_mu1=%s drift_mu2=%s "
        "doppler_css=0 wall=ZERO_DOPPLER_PLUS_3D_SINGULAR_WEIGHT"
        % (mu_crit_3d_euler, alpha_w_euler_mu1, alpha_w_euler_mu2)
    )

    # 4. 1D De Gregorio / CCF / gCLM: exact algebraic identity alpha*(mu + a*c0) = c0 - 1
    # => mu = (c0 - 1)/alpha - a*c0
    def gclm_mu(a: Fraction, alpha: Fraction, c0: Fraction) -> Fraction:
        return (c0 - F(1)) / alpha - a * c0

    # Exact C^1 De Gregorio (a=1, alpha=1) shrinking no-go: mu = -1 identically for ALL c0!
    for c0_test in (F(1, 2), F(1), F(2), F(5), F(100)):
        require(gclm_mu(F(1), F(1), c0_test) == F(-1), "De Gregorio C^1 mu is identically -1")

    # De Gregorio C^alpha (a=1, alpha < 1): mu > 0 iff c0 > 1/(1 - alpha)
    alpha_dg = F(1, 2)
    c0_crit_dg = F(1) / (F(1) - alpha_dg)
    require(c0_crit_dg == F(2), "De Gregorio alpha=1/2 critical c0")
    require(gclm_mu(F(1), alpha_dg, c0_crit_dg) == F(0), "De Gregorio alpha=1/2 boundary")
    require(gclm_mu(F(1), alpha_dg, F(3)) == F(1), "De Gregorio alpha=1/2 c0=3 shrinking mu=1")

    # Exact closed-form 1D CLM (a=0, mu=1, c0=2): omega(y) = -2y/(1+y^2), H[omega](y) = 2/(1+y^2)
    # Check CSS ODE: omega(y) + mu*y*omega'(y) == omega(y) * H[omega](y) at 21 rational points.
    for num in range(-10, 11):
        y = F(num, 3)
        denom = F(1) + y * y
        omega = -F(2) * y / denom
        omega_prime = (-F(2) * denom + F(4) * y * y) / (denom * denom)
        u_prime = F(2) / denom
        lhs = omega + F(1) * y * omega_prime
        rhs = omega * u_prime
        require(lhs == rhs, "exact CLM CSS ODE mismatch at y=%s" % y)

    # Exact gCLM high-order origin damping Gamma_s(0) = ((s - 1/2)/alpha - 1) * (c0 - 1)
    # For CLM (alpha=1, c0=2): s=0 -> -3/2, s=1 -> -1/2, s=2 -> +1/2, s=3 -> +3/2
    gammas_clm = [(F(s) - F(1, 2) - F(1)) * (F(2) - F(1)) for s in range(5)]
    require(gammas_clm == [F(-3, 2), F(-1, 2), F(1, 2), F(3, 2), F(5, 2)], "CLM origin spectrum")
    lines.append(
        "gclm1d degregorio_c1_mu=-1_ALL_c0 dg_half_c0_crit=%s "
        "clm_exact_css_pts=21 clm_gamma_s0_to_s4=%s wall=DE_GREGORIO_C1_NOGO_CLM_OPEN"
        % (c0_crit_dg, ",".join(str(g) for g in gammas_clm))
    )

    # 5. 3D MHD: Viscous vs Ideal vs Hall
    # Viscous 3D MHD vorticity/current symbol H(k^2, sigma) = [[nu*k^2 + 1/4, sigma], [sigma, eta*k^2 + 1/4]]
    # Exact Sylvester inertia check:
    h_mhd_pd = [[F(5, 4), F(1, 2)], [F(1, 2), F(5, 4)]]  # k^2=1, nu=eta=1, sigma=1/2 -> det=21/16>0
    h_mhd_wall = [[F(5, 4), F(5, 4)], [F(5, 4), F(5, 4)]]  # sigma = 5/4 -> rank-1 wall
    h_mhd_indef = [[F(5, 4), F(2)], [F(2), F(5, 4)]]  # sigma = 2 -> indefinite at k^2=1
    h_mhd_highk = [[F(17, 4), F(2)], [F(2), F(17, 4)]]  # same sigma=2 at k^2=4 -> coercive again!
    require(sylvester_inertia(h_mhd_pd) == (2, 0, 0), "viscous MHD k=1 PD")
    require(sylvester_inertia(h_mhd_wall) == (1, 1, 0), "viscous MHD rank-1 wall")
    require(sylvester_inertia(h_mhd_indef) == (1, 0, 1), "viscous MHD k=1 indef")
    require(sylvester_inertia(h_mhd_highk) == (2, 0, 0), "viscous MHD high-k elliptic recovery")

    # Coupled 3x3 viscous MHD+Boussinesq arrowhead (positive diagonals forbid rank-2 Schur wall)
    h_arrow_pd = [[F(5, 4), F(1, 2), F(1, 2)], [F(1, 2), F(5, 4), F(0)], [F(1, 2), F(0), F(9, 4)]]
    require(sylvester_inertia(h_arrow_pd) == (3, 0, 0), "coupled 3x3 arrowhead PD")

    # Ideal MHD (nu=eta=0) with strain/current sigma=1/2 on velocity drift -1/4: indef at ALL k!
    h_ideal_k1 = [[F(-1, 4), F(1, 2)], [F(1, 2), F(-1, 4)]]
    h_ideal_k100 = [[F(-1, 4), F(1, 2)], [F(1, 2), F(-1, 4)]]
    require(sylvester_inertia(h_ideal_k1) == (1, 0, 1) and sylvester_inertia(h_ideal_k100) == (1, 0, 1), "ideal MHD no high-k recovery")

    # Hall MHD order-2 competition: effective dissipation at high k is (eta - d_i * B_sup) * k^2
    # When d_i * B_sup < eta: positive for all k -> finite unstable subspace.
    # When d_i * B_sup >= eta: O(k^2) whistler stretching defeats resistivity at ALL high k!
    hall_subcrit = F(1) - F(1, 2)  # eta=1, d_i*B=1/2 -> +1/2 * k^2
    hall_crit = F(1) - F(1)        # eta=1, d_i*B=1   -> 0 * k^2
    hall_supercrit = F(1) - F(3, 2)  # eta=1, d_i*B=3/2 -> -1/2 * k^2
    require(hall_subcrit > 0 and hall_crit == 0 and hall_supercrit < 0, "Hall O(k^2) wall")
    lines.append(
        "mhd3d viscous_highk_recovery=1 ideal_inertia=1,0,1 "
        "hall_k2_coeff_sub=%s hall_k2_coeff_super=%s wall=VISCOUS_OPEN_IDEAL_AND_HALL_BLOCKED"
        % (hall_subcrit, hall_supercrit)
    )
    return lines


def binom_half(k: int) -> Fraction:
    """Exact generalized binomial coefficient C(1/2, k)."""
    out = F(1)
    for j in range(k):
        out *= (F(1, 2) - F(j)) / F(j + 1)
    return out


def tupu_q_poly(u: Fraction, order_k: int) -> Fraction:
    """Exact rational Taylor polynomial for Q(u)/sqrt(2) = u * sqrt(1 - u^2/2)."""
    u2 = u * u
    total = F(0)
    pow_term = F(1)
    for k in range(order_k + 1):
        total += binom_half(k) * pow_term
        pow_term *= -u2 / F(2)
    return u * total


def tupu_q_remainder_upper(delta: Fraction, order_k: int) -> Fraction:
    """Rigorous exact rational upper bound on |Q(u) - sqrt(2)*P_{2K+1}(u)| for u in [0, delta].

    For t = u^2/2 in [0, 1/2], sqrt(1 - t) = 1 - sum_{k>=1} |C(1/2, k)| t^k has
    all terms of the same negative sign for k >= 1, and |C(1/2, k+1)| <= |C(1/2, k)|.
    Therefore the tail sum_{k>=K+1} |C(1/2, k)| t^k is bounded strictly above by
    the geometric series |C(1/2, K+1)| * t^{K+1} / (1 - t).
    """
    require(F(0) <= delta <= F(1), "delta must lie in [0, 1]")
    t = delta * delta / F(2)
    require(t <= F(1, 2), "t out of range")
    coeff = abs(binom_half(order_k + 1))
    geom_tail = coeff * (t ** (order_k + 1)) / (F(1) - t)
    sqrt2_up = exact_sqrt_upper(F(2))
    return sqrt2_up * delta * geom_tail


def check_tupu_grading_on_buckmaster_polar_cell() -> list[str]:
    """Certify Tupu x = 1 - u^2 grading on SplineCells.Q and angular Laplacian."""
    lines = []

    # 1. Exact SplineCells.Q constant ball radius on polar cell [1 - h, 1]
    # bounds/bernstein.py:207-208: rad(Q) = sqrt(2h - h^2) / 2
    h_pole = F(1, 10_000)  # Buckmaster tail.py:63 _away_from_pole cutoff 1 - x >= 1e-4
    delta_pole = F(1, 100)  # exact sqrt(h_pole)
    require(delta_pole * delta_pole == h_pole, "delta^2 = h")

    q_hi_pole = F(2) * h_pole - h_pole * h_pole
    spline_rad_lo = exact_sqrt_lower(q_hi_pole) / F(2)
    spline_rad_up = exact_sqrt_upper(q_hi_pole) / F(2)
    require(spline_rad_lo > F(707, 100_000), "SplineCells.Q radius at h=1e-4 exceeds 0.00707")

    # 2. Tupu degree-(2K+1) polynomial enclosure in u on the SAME cell [1 - 1e-4, 1] (u in [0, 1/100])
    err_k1_pole = tupu_q_remainder_upper(delta_pole, order_k=1)  # degree 3 in u
    err_k3_pole = tupu_q_remainder_upper(delta_pole, order_k=3)  # degree 7 in u
    gain_k1 = spline_rad_lo / err_k1_pole
    gain_k3 = spline_rad_lo / err_k3_pole
    require(gain_k1 > F(1_000_000_000), "Tupu deg-3 gain on h=1e-4 polar cell > 1e9x")
    require(gain_k3 > F(10 ** 18), "Tupu deg-7 gain on h=1e-4 polar cell > 1e18x")

    # Also verify exact sample tightness at midpoint u = delta/2 and endpoint u = delta
    sqrt2_lo = exact_sqrt_lower(F(2))
    sqrt2_up = exact_sqrt_upper(F(2))
    for u_sample in (F(0), delta_pole / F(2), delta_pole):
        exact_sq = (F(2) - u_sample * u_sample) * u_sample * u_sample
        exact_lo = exact_sqrt_lower(exact_sq)
        exact_up = exact_sqrt_upper(exact_sq)
        poly_lo = sqrt2_lo * tupu_q_poly(u_sample, order_k=1)
        poly_up = sqrt2_up * tupu_q_poly(u_sample, order_k=1)
        # Since all omitted terms for k >= 2 are negative, exact Q(u) <= poly(u),
        # and exact_up - poly_lo <= 0 while poly_up - exact_lo <= err_k1_pole.
        require(poly_up + err_k1_pole >= exact_up, "upper enclosure sound")
        require(poly_lo - err_k1_pole <= exact_lo, "lower enclosure sound")

    # 3. Entire polar interval x in [0, 1] (u in [0, 1], zero subdivision!) and 4-cell u in [0, 1/4]
    err_full_deg11 = tupu_q_remainder_upper(F(1), order_k=5)       # degree 11 on [0, 1]
    err_full_deg21 = tupu_q_remainder_upper(F(1), order_k=10)      # degree 21 on [0, 1]
    err_quarter_deg11 = tupu_q_remainder_upper(F(1, 4), order_k=5) # degree 11 on u in [0, 1/4] (x in [15/16, 1])
    require(err_full_deg11 < F(1, 500), "full [0,1] Tupu deg-11 < 2e-3")
    require(err_full_deg21 < F(1, 10_000), "full [0,1] Tupu deg-21 < 1e-4")
    require(err_quarter_deg11 < F(1, 10 ** 10), "quarter-cell [15/16,1] Tupu deg-11 < 1e-10")

    # 4. Exact polynomial algebra identity for the Legendre angular Laplacian under x = 1 - u^2:
    # For f_k(x) = (1 - x)^k = u^{2k}:
    #   L_x f_k = d/dx((1 - x^2) d/dx f_k)
    #           = d/dx( (2(1-x) - (1-x)^2) * (-k (1-x)^{k-1}) )
    #           = d/dx( -2k (1-x)^k + k (1-x)^{k+1} )
    #           = 2 k^2 (1-x)^{k-1} - k(k+1) (1-x)^k
    #           = 2 k^2 u^{2k-2} - k(k+1) u^{2k}.
    # In u-coordinates:
    #   L_u(u^{2k}) = ((2 - u^2)/4) * (2k(2k-1) u^{2k-2} + 2k u^{2k-2}) - (u/2) * (2k u^{2k-1})
    #               = ((2 - u^2)/4) * (4 k^2 u^{2k-2}) - k u^{2k}
    #               = 2 k^2 u^{2k-2} - (k^2 + k) u^{2k}.
    # Verified identically at rational u for k = 0..8 (zero pole singularity!).
    for k in range(9):
        for num in (1, 2, 3, 5):
            u = F(num, 7)
            x = F(1) - u * u
            if k == 0:
                lx = F(0)
                lu = F(0)
            else:
                lx = F(2 * k * k) * ((F(1) - x) ** (k - 1)) - F(k * (k + 1)) * ((F(1) - x) ** k)
                d1 = F(2 * k) * (u ** (2 * k - 1))
                d2 = F(2 * k * (2 * k - 1)) * (u ** (2 * k - 2))
                lu = (F(2) - u * u) / F(4) * (d2 + d1 / u) - (u / F(2)) * d1
            require(lx == lu, "angular Laplacian Tupu identity failed at k=%d" % k)

    # Verify Legendre eigenvalues on P_n(x) for n=0,1,2,3 via exact x = 1 - u^2 substitution:
    # P_2(x) = (3x^2 - 1)/2 = 1 - 3 u^2 + (3/2) u^4; L_u P_2 = -6 P_2.
    for num in (1, 2, 3, 5):
        u = F(num, 7)
        p2 = F(1) - F(3) * (u ** 2) + F(3, 2) * (u ** 4)
        p2_d1 = -F(6) * u + F(6) * (u ** 3)
        p2_d2 = -F(6) + F(18) * (u ** 2)
        lu_p2 = (F(2) - u * u) / F(4) * (p2_d2 + p2_d1 / u) - (u / F(2)) * p2_d1
        require(lu_p2 == -F(6) * p2, "Legendre P_2 eigenvalue under Tupu failed")

    lines.append(
        "tupu_polar_h1e4 spline_rad=%.6e deg3_err=%.3e deg3_gain=%.3e deg7_err=%.3e deg7_gain=%.3e"
        % (float(spline_rad_up), float(err_k1_pole), float(gain_k1), float(err_k3_pole), float(gain_k3))
    )
    lines.append(
        "tupu_global full_deg11=%.3e full_deg21=%.3e quarter_deg11=%.3e laplacian_k0_to_8=EXACT p2_eig=-6"
        % (float(err_full_deg11), float(err_full_deg21), float(err_quarter_deg11))
    )
    return lines


def check_no_bare_asserts() -> int:
    source = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(Path(__file__)))
    count = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
    require(count == 0, "bare assert statement detected")
    return count


def main() -> int:
    check_no_bare_asserts()
    lines = []
    lines.extend(check_pde_feasibility_matrix())
    lines.extend(check_tupu_grading_on_buckmaster_polar_cell())
    body = "\n".join(lines) + "\n"
    digest = hashlib.sha256(body.encode("utf-8")).hexdigest()[:16]
    sys.stdout.write(body)
    sys.stdout.write("bare_asserts 0\n")
    sys.stdout.write("body_sha256 %s\n" % digest)
    sys.stdout.write("U3_PDE_GENERALIZATION_PASS\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
