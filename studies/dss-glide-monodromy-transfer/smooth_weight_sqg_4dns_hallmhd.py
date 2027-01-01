#!/usr/bin/env python3
"""Coefficient arithmetic and exploratory radial spectral checks.

Four model-dependent coefficient regimes, with rational checks and floating-point radial FEM evidence:

1. 2D modified SQG at (beta, alpha) = (3/2, 5/8), smooth weight <y>^{2w}.
2. 4D Navier-Stokes at alpha = 1, polynomial weight and smooth weight.
3. 3D Hall-MHD scaling obstruction.
4. The open (d, alpha, w) 3-wall polytope for fractional Navier-Stokes.

Failures raise CheckFailure.
Standard library only, so `python3 -I` is valid.
"""

from __future__ import annotations

import hashlib
import math
import sys
from fractions import Fraction


class CheckFailure(RuntimeError):
    pass


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise CheckFailure(msg)


def binom(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    r = 1
    for i in range(k):
        r = r * (n - i) // (i + 1)
    return r


def fact(n: int) -> int:
    r = 1
    for i in range(2, n + 1):
        r *= i
    return r


# ---------------------------------------------------------------------------
# Rational enclosures of ln(1+x) and exp(-q)
# ---------------------------------------------------------------------------

def ln1p_bounds(x: Fraction, terms: int = 40) -> tuple[Fraction, Fraction]:
    """Lower/upper bounds for ln(1+x), x > 0, via the artanh series."""
    check(x > 0, "ln1p domain")
    z = x / (x + 2)
    z2 = z * z
    term = z
    acc = Fraction(0)
    for k in range(terms):
        acc += term / (2 * k + 1)
        term *= z2
    lower = 2 * acc
    rem = 2 * term / (2 * terms + 1) / (1 - z2)
    check(rem > 0, "ln remainder")
    return lower, lower + rem


def exp_neg_bounds(q: Fraction, terms: int = 36) -> tuple[Fraction, Fraction]:
    """Lower/upper bounds for exp(-q), q >= 0, from the alternating Taylor series."""
    check(q >= 0, "exp domain")
    if q == 0:
        return Fraction(1), Fraction(1)
    term = Fraction(1)
    series = []
    for k in range(terms):
        series.append(term)
        term = -term * q / (k + 1)
    check(abs(series[-1]) <= abs(series[-2]), "exp tail not monotone")
    partial = sum(series[:-1], Fraction(0))
    nxt = series[-1]
    if nxt >= 0:
        return partial, partial + nxt
    return partial + nxt, partial


def J_bounds(
    a: Fraction,
    step: Fraction = Fraction(1),
    cutoff: Fraction = Fraction(12),
    order: int = 16,
) -> tuple[Fraction, Fraction]:
    """Lower/upper bounds for J(a) = int_0^inf exp(-a s) / (1+s) ds, a > 0."""
    check(a > 0 and cutoff % step == 0, "J mesh")
    lo = Fraction(0)
    hi = Fraction(0)
    c = Fraction(0)
    while c < cutoff:
        elo, ehi = exp_neg_bounds(a * c)
        coeffs = [Fraction(0)] * order
        coef = Fraction(1)
        for k in range(order):
            coeffs[k] = coef
            coef = -coef * a / (k + 1)
        rat, lnc = _panel_poly_over_linear(coeffs, c, step)
        x = step / (1 + c)
        llo, lhi = ln1p_bounds(x, 28)
        if lnc >= 0:
            plo, phi = rat + lnc * llo, rat + lnc * lhi
        else:
            plo, phi = rat + lnc * lhi, rat + lnc * llo
        products = (elo * plo, elo * phi, ehi * plo, ehi * phi)
        rem = step * (a ** order) * (step ** order) / fact(order) * ehi
        lo += min(products) - rem
        hi += max(products) + rem
        c += step
    _elo, ehi = exp_neg_bounds(a * cutoff)
    hi += ehi / a
    check(lo < hi, "J enclosure order")
    return lo, hi


def _panel_poly_over_linear(
    coeffs: list[Fraction], left: Fraction, width: Fraction
) -> tuple[Fraction, Fraction]:
    """int_{left}^{left+width} p(s-left) / (1+s) ds = rat + lnc * ln(1 + width/(1+left))."""
    b = 1 + left
    rat = Fraction(0)
    lnc = Fraction(0)
    for k, ak in enumerate(coeffs):
        if ak == 0:
            continue
        for j in range(k + 1):
            coef = ak * binom(k, j) * ((-b) ** (k - j))
            if j == 0:
                lnc += coef
            else:
                rat += coef * ((b + width) ** j - b ** j) / j
    return rat, lnc


# ---------------------------------------------------------------------------
# Scaling algebra
# ---------------------------------------------------------------------------

def dil_exp(d: int, alpha: Fraction) -> Fraction:
    """dilExp_d(alpha) = 1 - d/(4 alpha) = (4 alpha - d) / (4 alpha)."""
    return 1 - Fraction(d, 4 * alpha)


def energy_exp(d: int, alpha: Fraction) -> Fraction:
    """E(d, alpha) = (d+2)/(2 alpha) - 2. Positive iff alpha < (d+2)/4."""
    return Fraction(d + 2, 2 * alpha) - 2


def velocity_degree(alpha: Fraction) -> Fraction:
    """r_u = 2 alpha - 1. Positive iff alpha > 1/2."""
    return 2 * alpha - 1


def three_walls(d: int, alpha: Fraction) -> bool:
    return alpha > Fraction(1, 2) and alpha > Fraction(d, 4) and alpha < Fraction(d + 2, 4)


def alpha_interval(d: int) -> tuple[Fraction, Fraction]:
    lower = max(Fraction(1, 2), Fraction(d, 4))
    upper = Fraction(d + 2, 4)
    return lower, upper


def ns_exponents(d: int, alpha: Fraction) -> dict[str, Fraction]:
    """Natural DSS exponents for fractional NS: length ~ tau^{mu}, velocity ~ tau^{-p}."""
    mu = Fraction(1, 2 * alpha)
    p = 1 - mu  # = (2 alpha - 1) / (2 alpha)
    # L2 similarity abscissa on |y|^{2w}: lambda = -p + mu (d/2 + w)
    # lambda(0) = E/2. Strict decay iff w < 2 alpha - (d+2)/2.
    return {
        "mu": mu,
        "p": p,
        "lambda0": -p + mu * Fraction(d, 2),
        "w_drift": 2 * alpha - Fraction(d + 2, 2),
        "hardy": Fraction(d - 2, 2),
    }


def drift_margin(c0: Fraction, mu: Fraction, d: int, w: Fraction) -> Fraction:
    """Leading coefficient kappa_inf of the weighted dilation form."""
    return c0 - mu * (d + 2 * w) / 2


def interior_level(c0: Fraction, mu: Fraction, d: int) -> Fraction:
    """Value of the smooth-weight Rayleigh density at the origin."""
    return c0 - mu * Fraction(d, 2)


# ---------------------------------------------------------------------------
# Smooth-weight identity
# ---------------------------------------------------------------------------

def check_bracket_potential() -> None:
    """Smooth weight cures the 2D Hardy catastrophe at the level of -Delta.

    |grad log <y>^w|^2 = w^2 u/(1+u)^2 with u = |y|^2, and
    1/4 - u/(1+u)^2 = (1-u)^2 / (4 (1+u)^2) >= 0.
    The conjugated local form is therefore bounded below by -(w^2/4) ||g||^2.
    """
    for u in (Fraction(0), Fraction(1), Fraction(1, 2), Fraction(3), Fraction(7, 3), Fraction(100)):
        gap = Fraction(1, 4) - u / (1 + u) ** 2
        closed = (1 - u) ** 2 / (4 * (1 + u) ** 2)
        check(gap == closed, f"potential identity {u}")
        check(gap >= 0, f"potential bound {u}")
    check(Fraction(1) / (1 + 1) ** 2 == Fraction(1, 4), "bound sharp at u=1")


def check_smooth_identity() -> None:
    """density = <y>^{2w-2} (kappa_inf |y|^2 + (c0 - mu d/2)).

    Equivalent polynomial identity, checked by expansion in r^2 = s:
    (kappa (1+s) + mu w) = kappa s + (c0 - mu d/2),
    with kappa = c0 - mu (d + 2 w) / 2.
    """
    check_bracket_potential()
    samples = []
    for d in (2, 3, 4, 5):
        for mu in (Fraction(1, 2), Fraction(4, 5), Fraction(2, 3)):
            for c0 in (Fraction(1, 2), Fraction(-1, 5), Fraction(3, 2), Fraction(0)):
                for w in (Fraction(-5, 4), Fraction(-1, 2), Fraction(-2), Fraction(1, 3), 0):
                    samples.append((d, mu, c0, Fraction(w)))
    for d, mu, c0, w in samples:
        kappa = drift_margin(c0, mu, d, w)
        origin = interior_level(c0, mu, d)
        # constant term and slope in s must match on both sides
        check(kappa + mu * w == origin, f"origin factor {(d, mu, c0, w)}")
        for s in (Fraction(0), Fraction(1), Fraction(3, 2), Fraction(8)):
            left = kappa * (1 + s) + mu * w
            right = kappa * s + origin
            check(left == right, f"factor {(d, w, s)}")
        # singular weight has the same kappa and no second term
        # div(y |y|^{2w}) = (d+2w) |y|^{2w}
        # Q/theta^2 = c0 rho - (mu/2) div(y rho) = kappa rho
        div_coeff = d + 2 * w
        kappa_sing = c0 - mu * div_coeff / 2
        check(kappa_sing == kappa, "singular/smooth leading coefficients differ")


def check_divergence_formula() -> None:
    """div(y <y>^{2w}) = (d+2w)<y>^{2w} - 2w <y>^{2w-2}, checked in the s-coordinate.

    y·grad <y>^{2w} = 2 w |y|^2 <y>^{2w-2} = 2 w (<y>^{2w} - <y>^{2w-2}),
    because |y|^2 <y>^{2w-2} = <y>^{2w} - <y>^{2w-2}.
    """
    for d in range(1, 9):
        for w in (Fraction(-5, 4), Fraction(-3, 2), Fraction(-1), Fraction(2), Fraction(0)):
            for s in (Fraction(0), Fraction(1, 4), Fraction(2), Fraction(10)):
                # Compare the algebraic factors, independent of the common (1+s)^{w-1} > 0.
                # |y|^2 <y>^{2w-2} / <y>^{2w-2} = s
                # <y>^{2w} / <y>^{2w-2} = 1+s
                # so |y|^2 <y>^{2w-2} = <y>^{2w} - <y>^{2w-2}.
                y_grad_factor = 2 * w * s  # times <y>^{2w-2}
                div_over_lower = d * (1 + s) + y_grad_factor
                claimed = (d + 2 * w) * (1 + s) - 2 * w
                check(div_over_lower == claimed, f"div {(d, w, s)}")


def check_kernel_commutator() -> dict[str, Fraction]:
    """Kernel form of [<y>^w, (-Delta)^{5/8}] on R^2.

    The integral kernel of (-Delta)^alpha is homogeneous of degree -(d+2 alpha).
    At (d, alpha) = (2, 5/8) that degree is -13/4.

    With m = <y>^w, rho = m^2, and K(z) = |z|^{-13/4},
    D(g) = (1/2) ∬ |g(x)-g(y)|^2 K(x-y) dx dy,
    Q(theta) = (1/2) ∬ weighted_sym K,
    weighted_sym = rho_x theta_x^2 + rho_y theta_y^2 - theta_x theta_y (rho_x+rho_y).
    The samples below check
    |m_x theta_x - m_y theta_y|^2 = weighted_sym + theta_x theta_y (m_x-m_y)^2,
    which is the pointwise identity behind D(m theta) - Q(theta)
    = (1/2) ∬ theta(x) theta(y) |m(x)-m(y)|^2 K(x-y) dx dy.

    For w <= 0 the gradient bound |grad m|^2 <= w^2/4 reduces to
    (1+u)^{-w} >= 1 and to u/(1+u)^2 <= 1/4. For w = -p/q the first
    comparison is the integer inequality (1+u)^p >= 1. The same integer
    power gives 0 < m <= 1, hence |m(x)-m(y)|^2 <= 1.

    Split the error kernel at |z| = 1.
    Inside, |m(x)-m(y)|^2 <= (w^2/4) |z|^2, so the majorant is (w^2/4) |z|^{-5/4}.
    Outside, the majorant is |z|^{-13/4}.
    Radial integrals: 4/3 and 4/5. Both converge.
    The one-derivative majorant |z|^{-9/4} does not (9/4 > 2).

    The unit-circle factor is 2 pi. Schur's test on the positive kernel gives
    |D-Q| <= pi (w^2/3 + 4/5) ||theta||_2^2.
    At w = -5/4 the rational factor equals 317/240.
    D >= 0, so Q is at least minus that constant times ||theta||_2^2.

    The Fourier dissipation is C_{2,5/8} Q, with
    C_{d,alpha} = 2^{2 alpha} Gamma((d+2 alpha)/2) / (pi^{d/2} |Gamma(-alpha)|).
    The rational inputs are the power 2 alpha = 5/4 and the Gamma argument
    (d+2 alpha)/2 = 13/8. The Gamma values themselves are not evaluated.
    """
    d = 2
    alpha = Fraction(5, 8)
    bare = d + 2 * alpha
    check(bare == Fraction(13, 4), "kernel degree 13/4")
    one = bare - 1
    two = bare - 2
    check(one == Fraction(9, 4), "Lipschitz kernel degree")
    check(two == Fraction(5, 4), "squared-difference kernel degree")
    check(one > d, "Lipschitz majorant is not locally integrable")
    check(two < d, "squared majorant is locally integrable")
    check(bare > d, "bare kernel is integrable at infinity")
    # radial pieces: int_0^1 r^{d-1-(d+2a-2)} dr = 1/(2-2a) = 4/3
    # int_1^inf r^{d-1-(d+2a)} dr = 1/(2a) = 4/5
    near_radial = 1 / (2 - 2 * alpha)
    far_radial = 1 / (2 * alpha)
    check(near_radial == Fraction(4, 3), "near radial integral")
    check(far_radial == Fraction(4, 5), "far radial integral")
    check(1 / (d - two) == near_radial, "near exponent")
    check(1 / (bare - d) == far_radial, "far exponent")
    check((d + 2 * alpha) / 2 == Fraction(13, 8), "Riesz Gamma argument")
    check(2 * alpha == Fraction(5, 4), "Riesz power of two")

    samples = (
        (Fraction(1), Fraction(1), Fraction(3), Fraction(5)),
        (Fraction(1), Fraction(1, 2), Fraction(-2), Fraction(4)),
        (Fraction(3, 5), Fraction(1, 7), Fraction(0), Fraction(-3)),
        (Fraction(2, 3), Fraction(4, 5), Fraction(-1, 2), Fraction(8, 3)),
        (Fraction(9, 10), Fraction(1, 10), Fraction(-7, 3), Fraction(1, 4)),
    )
    for mx, my, tx, ty in samples:
        rho_x = mx * mx
        rho_y = my * my
        left = (mx * tx - my * ty) ** 2
        weighted = rho_x * tx * tx + rho_y * ty * ty - tx * ty * (rho_x + rho_y)
        cross = tx * ty * (mx - my) ** 2
        check(left == weighted + cross, "pointwise kernel identity")

    def pi_coeff(w: Fraction) -> Fraction:
        # (1/2) * (2 pi) * ((w^2/4)*near + far) / pi
        piece = (w * w / 4) * near_radial + far_radial
        check(piece == w * w / 3 + Fraction(4, 5), "pi coefficient algebra")
        return piece

    for u in (Fraction(0), Fraction(1), Fraction(1, 3), Fraction(4), Fraction(20)):
        loose = u / (1 + u) ** 2
        check(loose <= Fraction(1, 4), "u/(1+u)^2")
        for a_num, a_den in ((1, 1), (2, 1), (5, 1), (5, 4), (3, 2), (7, 3)):
            # w = -a_num/a_den <= 0. (1+u)^{a_num} >= 1 is the integer certificate
            # that (1+u)^{a_num/a_den} >= 1, hence |grad m|^2 <= w^2/4 and m <= 1.
            check((1 + u) ** a_num >= 1, "integer power certificate")
            w = -Fraction(a_num, a_den)
            check(pi_coeff(w) == w * w / 3 + Fraction(4, 5), "coeff at sample w")
    threshold = pi_coeff(Fraction(-5, 4))
    check(threshold == Fraction(317, 240), "coeff at w=-5/4")
    return {
        "kernel_degree": bare,
        "kernel_one": one,
        "kernel_two": two,
        "commutator_pi_coeff": threshold,
        "riesz_gamma_arg": Fraction(13, 8),
    }


def check_hardy_squares() -> dict[str, Fraction]:
    """Squared Hardy constants ((d-2)/2)^2.

    d = 4 gives +1. d = 2 gives 0. At (d, alpha) = (4, 1) the drift wall
    w = -1 saturates the 4D constant, and dilExp_4(1) = 0.
    """
    squares = {d: Fraction(d - 2, 2) ** 2 for d in (2, 3, 4)}
    check(squares[2] == 0, "2D Hardy square")
    check(squares[3] == Fraction(1, 4), "3D Hardy square")
    check(squares[4] == 1, "4D Hardy square")
    check(dil_exp(4, Fraction(1)) == 0, "dilExp on the Hardy wall")
    check((-Fraction(1)) ** 2 == squares[4], "touch saturates the 4D constant")
    return {"hardy_2": squares[2], "hardy_3": squares[3], "hardy_4": squares[4]}


# ---------------------------------------------------------------------------
# 2D modified SQG
# ---------------------------------------------------------------------------

MSQG_ALPHA = Fraction(5, 8)
MSQG_BETA = Fraction(3, 2)
MSQG_D = 2


def msqg_exponents() -> dict[str, Fraction]:
    alpha = MSQG_ALPHA
    beta = MSQG_BETA
    mu = Fraction(1, 2 * alpha)  # 4/5
    p_u = 1 - mu  # 1/5
    p_theta = 1 - beta * mu  # -1/5
    r_u = p_u / mu
    r_theta = p_theta / mu
    check(mu == Fraction(4, 5), "mu")
    check(p_u == Fraction(1, 5), "p_u")
    check(p_theta == Fraction(-1, 5), "p_theta")
    check(r_u == Fraction(1, 4), "r_u")
    check(r_u == 2 * alpha - 1, "r_u = 2 alpha - 1")
    check(r_theta == Fraction(-1, 4), "r_theta")
    check(dil_exp(2, alpha) == Fraction(1, 5), "dilExp_2(5/8)")
    check(three_walls(2, alpha), "mSQG walls")
    lam_shift = Fraction(4, 5)  # coefficient of w in lambda
    # lambda(w) = -p_theta + mu (d/2 + w) = 1 + (4/5) w
    check(-p_theta + mu * (1 + 0) == 1, "lambda(0)")
    check(-p_theta + mu * (1 + Fraction(-5, 4)) == 0, "lambda(-5/4)")
    check(-p_theta + mu * (1 + Fraction(-3, 2)) == Fraction(-1, 5), "lambda(-3/2)")
    return {
        "mu": mu,
        "p_u": p_u,
        "p_theta": p_theta,
        "r_u": r_u,
        "r_theta": r_theta,
        "c0": p_theta,
        "lambda_at_zero": Fraction(1),
        "lambda_coeff": lam_shift,
        "w_threshold": Fraction(-5, 4),
        "interior": interior_level(p_theta, mu, MSQG_D),
    }


def _pow_int_1ps(n: int, upper: int, power: int) -> tuple[Fraction, Fraction]:
    """int_0^upper s^n / (1+s)^power ds = rat + lnc * ln(1+upper), power in {1, 2}."""
    rat = Fraction(0)
    lnc = Fraction(0)
    for k in range(n + 1):
        coef = Fraction(binom(n, k) * ((-1) ** (n - k)))
        if power == 1:
            if k == 0:
                lnc += coef
            else:
                rat += coef * ((1 + upper) ** k - 1) / k
        elif power == 2:
            if k == 0:
                rat += coef * (1 - Fraction(1, 1 + upper))
            elif k == 1:
                lnc += coef
            else:
                rat += coef * ((1 + upper) ** (k - 1) - 1) / (k - 1)
        else:
            raise CheckFailure("power")
    return rat, lnc


def _poly_int(coeffs: list[Fraction], upper: int, power: int) -> tuple[Fraction, Fraction]:
    rat = Fraction(0)
    lnc = Fraction(0)
    for n, c in enumerate(coeffs):
        if c == 0:
            continue
        r, ell = _pow_int_1ps(n, upper, power)
        rat += c * r
        lnc += c * ell
    return rat, lnc


def msqg_test_quadratic(upper: int) -> dict[str, Fraction]:
    """Rayleigh numerator of h=(1-s/S)^2 is A + B w + C w^2, with ln(1+S) affine coeffs.

    Returns coefficients so num = (A0+A1 L) + (B0+B1 L) w + (C0+C1 L) w^2,
    and den = mass/pi = S/5, kin/pi = 4/3.
    """
    s_cap = upper
    h2 = [Fraction(binom(4, k) * ((-1) ** k), s_cap ** k) for k in range(5)]
    sp = [Fraction(0)] * 6
    for n, c in enumerate(h2):
        sp[n + 1] = c
    r_s, l_s = _poly_int(sp, s_cap, 1)
    r_p, l_p = _poly_int(h2, s_cap, 1)
    r_v, l_v = _poly_int(sp, s_cap, 2)
    kin = Fraction(4, 3)
    # kappa = -1 - (4/5) w
    # num = kin - int p/(1+s) + kappa * int s p/(1+s) - w^2 int s p /(1+s)^2
    a0 = kin - r_p - r_s
    a1 = -l_p - l_s
    b0 = -Fraction(4, 5) * r_s
    b1 = -Fraction(4, 5) * l_s
    c0 = -r_v
    c1 = -l_v
    return {
        "A0": a0,
        "A1": a1,
        "B0": b0,
        "B1": b1,
        "C0": c0,
        "C1": c1,
        "den": Fraction(s_cap, 5),
        "S": Fraction(s_cap),
    }


def msqg_local_form_negative() -> dict[str, Fraction]:
    """Every real w makes the local Dirichlet + drift form indefinite on <y>^{2w}.

    For w <= -5/4 the explicit profile h(s) = (1 - s/8)^2 has negative Rayleigh
    quotient. For w > -5/4 the exterior abscissa kappa_inf is already negative,
    so wide profiles have negative Rayleigh quotient.
    """
    data = msqg_exponents()
    check(data["interior"] == -1, "interior defect equals -1")
    quad = msqg_test_quadratic(8)
    llo, lhi = ln1p_bounds(quad["S"], 80)
    check(lhi - llo < Fraction(1, 10 ** 9), "ln(9) enclosure")

    def aff(u0: Fraction, u1: Fraction, ell: Fraction) -> Fraction:
        return u0 + u1 * ell

    # C(L) = int - s h^2 / (1+s)^2 < 0, so the parabola in w opens downward.
    for ell in (llo, lhi):
        check(aff(quad["C0"], quad["C1"], ell) < 0, "parabola opens down")
    # vertex w* = -B/(2C) is monotone in L because d/dL of B/C has constant sign.
    b0, b1 = quad["B0"], quad["B1"]
    c0, c1 = quad["C0"], quad["C1"]
    cross = b1 * c0 - b0 * c1
    # (B/C)' = cross / C^2, so |vertex'| <= |cross| / (2 C^2) while C stays negative.
    c_abs = min(-aff(c0, c1, llo), -aff(c0, c1, lhi))
    check(c_abs > 0, "C stays negative on the enclosure")
    vertices = []
    for ell in (llo, lhi):
        vertices.append(-aff(b0, b1, ell) / (2 * aff(c0, c1, ell)))
    drop = abs(cross) * (lhi - llo) / (2 * c_abs * c_abs)
    check(min(vertices) - drop > Fraction(-5, 4), "vertex above -5/4 on the whole enclosure")

    def num_at(w: Fraction, ell: Fraction) -> Fraction:
        return (
            aff(quad["A0"], quad["A1"], ell)
            + aff(b0, b1, ell) * w
            + aff(c0, c1, ell) * w * w
        )

    def num_upper(w: Fraction) -> Fraction:
        return max(num_at(w, llo), num_at(w, lhi))

    w0 = Fraction(-5, 4)
    r_thr = num_upper(w0) / quad["den"]
    check(r_thr < 0, "threshold Rayleigh upper bound is not negative")
    # For every L in the enclosure, C(L)<0 and vertex(L)>-5/4, so on w<=-5/4
    # the quadratic is at most its value at w=-5/4, which is <= num_upper(w0).
    for ell in (llo, lhi):
        aa = aff(c0, c1, ell)
        bb = aff(b0, b1, ell)
        vert = -bb / (2 * aa)
        check(aa < 0 and vert > w0, "endpoint opens down with vertex past the cut")
        check(2 * w0 - 2 * vert < 0, "uniform left-of-vertex sign")
        for w in (w0, Fraction(-3, 2), Fraction(-4), Fraction(-100)):
            factor = (w - w0) * aa * (w + w0 - 2 * vert)
            check(num_at(w, ell) - num_at(w0, ell) == factor, "quadratic factor")
            check(factor <= 0, "numerator does not increase left of the threshold")
            check(num_at(w, ell) <= num_upper(w0), "dominated by the threshold upper bound")

    # Exterior side w > -5/4: kappa_inf < 0. The Gaussian Rayleigh is
    # a + kappa + (4w/5) a J - w^2 a ((1+a) J - 1), and J(1/n^2) <= 2 n.
    def msqg_gaussian_upper(w: Fraction, n: int) -> Fraction:
        a = Fraction(1, n * n)
        kappa = -(1 + Fraction(4, 5) * w)
        const = kappa + a + (w * w) * a
        coeff = a * (Fraction(4, 5) * w - (w * w) * (1 + a))
        if coeff >= 0:
            return const + coeff * j_cap(n)
        return const

    for a in (Fraction(1, 4), Fraction(1), Fraction(1, 9)):
        for w in (Fraction(-2), Fraction(-5, 4), Fraction(-1), Fraction(0), Fraction(1)):
            kappa = -(1 + Fraction(4, 5) * w)
            for jay in (Fraction(0), Fraction(1, 3), Fraction(2)):
                expanded = (
                    a
                    + kappa
                    + Fraction(4, 5) * w * a * jay
                    - (w * w) * a * ((1 + a) * jay - 1)
                )
                affine = (
                    kappa
                    + a
                    + (w * w) * a
                    + a * jay * (Fraction(4, 5) * w - (w * w) * (1 + a))
                )
                check(expanded == affine, "mSQG Gaussian algebra")

    for w in (Fraction(-1), Fraction(-6, 5), Fraction(0), Fraction(1)):
        kappa = -(1 + Fraction(4, 5) * w)
        check(w > Fraction(-5, 4) and kappa < 0, "exterior side")
        found = False
        for n in range(1, 4000):
            if msqg_gaussian_upper(w, n) < 0:
                found = True
                break
        check(found, f"no exterior witness for {w}")
    return {"test_R_upper_at_-5/4": r_thr, "ln9_lower": llo, "ln9_upper": lhi}


# ---------------------------------------------------------------------------
# 4D Navier-Stokes
# ---------------------------------------------------------------------------

def check_four_d_polynomial_nogo() -> None:
    """No real polynomial weight |y|^{2w} is strictly coercive at (d, alpha) = (4, 1).

    Drift abscissa lambda(w) = (1+w)/2, negative iff w < -1.
    Hardy constant ((d-2)/2)^2 = 1, so the Dirichlet form is bounded below
    iff w^2 <= 1. The two strict conditions w < -1 and w^2 < 1 do not meet.
    At the touch w = -1 both margins are zero, and the homogeneous form
    scales to infimum 0.
    """
    d = 4
    alpha = Fraction(1)
    check(dil_exp(d, alpha) == 0, "dilExp_4(1)")
    check(not three_walls(d, alpha), "4D classical NS is not inside the open polytope")
    ex = ns_exponents(d, alpha)
    check(ex["mu"] == Fraction(1, 2), "mu")
    check(ex["p"] == Fraction(1, 2), "p")
    check(ex["lambda0"] == Fraction(1, 2), "lambda(0)")
    check(ex["w_drift"] == -1, "drift threshold")
    check(ex["hardy"] == 1, "Hardy radius")
    # strict windows are disjoint
    # drift: w < -1; Hardy strict: -1 < w < 1.
    check(ex["w_drift"] == -ex["hardy"], "thresholds touch")
    for w in (Fraction(-2), Fraction(-3, 2), Fraction(-1), Fraction(-1, 2), Fraction(0), Fraction(2)):
        lam = Fraction(1, 2) + w / 2  # -p + mu (d/2 + w)
        check(lam == (1 + w) / 2, "lambda formula")
        hardy_ok = w * w < 1
        drift_ok = w < -1
        check(not (hardy_ok and drift_ok), f"false window at {w}")
    # alpha > 1 opens a gap. At alpha = 5/4, d = 4:
    opened = ns_exponents(4, Fraction(5, 4))
    check(opened["w_drift"] == Fraction(-1, 2), "opened upper edge")
    check(-opened["hardy"] < opened["w_drift"], "open interval (-1, -1/2)")
    check(three_walls(4, Fraction(5, 4)), "hyperdissipative 4D sits in the polytope")
    # Exterior-only, support in |y| >= R: 1/r^2 <= 1/R^2 and grad^2 >= 0, so
    # the polynomial form is at least (kappa - w^2/R^2) ||g||^2.
    # Global strict coercivity is still empty; a large exterior is not.
    w_ext = Fraction(-2)
    kappa_ext = -(1 + w_ext) / 2
    check(kappa_ext == Fraction(1, 2), "exterior kappa at w=-2")
    radius = 4
    margin = kappa_ext - (w_ext * w_ext) / (radius * radius)
    check(margin == Fraction(1, 4), "exterior margin at R=4")
    # Smooth weight, same w: W = 1/2 - 5/(1+s) + 4/(1+s)^2,
    # and W - 1/4 = (s^2 - 18 s - 3) / (4 (1+s)^2).
    s_far = 20
    far_num = s_far * s_far - 18 * s_far - 3
    smooth_w = (
        Fraction(1, 2)
        - Fraction(5, 1 + s_far)
        + Fraction(4, (1 + s_far) ** 2)
    )
    check(
        smooth_w - Fraction(1, 4) == Fraction(far_num, 4 * (1 + s_far) ** 2),
        "smooth far-field rewrite",
    )
    check(far_num > 0 and smooth_w > Fraction(1, 4), "smooth exterior margin")


def gaussian_rayleigh_identity(a: Fraction, w: Fraction, jay: Fraction) -> Fraction:
    """Closed form of the 4D Gaussian Rayleigh quotient, J(a) supplied as a value.

    g = exp(-a |y|^2 / 2). The quotient equals
    kappa_inf + a (2 + w/2) - (w/2) a^2 J - w^2 a^2 I2,
    with I2 = 1 + 1/a - (2+a) J and kappa_inf = -(1+w)/2.
    """
    i2 = 1 + 1 / a - (2 + a) * jay
    kappa = -(1 + w) / 2
    return kappa + a * (2 + w / 2) - (w / 2) * a * a * jay - (w * w) * a * a * i2


def check_gaussian_reduction() -> None:
    """The closed form matches the integral definition on a grid of rational points."""
    for a in (Fraction(1, 2), Fraction(1), Fraction(2), Fraction(1, 4)):
        for w in (Fraction(-4), Fraction(-1), Fraction(0), Fraction(1), Fraction(-16, 5)):
            for jay in (Fraction(0), Fraction(1, 2), Fraction(2, 3), Fraction(9, 10)):
                i1 = 1 / a ** 2 - 1 / a + jay
                i2 = 1 + 1 / a - (2 + a) * jay
                direct = (
                    2 * a
                    - Fraction(1, 2)
                    - (w / 2) * a * a * i1
                    - (w * w) * a * a * i2
                )
                check(direct == gaussian_rayleigh_identity(a, w, jay), f"reduction {(a, w)}")


def j_cap(n: int) -> int:
    """J(1/n^2) <= 2 n, with the arithmetic of the split checked.

    Integrand e^{-a s}/(1+s), a=1/n^2. On [0, n] it is at most 1, so that
    piece is at most n. On [n, infinity] it is at most e^{-a s}/n, and
    int_n^inf e^{-a s} ds = e^{-a n}/a <= 1/a. Then (1/n)*(1/a) = n.
    """
    check(n >= 1, "n")
    a = Fraction(1, n * n)
    check(a * n == Fraction(1, n), "split point")
    tail = Fraction(1, n) * (1 / a)
    check(tail == n, "exponential tail <= n")
    return 2 * n


def gaussian_upper(w: Fraction, n: int) -> Fraction:
    """Rational upper bound on the 4D Gaussian Rayleigh quotient at a = 1/n^2.

    Uses J(a) <= 2 n and the exact affine expression in J. The coefficient of J
    selects the endpoint of [0, J_max] that maximises the quotient.
    """
    check(n >= 1, "n")
    a = Fraction(1, n * n)
    jmax = j_cap(n)
    kappa = -(1 + w) / 2
    const = kappa + a * (2 + w / 2) - (w * w) * a * a * (1 + 1 / a)
    coeff = a * a * (-(w / 2) + (w * w) * (2 + a))
    if coeff >= 0:
        return const + coeff * jmax
    return const


def check_four_d_smooth_obstructions() -> dict[str, Fraction]:
    """Proved complement of the smooth-weight window at d = 4, alpha = 1.

    * w > -1: some Gaussian has negative Rayleigh quotient.
    * w = -1: kappa_inf = 0, and wide Gaussians make the quotient arbitrarily small,
      so no uniform positive margin exists.
    * w <= -16/5: the Gaussian of variance parameter a = 1/2 has negative Rayleigh quotient.
      The w-parabola opens downward and its axis -I1/(4 I2) lies to the right of
      -16/5, so every more negative weight is smaller on that Gaussian.
    """
    check_gaussian_reduction()
    # The affine expression agrees with the closed form for every admissible J.
    for a in (Fraction(1, 4), Fraction(1), Fraction(1, 9)):
        for w in (Fraction(-3), Fraction(-1), Fraction(0), Fraction(2), Fraction(-1, 2)):
            for jay in (Fraction(0), Fraction(1, 3), Fraction(4)):
                const = (
                    -(1 + w) / 2
                    + a * (2 + w / 2)
                    - (w * w) * a * a * (1 + 1 / a)
                )
                coeff = a * a * (-(w / 2) + (w * w) * (2 + a))
                check(
                    gaussian_rayleigh_identity(a, w, jay) == const + coeff * jay,
                    "affine J match",
                )

    def witness_negative(w: Fraction) -> int:
        check(w > -1, "witness side")
        for n in range(1, 400):
            if gaussian_upper(w, n) < 0:
                return n
        raise CheckFailure(f"no negative Gaussian bound for {w}")

    for w in (
        Fraction(-1, 2),
        Fraction(-4, 5),
        Fraction(-1, 100),
        Fraction(0),
        Fraction(1, 2),
        Fraction(3),
        Fraction(10),
    ):
        witness_negative(w)

    # At w = -1 the same bound tends to 0, so the margin is not a positive constant.
    w_touch = Fraction(-1)
    saw_small = False
    for n in (4, 8, 16, 32):
        up = gaussian_upper(w_touch, n)
        if up < Fraction(1, 20):
            saw_small = True
    check(saw_small, "w=-1 Gaussian family does not approach 0")

    # w <= -16/5 via enclosed J(1/2).
    a = Fraction(1, 2)
    j_lo, j_hi = J_bounds(a)
    # R = -319/50 + (34/5) J   at w = -16/5, derived below and checked.
    w = Fraction(-16, 5)
    # Verify the linear expression against the closed form at the enclosure endpoints.
    def specialized(jay: Fraction) -> Fraction:
        return gaussian_rayleigh_identity(a, w, jay)

    # Algebraic reduction to A + B J, checked by two-point fit and a third probe.
    v0 = specialized(Fraction(0))
    v1 = specialized(Fraction(1))
    slope = v1 - v0
    check(specialized(Fraction(3, 7)) == v0 + slope * Fraction(3, 7), "affine in J")
    # Upper bound of R uses the larger J because slope = 34/5 > 0.
    check(slope > 0, "J slope")
    r_upper = v0 + slope * j_hi
    check(r_upper < 0, "Gaussian at w=-16/5 is non-negative")
    # Vertex of w |-> R at fixed a=1/2, J in the enclosure.
    # I1 = 2 + J, I2 = 3 - (5/2) J, vertex = I1 / (4 I2).
    for jay in (j_lo, j_hi):
        i1 = 2 + jay
        i2 = 3 - Fraction(5, 2) * jay
        check(i2 > 0, "I2")
        positive_ratio = i1 / (4 * i2)
        check(positive_ratio > 0, "I1/(4 I2)")
        # R = A w^2 + B w + const with A = -a^2 I2 < 0 and B = -(a^2 I1)/2.
        # The axis is -B/(2A) = -I1/(4 I2), which lies to the right of -16/5.
        aa = -(a * a) * i2
        bb = -(a * a) * i1 / 2
        axis = -bb / (2 * aa)
        check(aa < 0 and axis == -positive_ratio, "axis from coefficients")
        check(axis > w, "cut lies left of the axis")
        check(specialized(jay) <= r_upper, "endpoint below the J-upper bound")
        for w_more in (w, Fraction(-4), Fraction(-6), Fraction(-20), Fraction(-1000)):
            diff = gaussian_rayleigh_identity(a, w_more, jay) - specialized(jay)
            factor = (w_more - w) * aa * (w_more + w - 2 * axis)
            check(diff == factor, "4D weight factor")
            check(factor <= 0, "more negative weight is smaller")
    return {
        "J_lower": j_lo,
        "J_upper": j_hi,
        "R_upper_w_-16/5": r_upper,
        "w_cut": Fraction(-16, 5),
    }


# ---------------------------------------------------------------------------
# Hall-MHD
# ---------------------------------------------------------------------------

def hall_exponents(p_u: Fraction, p_b: Fraction, mu: Fraction) -> dict[str, Fraction]:
    return {
        "time_u": p_u + 1,
        "inertia": 2 * p_u + mu,
        "visc_u": p_u + 2 * mu,
        "lorentz": 2 * p_b + mu,
        "time_b": p_b + 1,
        "ideal": p_u + p_b + mu,
        "resist": p_b + 2 * mu,
        "hall": 2 * p_b + 2 * mu,
    }


def check_hall() -> dict[str, Fraction]:
    """No mu > 0 balances viscosity, inertia, Lorentz, ideal induction, and Hall.

    Classical DSS (p_u, p_B, mu) = (1/2, 1/2, 1/2) makes the Hall exponent
    larger than the ideal exponent by exactly 1/2, i.e. a factor (T-t)^{-1/2}.
    The Hall-critical choice p_B = 0, p_u = 1/2, mu = 1/2 balances Hall with
    the induction clock and drops the Lorentz force by (T-t)^{+1}.
    """
    classic = hall_exponents(Fraction(1, 2), Fraction(1, 2), Fraction(1, 2))
    check(classic["time_u"] == classic["visc_u"] == classic["inertia"], "NS balance")
    check(classic["time_u"] == classic["lorentz"], "Lorentz balance")
    check(classic["time_b"] == classic["ideal"] == classic["resist"], "ideal MHD balance")
    check(classic["hall"] - classic["time_b"] == Fraction(1, 2), "Hall excess 1/2")
    check(classic["hall"] == 2, "Hall exponent -2")
    check(classic["time_b"] == Fraction(3, 2), "ideal exponent -3/2")
    hall_shift = classic["hall"] - classic["ideal"]
    check(hall_shift == Fraction(1, 2) + Fraction(1, 2) - Fraction(1, 2), "one-derivative formula")
    check(hall_shift == Fraction(1, 2), "classical Hall minus ideal")

    # Forced by viscosity + ideal induction + Hall, Lorentz then fails by 1.
    mu = Fraction(1, 2)
    p_u = 1 - mu
    p_b = 1 - 2 * mu
    check(p_u == Fraction(1, 2) and p_b == 0, "Hall-critical amplitudes")
    forced = hall_exponents(p_u, p_b, mu)
    check(forced["time_u"] == forced["visc_u"], "visc")
    check(forced["time_b"] == forced["ideal"] == forced["hall"] == forced["resist"], "Hall balance")
    check(forced["time_u"] - forced["lorentz"] == 1, "Lorentz deficit +1")

    # Inviscid Hall-MHD: mu free, still inconsistent unless mu = 0.
    # p_u = 1 - mu, p_B = 1 - 2 mu, inertia exponent 2 - mu, Lorentz exponent 2 - 3 mu.
    # Equality forces mu = 0.
    for mu_try in (Fraction(1, 2), Fraction(1, 3), Fraction(2), Fraction(1, 10)):
        gap = (2 - mu_try) - (2 - 3 * mu_try)
        check(gap == 2 * mu_try, "inviscid gap")
        check(gap != 0, "inviscid obstruction")

    # Real obstruction, reduced on an affine grid. The differences are affine,
    # and the grid pins the coefficients down.
    for p_u in (Fraction(-1), Fraction(0), Fraction(1, 2), Fraction(1), Fraction(3)):
        for p_b in (Fraction(-1), Fraction(0), Fraction(1, 2), Fraction(1), Fraction(2)):
            for mu_try in (Fraction(1, 10), Fraction(1, 2), Fraction(1), Fraction(3)):
                ex = hall_exponents(p_u, p_b, mu_try)
                check(ex["visc_u"] - ex["inertia"] == mu_try - p_u, "visc minus inertia")
                check(ex["lorentz"] - ex["visc_u"] == 2 * p_b - p_u - mu_try, "Lorentz minus visc")
                check(ex["time_b"] - ex["ideal"] == 1 - p_u - mu_try, "time minus ideal")
                check(ex["hall"] - ex["time_b"] == p_b + 2 * mu_try - 1, "Hall minus time")
                check(ex["resist"] - ex["time_b"] == 2 * mu_try - 1, "resist minus time")
                # curl((curl B) x B) versus curl(u x B): one extra derivative on B.
                check(ex["hall"] - ex["ideal"] == p_b + mu_try - p_u, "Hall minus ideal")
                if p_b == p_u:
                    check(ex["hall"] - ex["ideal"] == mu_try, "shift equals one derivative")
    # visc = inertia and Lorentz = visc force p_u = p_B = mu.
    # time_B = ideal then forces 1 = 2 mu, so mu = 1/2.
    # Hall - time_B is then 1/2.
    forced_mu = Fraction(1, 2)
    check(1 - forced_mu - forced_mu == 0, "mu pinned at 1/2")
    forced_excess = forced_mu + 2 * forced_mu - 1
    check(forced_excess == Fraction(1, 2), "pinned Hall excess")
    check(forced_excess != 0, "pinned exponents do not meet")

    # Exhaustive rational search: no solution with denominator <= 12.
    found = False
    for den in range(1, 13):
        for pu_n in range(-den, 3 * den + 1):
            for pb_n in range(-den, 3 * den + 1):
                for mu_n in range(1, 3 * den + 1):
                    ex = hall_exponents(
                        Fraction(pu_n, den), Fraction(pb_n, den), Fraction(mu_n, den)
                    )
                    if (
                        ex["time_u"] == ex["visc_u"] == ex["lorentz"]
                        and ex["time_b"] == ex["ideal"] == ex["hall"]
                    ):
                        found = True
    check(not found, "rational search hit a forbidden balance")
    return {
        "hall_minus_ideal": hall_shift,
        "lorentz_deficit_when_hall_balanced": Fraction(1),
        "hall_critical_p_B": Fraction(0),
        "hall_critical_p_u": Fraction(1, 2),
    }


# ---------------------------------------------------------------------------
# 3-wall polytope
# ---------------------------------------------------------------------------

def check_polytope() -> dict[str, Fraction]:
    rows = []
    for d in range(1, 9):
        lo, hi = alpha_interval(d)
        check(lo < hi, f"empty at d={d}")
        length = hi - lo
        if d == 1:
            check(length == Fraction(1, 4), "d=1 length")
        else:
            check(length == Fraction(1, 2), f"d={d} length")
        check(three_walls(d, (lo + hi) / 2), "midpoint")
        check(not three_walls(d, lo), "lower wall closed")
        check(not three_walls(d, hi), "upper wall closed")
        # polynomial weight window opens exactly for alpha > 1, inside the polytope
        ex_mid = ns_exponents(d, (lo + hi) / 2)
        _ = ex_mid
        rows.append((d, lo, hi, length))
    check(three_walls(3, Fraction(1)), "3D NS")
    check(dil_exp(3, Fraction(1)) == Fraction(1, 4), "dilExp_3(1)")
    check(energy_exp(3, Fraction(1)) == Fraction(1, 2), "E_3(1)")
    check(velocity_degree(Fraction(1)) == 1, "r_u classical")
    # 2 dilExp + E = 1/alpha
    for d in range(1, 8):
        for alpha in (Fraction(1), Fraction(5, 8), Fraction(5, 4), Fraction(3, 2), Fraction(7, 4)):
            if alpha <= 0:
                continue
            total = 2 * dil_exp(d, alpha) + energy_exp(d, alpha)
            check(total == 1 / alpha, f"balance {(d, alpha)}")
    # monotonicity of the left edge for d >= 2
    for d in range(2, 8):
        lo, hi = alpha_interval(d)
        lo2, hi2 = alpha_interval(d + 1)
        check(lo2 == lo + Fraction(1, 4), "left edge steps by 1/4")
        check(hi2 == hi + Fraction(1, 4), "right edge steps by 1/4")
        overlap = hi - lo2
        check(overlap == Fraction(1, 4), "adjacent overlap")
    # Lions edge and SQG critical edge are not interior.
    check(not three_walls(3, Fraction(5, 4)), "Lions edge")
    check(energy_exp(3, Fraction(5, 4)) == 0, "E=0 on Lions edge")
    check(not three_walls(2, Fraction(1, 2)), "critical SQG")
    check(dil_exp(2, Fraction(1, 2)) == 0, "dilExp vanishes at alpha=1/2, d=2")
    # weight window iff alpha > 1
    for d in (3, 4, 5, 6):
        for alpha in (Fraction(1), Fraction(5, 4), Fraction(3, 2)):
            ex = ns_exponents(d, alpha)
            gap = ex["w_drift"] - (-ex["hardy"])
            # gap = 2 alpha - (d+2)/2 + (d-2)/2 = 2 alpha - 2
            check(gap == 2 * alpha - 2, "gap formula")
            check((gap > 0) == (alpha > 1), "window iff alpha > 1")
    # 3D NS touch
    ns3 = ns_exponents(3, Fraction(1))
    check(ns3["w_drift"] == Fraction(-1, 2), "3D drift threshold")
    check(ns3["hardy"] == Fraction(1, 2), "3D Hardy")
    check(ns3["lambda0"] == Fraction(1, 4), "3D lambda(0) = dil? no, lambda0 = E/2 = 1/4")
    # Boussinesq scalar abscissa at the NS weight
    # lambda_theta(w) = -3/2 + (1/2)(3/2 + w) = -3/4 + w/2
    lam_b = Fraction(-3, 4) + Fraction(-1, 2) / 2
    check(lam_b == -1, "Boussinesq lambda(-1/2)")
    lam_mhd = Fraction(1, 4) + Fraction(-1, 2) / 2
    check(lam_mhd == 0, "MHD/NS lambda(-1/2)")
    return {
        "dilExp_3_1": dil_exp(3, Fraction(1)),
        "dilExp_4_1": dil_exp(4, Fraction(1)),
        "length_d_ge_2": Fraction(1, 2),
        "boussinesq_lambda_at_ns_weight": lam_b,
    }


# ---------------------------------------------------------------------------
# Radial spectral test for the 4D smooth weight (numerical evidence)
# ---------------------------------------------------------------------------

def _fem_ground(w: float, t0: float, t1: float, n_elem: int) -> float:
    """Lowest Rayleigh quotient of e^{-2t} (dpsi/dt)^2 + W(e^t) psi^2 on a hat basis."""
    h = (t1 - t0) / n_elem
    gauss = 1.0 / math.sqrt(3.0)
    ad = [0.0] * (n_elem + 1)
    al = [0.0] * n_elem
    md = [0.0] * (n_elem + 1)
    ml = [0.0] * n_elem
    for e in range(n_elem):
        ta = t0 + e * h
        tb = ta + h
        for sign in (-1.0, 1.0):
            tg = 0.5 * (ta + tb) + sign * 0.5 * h * gauss
            wt = 0.5 * h
            s = math.exp(2.0 * tg)
            rho = math.exp(-2.0 * tg)
            pot = -0.5 - (w / 2.0) * s / (1.0 + s) - (w * w) * s / (1.0 + s) ** 2
            stiff = rho / (h * h)
            pl = (tb - tg) / h
            pr = (tg - ta) / h
            ad[e] += wt * (stiff + pot * pl * pl)
            ad[e + 1] += wt * (stiff + pot * pr * pr)
            al[e] += wt * (-stiff + pot * pl * pr)
            md[e] += wt * pl * pl
            md[e + 1] += wt * pr * pr
            ml[e] += wt * pl * pr
    n = n_elem - 1
    diag = ad[1:n_elem]
    sub = al[1:n_elem - 1]
    mass_d = md[1:n_elem]
    mass_l = ml[1:n_elem - 1]
    sigma = -1.5
    dd = [diag[i] - sigma * mass_d[i] for i in range(n)]
    dl = [sub[i] - sigma * mass_l[i] for i in range(n - 1)]
    du = dl[:]
    ac = dd[:]
    cp = [0.0] * (n - 1)
    cp[0] = du[0] / ac[0]
    for i in range(1, n - 1):
        ac[i] -= dl[i - 1] * cp[i - 1]
        cp[i] = du[i] / ac[i]
    ac[n - 1] -= dl[n - 2] * cp[n - 2]
    v = [math.exp(-0.5 * ((t0 + (i + 1) * h) ** 2) / 9.0) for i in range(n)]
    lam = 0.0
    for _ in range(18):
        rhs = [mass_d[i] * v[i] for i in range(n)]
        for i in range(n - 1):
            rhs[i] += mass_l[i] * v[i + 1]
            rhs[i + 1] += mass_l[i] * v[i]
        y = [0.0] * n
        y[0] = rhs[0] / ac[0]
        for i in range(1, n):
            y[i] = (rhs[i] - dl[i - 1] * y[i - 1]) / ac[i]
        for i in range(n - 2, -1, -1):
            y[i] -= cp[i] * y[i + 1]
        my = [mass_d[i] * y[i] for i in range(n)]
        for i in range(n - 1):
            my[i] += mass_l[i] * y[i + 1]
            my[i + 1] += mass_l[i] * y[i]
        nrm = sum(y[i] * my[i] for i in range(n))
        check(nrm > 0, "FEM mass")
        scale = 1.0 / math.sqrt(nrm)
        v = [y[i] * scale for i in range(n)]
        av = [diag[i] * v[i] for i in range(n)]
        for i in range(n - 1):
            av[i] += sub[i] * v[i + 1]
            av[i + 1] += sub[i] * v[i]
        lam = sum(v[i] * av[i] for i in range(n))
    return lam


def spectral_window() -> dict[str, float]:
    """Numerical ground states. Signs inside (-3, -1) are evidence, not a proof."""
    coarse = {}
    fine = {}
    for w in (-2.0, -1.5, -2.5, -4.0, -1.0, -3.2):
        coarse[w] = _fem_ground(w, -5.0, 8.0, 180)
        fine[w] = _fem_ground(w, -6.0, 9.0, 360)
    check(fine[-2.0] > 0.15, "spectral center not positive")
    check(fine[-1.5] > 0.1, "spectral -3/2")
    check(fine[-2.5] > 0.1, "spectral -5/2")
    check(fine[-4.0] < -0.5, "spectral -4 not negative")
    check(fine[-3.2] < -0.05, "spectral -3.2 not negative")
    check(abs(fine[-2.0] - coarse[-2.0]) < 0.03, "refinement drift at w=-2")
    check(abs(fine[-4.0] - coarse[-4.0]) < 0.05, "refinement drift at w=-4")
    # w = -1 has kappa_inf = 0; the computed value must not show a definite gap.
    check(fine[-1.0] < 0.05, "false gap at w=-1")
    return {f"{w:.1f}": fine[w] for w in fine}


# ---------------------------------------------------------------------------
# Failure-path controls (not mutation tests)
# ---------------------------------------------------------------------------

def _expect_failure(fn, msg: str) -> None:
    try:
        fn()
    except CheckFailure:
        return
    raise CheckFailure("failure-path control was not caught: " + msg)


def failure_path_controls() -> int:
    """Check that intentionally false comparisons raise, not checker sensitivity."""
    caught = 0

    def bad_dil():
        check(dil_exp(4, Fraction(1)) == Fraction(1, 4), "planted dilExp")

    def bad_wall():
        check(three_walls(4, Fraction(1)), "planted wall")

    def bad_hall():
        ex = hall_exponents(Fraction(1, 2), Fraction(1, 2), Fraction(1, 2))
        check(ex["hall"] == ex["time_b"], "planted Hall balance")

    def bad_lambda():
        data = msqg_exponents()
        # recompute threshold value and demand the wrong sign
        check(1 + Fraction(4, 5) * Fraction(-5, 4) == Fraction(1, 5), "planted lambda")
        _ = data

    def bad_hardy():
        check(Fraction(2 - 2, 2) ** 2 == 1, "planted 2D Hardy constant")

    def bad_bouss():
        check(Fraction(-3, 4) + Fraction(-1, 2) / 2 == 0, "planted Boussinesq gap")

    def bad_kernel():
        check(Fraction(2) + 2 * Fraction(5, 8) == 3, "planted kernel degree")

    for fn in (bad_dil, bad_wall, bad_hall, bad_lambda, bad_hardy, bad_bouss, bad_kernel):
        _expect_failure(fn, fn.__name__)
        caught += 1
    check(caught == 7, "planted count")
    return caught


# ---------------------------------------------------------------------------
# Driver
# ---------------------------------------------------------------------------

def ceil_denom(x: Fraction, den: int) -> Fraction:
    """Least fraction k/den that is >= x."""
    num = x.numerator * den
    if num >= 0:
        k = (num + x.denominator - 1) // x.denominator
    else:
        k = -((-num) // x.denominator)
    return Fraction(k, den)


def floor_denom(x: Fraction, den: int) -> Fraction:
    """Greatest fraction k/den that is <= x."""
    num = x.numerator * den
    if num >= 0:
        k = num // x.denominator
    else:
        k = -((-num + x.denominator - 1) // x.denominator)
    return Fraction(k, den)


def canonical_lines(payload: dict[str, str]) -> str:
    keys = sorted(payload)
    return "\n".join(f"{k}={payload[k]}" for k in keys) + "\n"


def main() -> int:
    check_divergence_formula()
    check_smooth_identity()
    kernel = check_kernel_commutator()
    hardy = check_hardy_squares()
    msqg = msqg_exponents()
    msqg_r = msqg_local_form_negative()
    check_four_d_polynomial_nogo()
    smooth = check_four_d_smooth_obstructions()
    hall = check_hall()
    poly = check_polytope()
    spec = spectral_window()
    caught = failure_path_controls()

    den = 10 ** 8
    j_lo_s = floor_denom(smooth["J_lower"], den)
    j_hi_s = ceil_denom(smooth["J_upper"], den)
    check(j_lo_s <= smooth["J_lower"] <= smooth["J_upper"] <= j_hi_s, "J rounding")
    r_msqg = ceil_denom(msqg_r["test_R_upper_at_-5/4"], den)
    r_4d = ceil_denom(smooth["R_upper_w_-16/5"], den)
    check(r_msqg < 0, "printed mSQG bound")
    check(r_4d < 0, "printed 4D bound")
    check(j_hi_s < Fraction(24, 25), "printed J still below the sign threshold")
    lines = {
        "dilExp_3_1": str(poly["dilExp_3_1"]),
        "dilExp_4_1": str(poly["dilExp_4_1"]),
        "msqg_mu": str(msqg["mu"]),
        "msqg_p_theta": str(msqg["c0"]),
        "msqg_p_u": str(msqg["p_u"]),
        "msqg_r_u": str(msqg["r_u"]),
        "msqg_lambda_-5/4": "0",
        "msqg_lambda_-3/2": "-1/5",
        "msqg_interior": str(msqg["interior"]),
        "msqg_test_R_upper": str(r_msqg),
        "msqg_walls": "pass",
        "poly_weight_4d": "nogo_all_w",
        "smooth_4d_cut": str(smooth["w_cut"]),
        "smooth_4d_R_upper": str(r_4d),
        "J_1/2_lower": str(j_lo_s),
        "J_1/2_upper": str(j_hi_s),
        "kernel_degree": str(kernel["kernel_degree"]),
        "kernel_one": str(kernel["kernel_one"]),
        "kernel_two": str(kernel["kernel_two"]),
        "commutator_pi_coeff": str(kernel["commutator_pi_coeff"]),
        "riesz_gamma_arg": str(kernel["riesz_gamma_arg"]),
        "hardy_2": str(hardy["hardy_2"]),
        "hardy_3": str(hardy["hardy_3"]),
        "hardy_4": str(hardy["hardy_4"]),
        "hall_excess": str(hall["hall_minus_ideal"]),
        "hall_one_derivative": str(hall["hall_minus_ideal"]),
        "hall_lorentz_deficit": str(hall["lorentz_deficit_when_hall_balanced"]),
        "boussinesq_lambda_-1/2": str(poly["boussinesq_lambda_at_ns_weight"]),
        "polytope_length_d_ge_2": str(poly["length_d_ge_2"]),
        "false_comparison_controls_caught": str(caught),
        "spec_w-2.0": f"{spec['-2.0']:.8f}",
        "spec_w-4.0": f"{spec['-4.0']:.8f}",
        "spec_w-3.2": f"{spec['-3.2']:.8f}",
        "spec_w-1.0": f"{spec['-1.0']:.8f}",
    }
    blob = canonical_lines(lines)
    digest = hashlib.sha256(blob.encode("utf-8")).hexdigest()
    sys.stdout.write(blob)
    sys.stdout.write(f"sha256={digest}\n")
    sys.stdout.write("status=PASS\n")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except CheckFailure as exc:
        sys.stdout.write(f"status=FAIL\nreason={exc}\n")
        sys.exit(1)
