#!/usr/bin/env python3
"""Exact R4 chart-comparison & PSL(2, R) / Schwarzian obstruction verifier.

Compares:
  - Chart M  (Buckmaster tail.py Mobius):   t = r / (r + 1), r = t / (1 - t)
  - Chart T  (Trig universal cover):        r = tan(pi * zeta / 2)
  - Chart Q  (Algebraic u = r/sqrt(1+r^2)): r = u / sqrt(1 - u^2)
  - Chart MT (Mobius + Tupu 1 - t = v^2):   r = (1 - v^2) / v^2
  - Chart TT (Tan + Tupu 1 - zeta = v^2):   r = tan(pi * (1 - v^2) / 2)

across 3D NS decay (1 + r^2)^(-1/2), exact 1D CLM -2r/(1 + r^2) & 2/(1 + r^2),
and fractional decay (1 + r^2)^(-1/4) where BOTH M and T stall algebraically
while Tupu-composed MT and TT recover exponential convergence.

Stdlib only, zero bare asserts, deterministic across -I -B, -I -O -B, -I -B -W error.
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import math
import sys


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"CHECK_FAILED: {msg}")


def cross_ratio(z1: Fraction, z2: Fraction, z3: Fraction, z4: Fraction) -> Fraction:
    return ((z1 - z3) * (z2 - z4)) / ((z1 - z4) * (z2 - z3))


def verify_psl2_and_schwarzian_obstructions() -> dict[str, str]:
    """Exact Fraction proofs of PSL(2, R) invariance vs Tupu degree-2 cover obstruction."""
    pts_a = (Fraction(0), Fraction(1), Fraction(2), Fraction(5))
    pts_b = (Fraction(1, 3), Fraction(1), Fraction(3), Fraction(7))

    # 1. Buckmaster Mobius chart M_L(r) = r / (r + L) preserves cross-ratio identically
    for L in (Fraction(1), Fraction(3, 2), Fraction(4)):
        for pts in (pts_a, pts_b):
            img = tuple(r / (r + L) for r in pts)
            require(cross_ratio(*img) == cross_ratio(*pts), f"Mobius CR failed L={L}")

    # 2. Equant hyperbolic dilation E_lam(t) = lam * t preserves cross-ratio identically
    for lam in (Fraction(5, 4), Fraction(7, 3)):
        for pts in (pts_a, pts_b):
            img = tuple(lam * x for x in pts)
            require(cross_ratio(*img) == cross_ratio(*pts), f"Dilation CR failed lam={lam}")

    # 3. Stereographic PSU(2) Cayley SO(3, Z[1/5^k]) exact orthogonality & det = +1
    for a, b, c, d in ((2, 1, 0, 0), (4, 3, 0, 0), (2, 1, 2, 0), (3, 2, 2, 2)):
        n = Fraction(a * a + b * b + c * c + d * d)
        R = (
            (Fraction(a * a + b * b - c * c - d * d) / n, Fraction(2 * (b * c - a * d)) / n, Fraction(2 * (b * d + a * c)) / n),
            (Fraction(2 * (b * c + a * d)) / n, Fraction(a * a - b * b + c * c - d * d) / n, Fraction(2 * (c * d - a * b)) / n),
            (Fraction(2 * (b * d - a * c)) / n, Fraction(2 * (c * d + a * b)) / n, Fraction(a * a - b * b - c * c + d * d) / n),
        )
        for i in range(3):
            for j in range(3):
                val = sum(R[k][i] * R[k][j] for k in range(3))
                require(val == (Fraction(1) if i == j else Fraction(0)), "SO(3) orth failed")
        det = (
            R[0][0] * (R[1][1] * R[2][2] - R[1][2] * R[2][1])
            - R[0][1] * (R[1][0] * R[2][2] - R[1][2] * R[2][0])
            + R[0][2] * (R[1][0] * R[2][1] - R[1][1] * R[2][0])
        )
        require(det == Fraction(1), "SO(3) det != 1")

    # 4. Exact obstruction witness: Tupu Phi(u) = 1 - u^2 breaks cross-ratio & leaves Diff
    u_pts = (Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(1))
    phi_pts = tuple(Fraction(1) - u * u for u in u_pts)
    cr_u = cross_ratio(*u_pts)
    cr_phi = cross_ratio(*phi_pts)
    require(cr_u == Fraction(3, 2) and cr_phi == Fraction(5, 4), "Tupu CR witness mismatch")
    require(cr_phi - cr_u == Fraction(-1, 4), "Tupu CR defect mismatch")

    # 5. Exact Schwarzian derivative identities (in exact Fraction arithmetic):
    #    (a) S[r / (r + L)] = 0 identically for all r != -L
    for L in (Fraction(1), Fraction(2)):
        for r in (Fraction(0), Fraction(1, 2), Fraction(1), Fraction(3)):
            d1 = L / (r + L) ** 2
            d2 = -2 * L / (r + L) ** 3
            d3 = 6 * L / (r + L) ** 4
            s_mob = d3 / d1 - Fraction(3, 2) * (d2 / d1) ** 2
            require(s_mob == Fraction(0), "Mobius Schwarzian != 0")

    #    (b) S[tan(a*x)] = 2*a^2 identically in t = tan(a*x):
    #        f' = a(1+t^2), f'' = 2a^2 t(1+t^2), f''' = 2a^3(1+t^2)(1+3t^2)
    for t in (Fraction(0), Fraction(1, 3), Fraction(1), Fraction(2), Fraction(-5, 2)):
        d1 = Fraction(1) + t * t
        d2 = 2 * t * d1
        d3 = 2 * d1 * (Fraction(1) + 3 * t * t)
        s_tan = d3 / d1 - Fraction(3, 2) * (d2 / d1) ** 2
        require(s_tan == Fraction(2), "tan Schwarzian != 2")

    #    (c) S[1 - u^2] = -3 / (2 u^2) (double pole at u=0: degree-2 ramified cover signature)
    for u in (Fraction(1, 4), Fraction(1, 2), Fraction(1), Fraction(3)):
        d1 = -2 * u
        d2 = Fraction(-2)
        d3 = Fraction(0)
        s_tupu = d3 / d1 - Fraction(3, 2) * (d2 / d1) ** 2
        require(s_tupu == Fraction(-3, 2) / (u * u), "Tupu Schwarzian mismatch")

    #    (d) S[sinh(s)] = 1 - (3/2) tanh^2(s) stays in (-1/2, 1] for all real s (smooth Diff)
    #        Checked algebraically via th = tanh(s) in (-1, 1): d3/d1 = 1, d2/d1 = th
    for th in (Fraction(0), Fraction(1, 2), Fraction(9, 10), Fraction(99, 100)):
        s_sinh = Fraction(1) - Fraction(3, 2) * th * th
        require(Fraction(-1, 2) < s_sinh <= Fraction(1), "sinh Schwarzian out of range")

    # 6. Exact Mobius pole mapping z = 2t - 1 = (r - 1)/(r + 1): r = i -> z = i
    #    Check (i - 1) / (i + 1) = (-1 + i)(1 - i) / 2 = (0 + 2i) / 2 = i
    #    Bernstein ellipse for z = i satisfies (rho - 1)^2 = 2, i.e., rho = 1 + sqrt(2).
    #    For MT chart (1 - t = v^2), denominator polynomial D(v) = (1 - v^2)^2 + v^4
    #    satisfies D(v) = 2*(v^2 - 1/2)^2 + 1/2 >= 1/2 > 0 for all rational v.
    for v_num in range(-10, 11):
        v = Fraction(v_num, 10)
        dv = (Fraction(1) - v * v) ** 2 + v ** 4
        require(dv == 2 * (v * v - Fraction(1, 2)) ** 2 + Fraction(1, 2), "D(v) identity failed")
        require(dv >= Fraction(1, 2), "D(v) lower bound failed")

    return {
        "psl2_mobius_cr": "EXACT_INVARIANT",
        "so3_cayley_orth_det": "EXACT_INVARIANT",
        "tupu_cr_u": str(cr_u),
        "tupu_cr_phi": str(cr_phi),
        "tupu_cr_defect": str(cr_phi - cr_u),
        "schwarzian_mobius": "0",
        "schwarzian_tan_unit": "2",
        "schwarzian_tupu": "-3/(2*u^2)",
        "mt_denom_min": "1/2",
    }


def cheb_fit_and_err(fn, n: int, n_eval: int = 257) -> float:
    """Chebyshev-Lobatto interpolant of degree n on [0, 1], max error on fine grid."""
    # Nodes x_j = (1 + cos(pi*j/n))/2 for j = 0..n
    vals = [fn(0.5 * (1.0 + math.cos(math.pi * j / n))) for j in range(n + 1)]
    coeffs = []
    for k in range(n + 1):
        acc = 0.0
        for j in range(n + 1):
            w = 0.5 if (j == 0 or j == n) else 1.0
            acc += w * vals[j] * math.cos(math.pi * j * k / n)
        c = (2.0 / n) * acc
        if k == 0 or k == n:
            c *= 0.5
        coeffs.append(c)

    max_err = 0.0
    for m in range(n_eval):
        # Avoid exact 0/1 only if needed; all our pullback functions are finite at 0 and 1!
        u = m / (n_eval - 1)
        s = 2.0 * u - 1.0
        # Clenshaw evaluation
        b1 = 0.0
        b2 = 0.0
        for k in range(n, 0, -1):
            b0 = 2.0 * s * b1 - b2 + coeffs[k]
            b2 = b1
            b1 = b0
        approx = s * b1 - b2 + coeffs[0]
        err = abs(approx - fn(u))
        if err > max_err:
            max_err = err
    return max_err


def eval_chart_fn(chart: str, target: str, u: float) -> float:
    """Evaluate pullback of target(r) on u in [0, 1] with exact endpoint limits."""
    if chart == "M":
        # t = u in [0, 1], r = t / (1 - t)
        t = u
        om = 1.0 - t
        denom = t * t + om * om  # >= 0.5 everywhere on [0, 1]
        if target == "ns_alpha1":
            return om / math.sqrt(denom)
        if target == "clm_omega":
            return -2.0 * t * om / denom
        if target == "clm_H":
            return 2.0 * om * om / denom
        if target == "frac_alpha_half":
            return math.sqrt(om) / (denom ** 0.25)
    elif chart == "T":
        # zeta = u in [0, 1], r = tan(pi * zeta / 2)
        c = math.cos(0.5 * math.pi * u)
        if c < 0.0:
            c = 0.0
        if target == "ns_alpha1":
            return c
        if target == "clm_omega":
            return -math.sin(math.pi * u)
        if target == "clm_H":
            return 2.0 * c * c
        if target == "frac_alpha_half":
            return math.sqrt(c)
    elif chart == "Q":
        # u = r / sqrt(1 + r^2) in [0, 1]
        sq = math.sqrt(max(0.0, 1.0 - u * u))
        if target == "ns_alpha1":
            return sq
        if target == "clm_omega":
            return -2.0 * u * sq
        if target == "clm_H":
            return 2.0 * (1.0 - u * u)
        if target == "frac_alpha_half":
            return math.sqrt(sq)
    elif chart == "MT":
        # 1 - t = v^2, t = 1 - v^2, v = u in [0, 1]
        v = u
        t = 1.0 - v * v
        om = v * v
        denom = t * t + om * om  # >= 0.5 everywhere
        if target == "ns_alpha1":
            return om / math.sqrt(denom)
        if target == "clm_omega":
            return -2.0 * t * om / denom
        if target == "clm_H":
            return 2.0 * om * om / denom
        if target == "frac_alpha_half":
            return v / (denom ** 0.25)
    elif chart == "TT":
        # 1 - zeta = v^2, zeta = 1 - v^2, v = u in [0, 1]
        # cos(pi*(1 - v^2)/2) = sin(pi * v^2 / 2)
        v = u
        arg = 0.5 * math.pi * v * v
        c = math.sin(arg)
        if target == "ns_alpha1":
            return c
        if target == "clm_omega":
            return -math.sin(math.pi * (1.0 - v * v))
        if target == "clm_H":
            return 2.0 * c * c
        if target == "frac_alpha_half":
            # Exact analytic factorization: sqrt(sin(pi*v^2/2)) = v * sqrt((pi/2) * sin(arg)/arg)
            if v == 0.0:
                return 0.0
            return v * math.sqrt(0.5 * math.pi * (math.sin(arg) / arg))
    raise RuntimeError(f"unknown chart={chart} target={target}")


def main() -> int:
    alg = verify_psl2_and_schwarzian_obstructions()
    lines = ["=== EXACT PSL(2,R) / SCHWARZIAN OBSTRUCTION VERIFICATION ==="]
    for k, v in alg.items():
        lines.append(f"{k}={v}")

    targets = ("ns_alpha1", "clm_omega", "clm_H", "frac_alpha_half")
    charts = ("M", "T", "Q", "MT", "TT")
    ns = (16, 32, 64)

    lines.append("=== CHEBYSHEV L_INF ERROR TABLE (u in [0,1]) ===")
    results: dict[tuple[str, str, int], float] = {}
    for target in targets:
        for n in ns:
            row = [f"target={target} N={n:2d}"]
            for chart in charts:
                err = cheb_fit_and_err(lambda x, c=chart, t=target: eval_chart_fn(c, t, x), n)
                results[(target, chart, n)] = err
                row.append(f"{chart}={err:.3e}")
            lines.append("  ".join(row))

    # Key quantitative assertions (fail-closed via require, zero bare asserts)
    # 1. On ns_alpha1 & clm_omega at N=16: T (entire) beats M (rho=1+sqrt(2)) by > 1e5x!
    r_ns_16 = results[("ns_alpha1", "M", 16)] / max(results[("ns_alpha1", "T", 16)], 1e-16)
    r_clm_16 = results[("clm_omega", "M", 16)] / max(results[("clm_omega", "T", 16)], 1e-16)
    require(r_ns_16 > 1e6, f"expected T >> M on ns_alpha1 N=16, got {r_ns_16}")
    require(r_clm_16 > 1e4, f"expected T >> M on clm_omega N=16, got {r_clm_16}")

    # 2. On ns_alpha1 at N=64: BOTH M and T reach float64 machine precision (< 5e-14), while Q stalls (> 1e-3)!
    require(results[("ns_alpha1", "M", 64)] < 5e-14, "M should hit <5e-14 at N=64 on ns_alpha1")
    require(results[("ns_alpha1", "T", 64)] < 5e-14, "T should hit <5e-14 at N=64 on ns_alpha1")
    require(results[("ns_alpha1", "Q", 64)] > 1e-3, "Q should stall at >1e-3 on ns_alpha1")

    # 3. On frac_alpha_half at N=64: BOTH M and T stall algebraically (> 1e-3),
    #    while Tupu-composed MT and TT hit float64 machine precision (< 1e-14, > 1e11x gain!)
    e_m64 = results[("frac_alpha_half", "M", 64)]
    e_t64 = results[("frac_alpha_half", "T", 64)]
    e_mt64 = results[("frac_alpha_half", "MT", 64)]
    e_tt64 = results[("frac_alpha_half", "TT", 64)]
    require(e_m64 > 1e-3 and e_t64 > 1e-3, f"expected M,T stall on alpha=1/2: {e_m64}, {e_t64}")
    require(e_mt64 < 1e-14, f"expected MT machine-exact on alpha=1/2, got {e_mt64}")
    require(e_tt64 < 1e-14, f"expected TT machine-exact on alpha=1/2, got {e_tt64}")

    gain_tt_vs_t = e_t64 / max(e_tt64, 1e-16)
    gain_mt_vs_m = e_m64 / max(e_mt64, 1e-16)
    lines.append(
        f"KEY_RATIOS ns16_M_over_T={r_ns_16:.3e} clm16_M_over_T={r_clm_16:.3e} "
        f"half64_M_over_MT={gain_mt_vs_m:.3e} half64_T_over_TT={gain_tt_vs_t:.3e}"
    )
    body = "\n".join(lines) + "\n"
    body_sha = hashlib.sha256(body.encode("utf-8")).hexdigest()[:16]
    sys.stdout.write(body)
    sys.stdout.write(f"body_sha256={body_sha}\nCHART_COMPARISON_R4_PASS\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
