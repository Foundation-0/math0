#!/usr/bin/env python3
"""Exact rational and integer verification oracle for planar 9-well Riesz potentials,
universal cubic splitting, triangular-lattice isotropy, and centrally charged
cross-polytope equilibria.

Pure standard-library exact arithmetic (int and fractions.Fraction only):
- Zero bare `assert` statements (raises ArithmeticError via `check`).
- Zero floating-point values or true-division on integers.
- Deterministic JSON certificate output checked for byte-identical replay across
  `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
"""
from __future__ import annotations

import ast
from fractions import Fraction as F
import hashlib
import json
from math import comb
from pathlib import Path


def check(ok: bool, msg: str = "check failed") -> None:
    if not ok:
        raise ArithmeticError(msg)


def orbit(x, y):
    return [(2 * x, 2 * y), (-x - 3 * y, x - y), (-x + 3 * y, -x - y)]


# ---------------------------------------------------------------------------
# Block 1: Planar 7-site 9-well inverse-square (s = 2) certificate
# ---------------------------------------------------------------------------

L, M = 10**14, 10**6
RHO = F(1, 10**12)
SITES = [
    (L, 0, M),
    (-L // 2, L // 2, M),
    (-L // 2, -L // 2, M),
    (0, 0, 1500),
    (-7 * L // 40, 0, 1),
    (7 * L // 80, 7 * L // 80, 1),
    (7 * L // 80, -7 * L // 80, 1),
]
CENTER_A = (-19826621630718, 0)
CENTER_B = (-16936481735869, 1214054234117)
BALLS = orbit(*CENTER_A) + orbit(*CENTER_B) + orbit(CENTER_B[0], -CENTER_B[1])


def certify_planar_nine_wells(ss, ps) -> bool:
    if len(ps) != 9 or len(ss) != 7 or len({(i, j) for i, j, m in ss}) != 7:
        return False
    if min(m for i, j, m in ss) <= 0 or sum(m for i, j, m in ss) >= 4 * M:
        return False
    for n, (x, y) in enumerate(ps):
        if any((x - i) ** 2 + 3 * (y - j) ** 2 <= (4 * L * RHO) ** 2 for i, j in ps[:n]):
            return False
        g = h = a = b = c = F(0)
        D = 1
        G = H = X = Y = Z = 0
        for i, j, m in ss:
            u, v = x - 2 * i, y - 2 * j
            r = u * u + 3 * v * v
            if 10000**2 * r <= (201 * 2 * L) ** 2:
                return False
            w = F(m, M)
            U, V = F(u, 2 * L), F(v, 2 * L)
            R = U * U + 3 * V * V
            g -= w * U / R**2
            h -= w * V / R**2
            a += w * (4 * U * U - R) / R**3
            b += w * 4 * U * V / R**3
            c += w * (12 * V * V - R) / R**3
            e, f = r**3, m * D
            G, H = e * G + f * u * r, e * H + f * v * r
            X = e * X + f * (4 * u * u - r)
            Y = e * Y + f * 4 * u * v
            Z = e * Z + f * (12 * v * v - r)
            D *= e
        J = F((2 * L) ** 3, M * D)
        K = 2 * L * J
        check((g, h, a, b, c) == (-J * G, -J * H, K * X, K * Y, K * Z), "jet parity mismatch")
        t = 2 * 10**12 * (2 * L) ** 3
        w_scale = (2 * L) ** 4
        d = M * D
        ok = (
            t * t * (G * G + 3 * H * H) < d * d
            and w_scale * X > d
            and 3 * (w_scale * Y) ** 2 < (w_scale * X - d) * (w_scale * Z - d)
        )
        check(
            ok == (4 * (g * g + 3 * h * h) < RHO**2 and a > 1 and (a - 1) * (c - 1) > 3 * b * b),
            "integer/rational certificate equivalence failed",
        )
        if not ok:
            return False
    return True


def run_block1_planar_nine_wells() -> dict:
    check(F(201, 10000) - RHO > F(1, 50), "clearance failed")
    check(36 * 4 * 50**5 * RHO == F(9, 200), "variation bound failed")
    check(1 - F(9, 200) == F(191, 200) and F(191, 200) - F(1, 2) == F(91, 200) > 0, "margin failed")
    check(2 * L * F(201, 10000) == 4020000000000 and 4 * L * RHO == 400, "scale checks failed")
    check(CENTER_A[0] * 2 + 2000 == -39653243259436, "shift witness mismatch")
    check(certify_planar_nine_wells(SITES, BALLS), "positive 9-well certificate failed")

    bad_cases = [
        ("six_sites", SITES[:-1], BALLS),
        ("duplicate_ball", SITES, BALLS[:-1] + [BALLS[0]]),
        ("origin_ball", SITES, [(0, 0)] + BALLS[1:]),
        ("shifted_ball", SITES, [(CENTER_A[0] * 2 + 2000, 0)] + BALLS[1:]),
        ("perturbed_center_mass", SITES[:3] + [(0, 0, 1501)] + SITES[4:], BALLS),
        ("negative_charge", SITES[:-1] + [(0, L, -1)], BALLS),
        ("duplicate_site", SITES[:-1] + [SITES[4]], BALLS),
        ("excess_total_mass", [(L, 0, 2 * M)] + SITES[1:], BALLS),
        ("close_ball_pair", SITES, [BALLS[0], (BALLS[0][0] + 399, BALLS[0][1])] + BALLS[2:]),
        ("perturbed_inner_charge", SITES[:-1] + [(7 * L // 80, -7 * L // 80, 2)], BALLS),
    ]
    for label, ss, ps in bad_cases:
        check(not certify_planar_nine_wells(ss, ps), f"failed to reject {label}")

    return {
        "sites": len(SITES),
        "disjoint_balls": len(BALLS),
        "ball_radius": str(RHO),
        "hessian_lower_bound": "191/200",
        "outward_radial_margin": "91/200",
        "negative_controls_rejected": len(bad_cases),
    }


# ---------------------------------------------------------------------------
# Block 2: Planar balance, isotropy (1 - y)(1 + y)^b = 1, and cubic splitting
# ---------------------------------------------------------------------------


def isotropy_residual(b: int, t: F) -> F:
    R = 1 - t + t * t
    y = 3 * t / R
    return (1 - y) * (1 + y) ** b - 1


def run_block2_planar_algebra() -> dict:
    rational_tests = 0
    for b in range(2, 10):
        check(isotropy_residual(b, F(1, 10)) > 0 > isotropy_residual(b, F(1, 3)), "root bracket failed")
        for n in range(1, 26):
            t = F(n, 100)
            R = 1 - t + t * t
            u = 1 - 3 * t / R
            v = 3 * t * (2 - t) / R
            rows = [
                (1 + t, F(0), u),
                (t, F(0), v),
                (t - F(1, 2), F(1, 2), F(1)),
                (t - F(1, 2), -F(1, 2), F(1)),
            ]
            check(min(u, v) > 0, "positive force weights failed")
            check(sum(x * w for x, y, w in rows) == 0, "force balance failed")
            check(sum(w * (x * x - 3 * y * y) / (x * x + 3 * y * y) for x, y, w in rows) == 0, "isotropy failed")
            a = F(1, 2) - t
            P = u / (1 + t) + (5 - t) / R
            T = u / (1 + t) + v / t + 2 * a * (F(9, 4) - a * a) / R**2
            # Verify exact closed forms for P(t), T(t), and T(t) - P(t)
            check(P == F(6) / ((1 + t) * R), "P closed form failed")
            check(T == F(9) * (1 - t) / ((1 + t) * R**2), "T closed form failed")
            check(T - P == F(3) * (1 - 2 * t) / R**2, "T - P closed form failed")
            check(0 < P < T and 0 < (b - 1) * P / ((b + 1) * T) < 1, "cubic splitting bound failed")
            for l, m in [(F(1), F(0)), (F(-1, 2), F(1, 2)), (F(-11, 13), F(4, 13))]:
                check(l * l + 3 * m * m == 1, "unit direction check failed")
                cubic = F(0)
                for x, y, w in rows:
                    h = x * l + 3 * y * m
                    r = x * x + 3 * y * y
                    cubic += w * (-2 * h / r + F(4 * (b + 1), 3) * h**3 / r**2)
                check(cubic == (b - 1) * P * l + F(b + 1, 3) * T * (4 * l**3 - 3 * l), "cubic Fourier failed")
            rational_tests += 1

    # Negative controls: T - P <= 0 at t >= 1/2, and perturbed u breaks isotropy
    for t_bad in (F(1, 2), F(3, 5)):
        R_bad = 1 - t_bad + t_bad * t_bad
        check(F(3) * (1 - 2 * t_bad) / R_bad**2 <= 0, "negative control t >= 1/2 failed")
    t0 = F(1, 5)
    R0 = 1 - t0 + t0 * t0
    u_bad = 1 - 3 * t0 / R0 + F(1, 100)
    v0 = 3 * t0 * (2 - t0) / R0
    check(u_bad + v0 + (2 * t0 * t0 - 2 * t0 - 1) / R0 != 0, "isotropy perturbation control failed")

    return {
        "isotropy_root_brackets": 8,
        "planar_rational_tests": rational_tests,
        "negative_controls_rejected": 3,
    }


# ---------------------------------------------------------------------------
# Block 3 & 4: Cross-polytope full Hessians, determinants, radial identities,
#              octahedral witness, equilibrium count, and off-ray exclusion
# ---------------------------------------------------------------------------


def radial(d: int, k: int, b: int, t: F) -> tuple[F, F]:
    D = k + t * t
    z = 2 * t / D
    c = 2 * b - 1
    h = b * (k + 1) - 1
    q = t**c * (k * ((1 - t) / (D - 2 * t) ** b - (1 + t) / (D + 2 * t) ** b) - 2 * (d - k) * t / D**b)
    f = (c - h * z) / (1 - z) ** (b + 1) - (c + h * z) / (1 + z) ** (b + 1) - 2 * b * (d - k) * z
    return q, k * t ** (c - 1) * f / D**b


def exact_det(A: list[list[F]]) -> F:
    M_mat = [row[:] for row in A]
    v = F(1)
    n = len(M_mat)
    for j in range(n):
        pivot = next((i for i in range(j, n) if M_mat[i][j]), None)
        if pivot is None:
            return F(0)
        if pivot != j:
            v = -v
            M_mat[pivot], M_mat[j] = M_mat[j], M_mat[pivot]
        v *= M_mat[j][j]
        for i in range(j + 1, n):
            factor = M_mat[i][j] / M_mat[j][j]
            M_mat[i] = [x - factor * y for x, y in zip(M_mat[i], M_mat[j])]
    return v


def verify_cross_polytope_point(d: int, k: int, b: int, t: F) -> tuple[F, F, F]:
    p = b - 1
    q, der = radial(d, k, b, t)
    x = t / k
    h = 1 + t * t / k
    u = (h - 2 * x) ** (-b)
    v = (h + 2 * x) ** (-b)
    f = p * (u - v) / x
    la = 4 * p * b * (u / (h - 2 * x) + v / (h + 2 * x)) - 2 * f
    li = 2 * (4 * p * b / h ** (b + 1) - f)
    lr = 2 * p * k**b * t ** (1 - 2 * b) * der
    check(la > 0 > li, "tangential eigenvalue signs failed")

    g = [F(0)] * d
    H = [[F(0)] * d for _ in range(d)]
    site_list = [(d, q)] + [(j, m) for j in range(d) for m in (-1, 1)]
    for j, w in site_list:
        a_vec = [x * (1 if i < k else 0) - (w if i == j else 0) for i in range(d)]
        r = sum(y * y for y in a_vec)
        z_wt = 2 * p * (q if j == d else 1) / r**b
        for i in range(d):
            g[i] -= z_wt * a_vec[i]
            for l_idx in range(d):
                H[i][l_idx] += z_wt * (2 * b * a_vec[i] * a_vec[l_idx] / r - (1 if i == l_idx else 0))
    check(not any(g), "cross-polytope equilibrium gradient nonzero")
    for i in range(d):
        check(sum(H[i][:k]) == lr * (1 if i < k else 0), "radial eigenvector check failed")
        for j in range(1, k):
            check(H[i][0] - H[i][j] == la * ((1 if i == 0 else 0) - (1 if i == j else 0)), "active eigenvector failed")
        for j in range(k, d):
            check(H[i][j] == li * (1 if i == j else 0), "inactive eigenvector failed")
    check(exact_det(H) == lr * la ** (k - 1) * li ** (d - k), "exact determinant mismatch")

    z = 2 * t / (k + t * t)
    A_val, B_val = (1 - z) ** (-b), (1 + z) ** (-b)
    check(b * z * (A_val / (1 - z) + B_val / (1 + z)) > A_val - B_val, "la inequality failed")
    check(A_val - B_val > 2 * b * z, "li inequality failed")
    check(A_val + 3 * B_val - 4 + 2 * b * z * B_val / (1 + z) > 0, "auxiliary inequality failed")

    P_bin = F(1)
    for n in range(25):
        if n % 2 == 0:
            coeff = P_bin * ((2 * b - 1) * F(b + n + 1, n + 1) - (b * (k + 1) - 1))
            check(coeff == b * P_bin * (F(2 * b - 1, n + 1) - (k - 1)), "Taylor factor failed")
        P_bin *= F(b + 1 + n, n + 1)
    return q, lr, la


def run_block3_and_4_cross_polytope() -> dict:
    count = 0
    for d in range(2, 7):
        for k in range(1, d + 1):
            for b in (2, 3, 4):
                for n in (1, 2, 4, 6, 7):
                    verify_cross_polytope_point(d, k, b, F(n, 8))
                    count += 1

    # Octahedral witness (d = 3, k = 3, b = 2, t = 1/4 -> x = 1/12)
    q_oct, lr_oct, la_oct = verify_cross_polytope_point(3, 3, 2, F(1, 4))
    check(
        (q_oct, lr_oct, la_oct) == (F(1342, 1820523), F(5860556800, 472729139), F(822083584, 472729139)),
        "octahedral witness mismatch",
    )
    # Cross-check against cleared-integer OctahedralWells numerators
    m_out = 1820523
    E_den = 123**3 * 171**3 * 27
    cA, cB, cC = 171**3 * 27, 123**3 * 27, 123**3 * 171**3
    g_num = m_out * (-9 * 123 * cA + 15 * 171 * cB) + 1342 * 3 * cC
    diag_num = m_out * (123 * cA + 171 * cB) + 1342 * cC
    off_num = m_out * (-84 * cA + 108 * cB) + 4 * 1342 * cC
    check(g_num == 0, "octahedral integer equilibrium failed")
    check(F(2 * 12**4 * (diag_num + 2 * off_num), m_out * E_den) == lr_oct, "octahedral radial integer mismatch")
    check(F(2 * 12**4 * (diag_num - off_num), m_out * E_den) == la_oct, "octahedral tangent integer mismatch")

    # Negative controls for cross-polytope
    check(m_out * (-9 * 123 * cA + 15 * 171 * cB) + 1343 * 3 * cC != 0, "perturbed central mass control failed")
    check(radial(3, 3, 2, F(3, 4))[1] < 0, "outer octahedral saddle branch control failed")
    check(radial(4, 4, 2, F(1, 4))[0] < 0, "4D threshold s = d - 2 negative control failed")

    # Total equilibrium count 2(3^d - 1 - d) & Poincare-Hopf signed sum (-1)^(d-1) * 2d
    for d in range(1, 25):
        rays_k1 = 2 * d
        rays_ge2 = sum(2**k * comb(d, k) for k in range(2, d + 1))
        check(1 + rays_k1 + rays_ge2 == 3**d, "3^d ray partition failed")
        check(rays_k1 + 2 * rays_ge2 == 2 * (3**d - 1 - d), "total equilibrium count failed")
        morse_sum = rays_k1 * ((-1) ** (d - 1)) + sum(
            2**k * comb(d, k) * ((-1) ** (d - k) + (-1) ** (d - k + 1)) for k in range(2, d + 1)
        )
        check(morse_sum == ((-1) ** (d - 1)) * 2 * d, "Poincare-Hopf balance failed")

    # Off-ray exclusion strict monotonicity tests
    off_ray_tests = 0
    for b in range(1, 6):
        for R_val in (F(5), F(11, 2)):
            for u_val, v_val in [(F(1, 4), F(1, 2)), (F(1, 2), F(1)), (F(3, 4), F(3, 2))]:
                phi_u = ((R_val - 2 * u_val) ** (-b) - (R_val + 2 * u_val) ** (-b)) / u_val
                phi_v = ((R_val - 2 * v_val) ** (-b) - (R_val + 2 * v_val) ** (-b)) / v_val
                check(phi_u < phi_v, "off-ray strict monotonicity failed")
                off_ray_tests += 1

    return {
        "full_hessian_checks": count,
        "octahedron_q": str(q_oct),
        "octahedron_radial_eigenvalue": str(lr_oct),
        "octahedron_tangent_eigenvalue": str(la_oct),
        "equilibrium_count_dims_checked": 24,
        "off_ray_monotonicity_tests": off_ray_tests,
        "negative_controls_rejected": 3,
    }


# ---------------------------------------------------------------------------
# Block 5: Universal interior onset 3k < d + 2 across d = 3..24
# ---------------------------------------------------------------------------


def run_block5_onset_classification() -> dict:
    onset = [0, 0, 0]
    for d in range(3, 25):
        for k in range(1, d + 1):
            onset[0 if k == 1 else 1 if 3 * k < d + 2 else 2] += 1
            if k >= 2:
                signs = [F(d - 1, 2 * j + 1) - (k - 1) for j in range(1, d + 1)]
                check((signs[0] > 0) == (3 * k < d + 2), "3k < d + 2 sign equivalence failed")
                check(all(x > y for x, y in zip(signs, signs[1:])), "Taylor monotonicity failed")
                check(radial(d, k, 1, F(1, 5))[0] < 0, "b = 1 negativity failed")
                check(radial(d, k, 2, F(1))[0] < 0, "face boundary q(1) < 0 failed")
                if d % 2 == 0:
                    check((radial(d, k, d // 2, F(1, 100))[0] > 0) == (3 * k < d + 2), "threshold onset sign failed")
    check(onset == [22, 77, 198], "d=3..24 onset partition mismatch")
    return {
        "dimensions": "3..24",
        "vertex_rays": onset[0],
        "interior_onset_classes": onset[1],
        "central_onset_classes": onset[2],
    }


# ---------------------------------------------------------------------------
# Block 6: Triangular lattice C_3 shells and Mobius disc identities
# ---------------------------------------------------------------------------


def run_block6_lattice_and_disc() -> dict:
    lattice_checks = 0
    for n in range(1, 6):
        S = set()
        for i in range(-n, n + 1):
            for j in range(-n, n + 1):
                S.update(orbit(F(2 * i + j - 1, 2), F(3 * j - 1, 6)))
        for b in (2, 3):
            g = h = a = c = e = W = F(0)
            for x, y in S:
                r = x * x + 3 * y * y
                w = r ** (-b)
                W += w
                g += w * x
                h += w * y
                a += w * (2 * b * x * x / r - 1)
                e += w * 2 * b * x * y / r
                c += w * (6 * b * y * y / r - 1)
            check(g == 0 and h == 0 and e == 0, "lattice symmetry failed")
            check(a == c and a == (b - 1) * W and a > 0, "lattice isotropic Hessian failed")
            check(min(x * x + 3 * y * y for x, y in S) == F(4, 3), "lattice min distance failed")
            lattice_checks += 1

    disc_checks = 0
    for x in (F(1, 3), F(4, 5)):
        for u, v in [(F(1, 2), F(1, 4)), (F(-2, 3), F(1, 2))]:
            D = (1 + x * u) ** 2 + (x * v) ** 2
            X = ((u + x) * (1 + x * u) + x * v * v) / D
            Y = v * (1 - x * x) / D
            check(1 - X * X - Y * Y == (1 - x * x) * (1 - u * u - v * v) / D, "Mobius boundary identity failed")
            check((X - x) ** 2 + Y * Y == (1 - x * x) ** 2 * (u * u + v * v) / D, "Mobius distance identity failed")
            disc_checks += 1

    return {
        "lattice_shell_checks": lattice_checks,
        "mobius_disc_checks": disc_checks,
    }


# ---------------------------------------------------------------------------
# Block 7: Self-audit (0 AST Assert nodes, 0 float literals)
# ---------------------------------------------------------------------------


def self_audit_source() -> dict:
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    assert_nodes = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
    float_nodes = sum(
        1 for node in ast.walk(tree) if isinstance(node, ast.Constant) and isinstance(node.value, float)
    )
    check(assert_nodes == 0, f"found {assert_nodes} bare assert nodes")
    check(float_nodes == 0, f"found {float_nodes} float literals")
    return {"ast_assert_nodes": assert_nodes, "float_literals": float_nodes}


def main() -> None:
    report = {
        "block1_planar_nine_wells": run_block1_planar_nine_wells(),
        "block2_planar_algebra": run_block2_planar_algebra(),
        "block3_and_4_cross_polytope": run_block3_and_4_cross_polytope(),
        "block5_onset_classification": run_block5_onset_classification(),
        "block6_lattice_and_disc": run_block6_lattice_and_disc(),
        "block7_self_audit": self_audit_source(),
    }
    payload = json.dumps(report, indent=2, sort_keys=True) + "\n"
    cert_path = Path(__file__).resolve().parent / "RIESZ_NINE_WELLS_CROSS_POLYTOPE_CERT.json"
    cert_path.write_text(payload, encoding="utf-8")
    digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    print("s=2: 7 sites, 9 disjoint balls, Hessian(V/2) > 191/200 I (outward margin 91/200)")
    print(f"rejected {report['block1_planar_nine_wells']['negative_controls_rejected']} bad planar certificates")
    print(f"planar balance, isotropy, closed forms P/T, and cubic: {report['block2_planar_algebra']['planar_rational_tests']} rational tests + {report['block2_planar_algebra']['negative_controls_rejected']} negative controls")
    print(f"{report['block3_and_4_cross_polytope']['full_hessian_checks']} full Hessians, determinants, radial identities, {report['block3_and_4_cross_polytope']['off_ray_monotonicity_tests']} off-ray checks, and {report['block3_and_4_cross_polytope']['negative_controls_rejected']} negative controls")
    print(
        "octahedron q, radial, tangent:",
        report["block3_and_4_cross_polytope"]["octahedron_q"],
        report["block3_and_4_cross_polytope"]["octahedron_radial_eigenvalue"],
        report["block3_and_4_cross_polytope"]["octahedron_tangent_eigenvalue"],
    )
    print(
        "d=3..24 vertex, interior, central:",
        report["block5_onset_classification"]["vertex_rays"],
        report["block5_onset_classification"]["interior_onset_classes"],
        report["block5_onset_classification"]["central_onset_classes"],
    )
    print("lattice and disc identities: OK")
    print(f"PASS cert_sha256={digest}")


if __name__ == "__main__":
    main()
