#!/usr/bin/env python3
"""Exact-rational cross-oracle for the GeodesicInterp Lean 4.36.0 package.

Pure Python standard library (fractions.Fraction only): zero floats,
zero bare assert statements, deterministic canonical JSON output.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
import sys
from typing import Any


def require(cond: bool, label: str) -> None:
    if cond is not True:
        raise RuntimeError(f"VERIFICATION_FAILED: {label}")


def q_str(x: Fraction) -> str:
    return f"{x.numerator}/{x.denominator}"


def q_dot(a: list[Fraction], b: list[Fraction]) -> Fraction:
    return sum((x * y for x, y in zip(a, b)), Fraction(0))


def q_norm_sq(a: list[Fraction]) -> Fraction:
    return q_dot(a, a)


def q_add(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    return [x + y for x, y in zip(a, b)]


def q_sub(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    return [x - y for x, y in zip(a, b)]


def q_scale(c: Fraction, a: list[Fraction]) -> list[Fraction]:
    return [c * x for x in a]


def q_cross(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    return [
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    ]


def q_matvec(m: list[list[Fraction]], v: list[Fraction]) -> list[Fraction]:
    return [q_dot(row, v) for row in m]


def q_pt_sphere(u: list[Fraction], v: list[Fraction], w: list[Fraction]) -> list[Fraction]:
    denom = Fraction(1) + q_dot(u, v)
    require(denom != 0, "pt_non_antipodal")
    coeff = q_dot(v, w) / denom
    return q_sub(w, q_scale(coeff, q_add(u, v)))


def q_gram3_det(u: list[Fraction], v: list[Fraction], p: list[Fraction]) -> Fraction:
    vecs = [u, v, p]
    g = [[q_dot(vecs[i], vecs[j]) for j in range(3)] for i in range(3)]
    return (
        g[0][0] * (g[1][1] * g[2][2] - g[1][2] * g[2][1])
        - g[0][1] * (g[1][0] * g[2][2] - g[1][2] * g[2][0])
        + g[0][2] * (g[1][0] * g[2][1] - g[1][1] * g[2][0])
    )


def verify_parallel_transport_and_dynmor() -> dict[str, Any]:
    u = [Fraction(1), Fraction(0), Fraction(0)]
    v = [Fraction(3, 5), Fraction(4, 5), Fraction(0)]
    w = [Fraction(0), Fraction(5, 13), Fraction(12, 13)]
    require(q_norm_sq(u) == 1 and q_norm_sq(v) == 1 and q_norm_sq(w) == 1, "pt_unit_inputs")
    require(q_dot(u, w) == 0, "pt_tangent_u")

    w_pt = q_pt_sphere(u, v, w)
    require(w_pt == [Fraction(-4, 13), Fraction(3, 13), Fraction(12, 13)], "pt_exact_vector")
    require(q_dot(w_pt, v) == 0, "pt_tangent_v")
    require(q_norm_sq(w_pt) == 1, "pt_unit_norm")
    require(q_pt_sphere(v, u, w_pt) == w, "pt_reversible")

    flat_radial = q_dot(w, v)
    flat_tan_energy = Fraction(1) - flat_radial * flat_radial
    require(flat_radial == Fraction(4, 13), "flat_radial_leak")
    require(flat_tan_energy == Fraction(153, 169), "flat_tangent_energy")

    # SO(3) strict dynamical morphism: 0/1 defect
    q_rot = [
        [Fraction(3, 5), Fraction(-4, 5), Fraction(0)],
        [Fraction(4, 5), Fraction(3, 5), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1)],
    ]
    lhs_so3 = q_pt_sphere(q_matvec(q_rot, u), q_matvec(q_rot, v), q_matvec(q_rot, w))
    rhs_so3 = q_matvec(q_rot, w_pt)
    so3_defect = q_norm_sq(q_sub(lhs_so3, rhs_so3))
    require(so3_defect == 0, "so3_zero_defect")

    # GL(3) diagonal gauge D = diag(5, 16, 1): lax defect 53361/15625
    u_g = [Fraction(1), Fraction(0), Fraction(0)]
    v_g = [Fraction(12, 13), Fraction(5, 13), Fraction(0)]
    w_g = [Fraction(0), Fraction(1), Fraction(0)]
    d_diag = [Fraction(5), Fraction(16), Fraction(1)]
    norm_du = Fraction(5)
    norm_dv = Fraction(100, 13)
    u_d = [Fraction(1), Fraction(0), Fraction(0)]
    v_d = [Fraction(3, 5), Fraction(4, 5), Fraction(0)]

    def d_alpha(x_hat: list[Fraction], norm_dx: Fraction, tan_vec: list[Fraction]) -> list[Fraction]:
        dt = [d_diag[i] * tan_vec[i] for i in range(3)]
        proj = q_sub(dt, q_scale(q_dot(dt, x_hat), x_hat))
        return q_scale(Fraction(1) / norm_dx, proj)

    lhs_gl = q_pt_sphere(u_d, v_d, d_alpha(u_d, norm_du, w_g))
    rhs_gl = d_alpha(v_d, norm_dv, q_pt_sphere(u_g, v_g, w_g))
    gl_defect = q_norm_sq(q_sub(lhs_gl, rhs_gl))
    require(gl_defect == Fraction(53361, 15625), "gl3_lax_defect")

    return {
        "pt_vector": [q_str(x) for x in w_pt],
        "flat_radial_leak": q_str(flat_radial),
        "flat_tangent_energy": q_str(flat_tan_energy),
        "so3_defect": q_str(so3_defect),
        "gl3_lax_defect": q_str(gl_defect),
    }


def verify_fiberwise_domain_fin11() -> dict[str, Any]:
    fibers = [1 if p == 0 else 0 for p in range(11)]
    nonempty = sum(fibers)
    empty = 11 - nonempty
    require(nonempty == 1 and empty == 10, "fin11_vacuity_counts")
    require(any(c > 0 for c in fibers) and not all(c > 0 for c in fibers), "fin11_separation")
    return {
        "parameter_count": 11,
        "inhabited_fibers": nonempty,
        "empty_fibers": empty,
    }


def verify_holonomy_and_walls() -> dict[str, Any]:
    e1 = [Fraction(1), Fraction(0), Fraction(0)]
    e2 = [Fraction(0), Fraction(1), Fraction(0)]
    e3 = [Fraction(0), Fraction(0), Fraction(1)]
    w_oct = q_pt_sphere(e3, e1, q_pt_sphere(e2, e3, q_pt_sphere(e1, e2, e2)))
    require(w_oct == e3, "octant_90deg")
    oct_det = q_gram3_det(e1, e2, e3)
    oct_hol_sq = q_norm_sq(q_sub(w_oct, e2))
    require(oct_det == 1 and oct_hol_sq == 2, "octant_det_hol")

    u = [Fraction(1), Fraction(0), Fraction(0)]
    v = [Fraction(3, 5), Fraction(4, 5), Fraction(0)]
    p = [Fraction(0), Fraction(3, 5), Fraction(4, 5)]
    tri_det = q_gram3_det(u, v, p)
    w_tri = q_pt_sphere(p, u, q_pt_sphere(v, p, q_pt_sphere(u, v, e2)))
    tri_hol_sq = q_norm_sq(q_sub(w_tri, e2))
    require(tri_det == Fraction(256, 625) and tri_hol_sq == Fraction(64, 185), "rational_tri_hol")
    require(q_dot(w_tri, u) == 0 and q_norm_sq(w_tri) == 1, "rational_tri_tangent_norm")

    p_flat = [Fraction(-3, 5), Fraction(4, 5), Fraction(0)]
    flat_det = q_gram3_det(u, v, p_flat)
    w_flat = q_pt_sphere(p_flat, u, q_pt_sphere(v, p_flat, q_pt_sphere(u, v, e2)))
    flat_hol_sq = q_norm_sq(q_sub(w_flat, e2))
    require(flat_det == 0 and flat_hol_sq == 0, "coplanar_null")

    # 1D radial non-commutativity wall: f(x)=2x+1, g(x)=3x+1
    for x_val in range(-5, 6):
        fg = 2 * (3 * x_val + 1) + 1
        gf = 3 * (2 * x_val + 1) + 1
        require(fg - gf == -1, "radial_1d_commutator_nonzero")
        require(q_gram3_det(q_scale(Fraction(x_val), u), q_scale(Fraction(fg), u), q_scale(Fraction(gf), u)) == 0, "radial_1d_det_zero")

    return {
        "octant_det": q_str(oct_det),
        "octant_hol_sq": q_str(oct_hol_sq),
        "rational_triangle_det": q_str(tri_det),
        "rational_triangle_hol_sq": q_str(tri_hol_sq),
        "coplanar_null_det": q_str(flat_det),
        "coplanar_null_hol_sq": q_str(flat_hol_sq),
        "radial_1d_commutator": "-1",
    }


def verify_covariant_accel() -> dict[str, Any]:
    h0 = [Fraction(1), Fraction(0), Fraction(0)]
    h1 = [Fraction(3, 5), Fraction(4, 5), Fraction(0)]
    h2 = [Fraction(-7, 25), Fraction(24, 25), Fraction(0)]
    require(q_norm_sq(h0) == 1 and q_norm_sq(h1) == 1 and q_norm_sq(h2) == 1, "geod_unit")
    require(q_dot(h0, h1) == Fraction(3, 5) and q_dot(h1, h2) == Fraction(3, 5), "geod_const_speed")

    chord01 = q_sub(h1, h0)
    radial_contam = q_dot(chord01, h0)
    radial_energy = (radial_contam * radial_contam) / q_norm_sq(chord01)
    require(radial_contam == Fraction(-2, 5) and radial_energy == Fraction(1, 5), "geod_chord_contam")

    flat_d2 = q_sub(q_sub(h2, h1), chord01)
    require(flat_d2 == q_scale(Fraction(-4, 5), h1), "geod_flat_d2_centripetal")
    flat_d2_sq = q_norm_sq(flat_d2)
    require(flat_d2_sq == Fraction(16, 25), "geod_flat_d2_sq")

    v0 = [Fraction(0), Fraction(1), Fraction(0)]
    v1 = [Fraction(-4, 5), Fraction(3, 5), Fraction(0)]
    cov_accel_sq = q_norm_sq(q_sub(v1, q_pt_sphere(h0, h1, v0)))
    require(cov_accel_sq == 0, "geod_covariant_accel_zero")

    return {
        "chord_radial_contam": q_str(radial_contam),
        "chord_radial_energy_frac": q_str(radial_energy),
        "flat_d2_sq": q_str(flat_d2_sq),
        "covariant_accel_sq": q_str(cov_accel_sq),
    }


def verify_wishart_pullback() -> dict[str, Any]:
    a = Fraction(3, 20)
    sing2_det = (Fraction(100) + a) * (Fraction(0) + a)
    sing2_kappa = (Fraction(100) + a) / (Fraction(0) + a)
    sing3_det = (Fraction(100) + a) * (Fraction(1) + a) * (Fraction(0) + a)
    require(sing2_det == Fraction(6009, 400) and sing2_kappa == Fraction(2003, 3), "wishart_sing2")
    require(sing3_det == Fraction(138207, 8000), "wishart_sing3")

    lmax = Fraction(100)
    lmin = Fraction(1, 10000)
    kappa0 = lmax / lmin
    kappa_a = (lmax + a) / (lmin + a)
    require(kappa0 == Fraction(1000000) and kappa_a == Fraction(1001500, 1501), "wishart_illcond")
    require(kappa_a < kappa0, "wishart_kappa_contraction")

    c_015 = (lmax - lmin) / (lmax + lmin + 2 * a)
    c_1e4 = (lmax - lmin) / (lmax + lmin + 2 * Fraction(10000))
    require(c_015 == Fraction(999999, 1003001) and c_1e4 == Fraction(999999, 201000001), "wishart_contrast")
    require(200 * c_1e4 < c_015, "wishart_oversmoothing_collapse")

    return {
        "singular_2x2_det": q_str(sing2_det),
        "singular_2x2_kappa": q_str(sing2_kappa),
        "singular_3x3_det": q_str(sing3_det),
        "illcond_kappa0": q_str(kappa0),
        "illcond_kappa_a": q_str(kappa_a),
        "contrast_a_3_20": q_str(c_015),
        "contrast_a_1e4": q_str(c_1e4),
    }


def run_all() -> dict[str, Any]:
    return {
        "schema": "geodesic_interp.exact_q_oracle.v1",
        "parallel_transport": verify_parallel_transport_and_dynmor(),
        "fiberwise_domain": verify_fiberwise_domain_fin11(),
        "holonomy": verify_holonomy_and_walls(),
        "covariant_accel": verify_covariant_accel(),
        "wishart_pullback": verify_wishart_pullback(),
        "passed": True,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Exact-Q cross-oracle for GeodesicInterp")
    parser.add_argument("--json", action="store_true", help="Emit canonical JSON summary")
    args = parser.parse_args()
    payload = run_all()
    if args.json:
        sys.stdout.write(json.dumps(payload, sort_keys=True, indent=2) + "\n")
    else:
        sys.stdout.write("GEODESIC_INTERP_EXACT_Q_PASS=1\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
