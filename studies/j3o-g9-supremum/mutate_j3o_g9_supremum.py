#!/usr/bin/env python3
"""Mutation audit of verify_j3o_g9_supremum.py.  Every mutant is a unique textual replacement applied in memory;
nothing is written to disk.  A mutant counts as killed only if the run returns exactly 1 with empty stderr, no
exception occurs, the FIRST failing check is the one assigned to it, and that check passes in the baseline.  Usage: mutate_j3o_g9_supremum.py [--jobs N]"""
import argparse
import contextlib
import io
import multiprocessing
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
TARGET = os.path.join(HERE, "verify_j3o_g9_supremum.py")

# (group, assigned check, old text, new text)
M = [
    # definition and normalisation
    ("N", "N.octonion_norm_is_multiplicative", "T[half + i][half + j] = (-s * cj, k)", "T[half + i][half + j] = (s * cj, k)"),
    ("N", "N.octonion_norm_is_multiplicative", "T[half + i][j] = (s * cj, half + k)", "T[half + i][j] = (s, half + k)"),
    ("N", "N.free_H9_word_coefficients", "return sub(sc(2, br(U4(x, z), T2(y, x,", "return sub(sc(1, br(U4(x, z), T2(y, x,"),
    ("N", "N.free_H9_word_coefficients", "return sub(sc(2, br(x, br(x, y))), br(br(x, x), y))", "return sub(sc(3, br(x, br(x, y))), br(br(x, x), y))"),
    ("N", "N.free_H9_word_coefficients", "return sub(add(br(x, br(z, y)), br(z, br(x, y))), br(br(x, z), y))", "return add(add(br(x, br(z, y)), br(z, br(x, y))), br(br(x, z), y))"),
    ("N", "N.free_H9_word_coefficients", "U4(z, br(y, y)))))", "U4(z, br(y, x)))))"),
    ("N", "N.free_H8_word_coefficients", "return sub(sc(2, T2(U4(x, U4(y, z)), w, z))", "return sub(sc(1, T2(U4(x, U4(y, z)), w, z))"),
    ("N", "N.free_H8_word_coefficients", "{\"xyzyxzxy\": 64, \"yxzxyzyx\": 64}", "{\"xyzyxzxy\": 128, \"yxzxyzyx\": 128}"),
    ("N", "N.G8_G9_vanish_on_free_associative_ring", "return sub(H9x128(x, y, z), H9x128(y, x, z))", "return add(H9x128(x, y, z), H9x128(y, x, z))"),
    ("N", "N.G8_G9_vanish_on_free_associative_ring", "return sub(H8x64(x, y, z), H8x64(y, x, z))", "return add(H8x64(x, y, z), H8x64(y, x, z))"),
    ("N", "N.G9x128_is_128_times_textbook_G9", "[F(c, 128) for c in G9x128(*t)] == oracle_G9(*t)", "[F(c, 64) for c in G9x128(*t)] == oracle_G9(*t)"),
    ("N", "N.G9x128_is_128_times_textbook_G9", "[x2, oconj(x1), d[2]]]", "[x2, x1, d[2]]]"),
    ("N", "N.G9x128_is_128_times_textbook_G9", "(1, 7, 6), (2, 5, 7)", "(1, 6, 7), (2, 5, 7)"),
    ("N", "N.G9x128_is_128_times_textbook_G9", "out = out + [F(1, 2) * (", "out = out + [F(1, 1) * ("),
    ("N", "N.G8x64_is_64_times_textbook_G8", "[F(c, 64) for c in G8x64(*t)] == oracle_G8(*t)", "[F(c, 128) for c in G8x64(*t)] == oracle_G8(*t)"),
    ("N", "N.trace_pairings_and_G8_relation_on_sample", "q != 0 and ip(g, [1] * 3 + [0] * 24) == 6 * q", "q != 0 and ip(g, [1] * 3 + [0] * 24) == 3 * q"),
    ("N", "N.trace_pairings_and_G8_relation_on_sample", "(1 if i < 3 else 2)\n    return r", "1\n    return r"),
    ("N", "N.trace_pairings_and_G8_relation_on_sample", "ip(G8x64(a, b, c), c) == 3 * q", "ip(G8x64(a, b, c), c) == 6 * q"),
    ("N", "N.G8x64_is_128_times_gradient_of_Q8", "ok += 2 * ip(G8x64(a, b, c), z)", "ok += 1 * ip(G8x64(a, b, c), z)"),
    ("N", "N.G8x64_is_128_times_gradient_of_Q8", "- 2 * Q8x128(a, b, z)", "- 1 * Q8x128(a, b, z)"),
    # relations as polynomial identities
    ("R", "R.trace_pairings_on_slice", "ip(gc, C) == 3 * q", "ip(gc, C) == 6 * q"),
    ("R", "R.cyclic_vector_identity_on_slice", "br(B, G8x64(C, A, B))", "br(B, G8x64(A, C, B))"),
    # invariance and slice formulas
    ("T", "T.shear_invariance_on_the_slice", "G9x128(add(A, B), B, CDIAG)", "G9x128(add(A, CDIAG), B, CDIAG)"),
    ("S", "S.ordered_complex_frame", "JU = 2 ", "JU = 3 "),
    ("S", "S.ordered_complex_frame", "for k in range(8):\n        if k not in used", "for k in (1, 0, 2, 3, 4, 5, 6, 7):\n        if k not in used"),
    ("S", "S.diagonal_of_G9", "[-128 * q, -512 * q, -128 * q]", "[-128 * q, -256 * q, -128 * q]"),
    ("S", "S.diagonal_of_G9", "k.append((d if (i + r) % 2 == 0 else -d).c())", "k.append((d if (i + r) % 2 == 0 else -d))"),
    ("S", "S.slot1_of_G9", "slot(e3, K[0], K[1], K[3])", "slot(e3, K[1], K[0], K[3])"),
    ("S", "S.slot1_of_G9", "+ Kc[k] * (2 * r)) * y * 128", "+ Kc[k] * r) * y * 128"),
    ("S", "S.slot3_of_G9", "slot(e1, K[2], K[3], K[0])", "slot(e1, K[2], K[3], K[1])"),
    ("S", "S.slot2_of_G9", "(lb[k] - la[k]).b * y * 2", "(lb[k] + la[k]).b * y * 2"),
    ("S", "S.slot2_of_G9", "e2 = -(e1 + e3)", "e2 = e1 + e3"),
    ("S", "S.column_norms", "t == 2 * (nn(a1) + nn(b1))", "t == 1 * (nn(a1) + nn(b1))"),
    ("S", "S.adjugate_form", "- 2 * d * h * ab)", "+ 2 * d * h * ab)"),
    # bivectors
    ("P", "P.pairing_of_the_six_components", "PAIRSIGN = -1 ", "PAIRSIGN = 1 "),
    ("P", "P.pairing_of_the_six_components", "r = r + a[k].c() * b[k]", "r = r + a[k] * b[k].c()"),
    ("P", "P.determinant_in_principal_angles", "ceq(D, al1 * al3 * tt)", "ceq(D, al1 * al3 * tau[0])"),
    ("P", "P.trace_and_determinant_of_H", "return [[P[i][0] * Q[j][0].c() - P[i][1]", "return [[P[i][0] * Q[j][0].c() + P[i][1]"),
    ("P", "P.norms_of_a_and_b", "nb = sum((B[i][j].n2() * (1 - rho[j] * rho[j])", "nb = sum((B[i][j].n2() * (1 - rho[i] * rho[i])"),
    ("P", "P.squares_of_a_and_b", "D * e_ * -2)", "D * e_ * 2)"),
    ("P", "P.eight_cross_pairings", "(rho[1 - j] * tau[j] * tau[j])\n    near_c", "(rho[j] * tau[j] * tau[j])\n    near_c"),
    ("P", "P.eight_cross_pairings", "cof(H, i, j) * (rho[1 - i] * tt)", "cof(H, i, j) * (rho[i] * tt)"),
    ("P", "P.gamma1_main_plus_extra", "main = al3.c() * tt * Cx(mu[0])", "main = al3.c() * tt * Cx(mu[1])"),
    ("P", "P.gamma3_main_plus_extra", "H3[i][j].n2() * rho[1 - j]", "H3[i][j].n2() * rho[j]"),
    ("P", "P.slot1_cross_term", "adjA[a_][h].c() * (rho[h] * tau[1 - h] * tau[1 - h])", "adjA[a_][h].c() * (rho[h] * tau[h] * tau[h])"),
    # scalar inequalities
    ("I", "I.VLO_below_v", "VLO = F(6933, 10000)", "VLO = F(6934, 10000)"),
    ("I", "I.v_is_the_maximum_value", "V = Q2(F(50053, 6718464)", "V = Q2(F(50054, 6718464)"),
    ("I", "I.v_is_the_maximum_value", "F(95489, 6718464))\nVLO", "F(95490, 6718464))\nVLO"),
    ("I", "I.v_is_the_maximum_value", "X0 = Q2(F(5, 128)", "X0 = Q2(F(7, 128)"),
    ("I", "I.angle_weights_at_most_Delta", "Dl = u + w - u * w", "Dl = u + w - 2 * u * w"),
    ("I", "I.diagonal_angle_weight", "+ (u - w) ** 2 + u * w, 1,", "+ (u - w) ** 2 - u * w, 1,"),
    ("I", "I.phase_elimination", "(2 * u * w - 18 * w * w)", "(2 * u * w - 17 * w * w)"),
    ("I", "I.core_in_symmetric_variables", "core = 18 * a * b * c * d", "core = 17 * a * b * c * d"),
    ("I", "I.product_of_asymmetries", "== (al - be) ** 2", "== (al + be) ** 2"),
    ("I", "I.core_asymmetry_bound", "x * (F(320, 9) - F(128, 9) * x)", "x * (F(320, 9) - F(127, 9) * x)"),
    ("I", "I.slope_inequality", "(y + s) ** 2 - 4 * y * s == (y - s) ** 2", "(y + s) ** 2 - 2 * y * s == (y - s) ** 2"),
    ("I", "I.core_as_one_variable_quartic", "k = F(2048, 6561)", "k = F(2047, 6561)"),
    ("I", "I.square_certificate_for_the_quartic", "b1 = X0 * 32 - 23", "b1 = X0 * 32 - 22"),
    ("I", "I.maximiser_parameters_positive", "SMAX, MMAX, YMAX = X0 * F(4, 3)", "SMAX, MMAX, YMAX = X0 * F(5, 3)"),
    ("I", "I.slot1_one_variable_bound", "SHARE = (F(3, 10), F(2, 5), F(3, 10))", "SHARE = (F(1, 4), F(1, 2), F(1, 4))"),
    ("I", "I.slot2_two_variable_inequality", "SHARE = (F(3, 10), F(2, 5), F(3, 10))", "SHARE = (F(7, 20), F(3, 10), F(7, 20))"),
    ("I", "I.shares_sum_to_one", "SHARE = (F(3, 10), F(2, 5), F(3, 10))", "SHARE = (F(3, 10), F(1, 2), F(3, 10))"),
    ("I", "I.elementary_maxima", "g1 = F(4, 27) - x * x * (1 - x)", "g1 = F(3, 27) - x * x * (1 - x)"),
    ("I", "I.constant_four_thirds", "== F(3, 4) * (x - F(1, 3)) ** 2", "== F(3, 4) * (x - F(1, 2)) ** 2"),
    ("I", "I.constant_27_over_4", "F(27, 4) - 4 * (1 - x) * (1 + x) ** 3", "F(26, 4) - 4 * (1 - x) * (1 + x) ** 3"),
    ("I", "I.slot2_quadratic_constant", "C_Q2 = F(113, 48)", "C_Q2 = F(112, 48)"),
    ("I", "I.W_free_maximum", "F(108, 361) * T ** 3 -", "F(107, 361) * T ** 3 -"),
    ("I", "I.W_uniform_bound", "4 * z * z - F(56, 5) * z ** 4", "4 * z * z - F(60, 5) * z ** 4"),
    ("I", "I.slot2_two_variable_inequality", "J - F(1, 100) * DD", "J - F(1, 10) * DD"),
    ("I", "I.slot2_two_variable_inequality", "- F(27, 8) * 4 * DD", "- F(27, 1) * 4 * DD"),
    ("I", "I.slot2_two_variable_inequality", "- 32 * P * U ** 3 * DD * gg)", "- 40 * P * U ** 3 * DD * gg)"),
    ("I", "I.A1_quadratic_maximum", "CHECK(\"I.A1_quadratic_maximum\", F(72, 17)", "CHECK(\"I.A1_quadratic_maximum\", F(71, 17)"),
    ("I", "I.bernstein_test_rejects_a_negative_polynomial", "or depth >= limit:\n        return False", "or depth >= limit:\n        return True"),
    ("I", "I.completeness", "CHECK(\"I.core_in_symmetric_variables\", core == want, 1)", "pass"),
    # arbitrary C
    ("C", "C.dual_certificate_for_3v", "CBAR = F(3, 2)", "CBAR = F(29, 20)"),
    ("C", "C.slots_from_three_spin1_values", "-(d1 * (c3 * g2[k] + c2 * g3[k]))", "-(d1 * (c3 * g2[k] - c2 * g3[k]))"),
    ("C", "C.diagonal_from_one_value", "(c1 - c2) * (c3 * c3 + 2 * c1 * c2)]", "(c1 - c2) * (c3 * c3 + c1 * c2)]"),
    ("C", "C.diagonal_bound", "bernstein_nonneg(one(2 * CBAR * 18 * N3 - val(pb)))", "bernstein_nonneg(one(2 * CBAR * 5 * N3 - val(pb)))"),
    # attainment
    ("W", "W.attainment_plus", "Cx(S * F(1, 9), S * t * sign)", "Cx(S * F(1, 8), S * t * sign)"),
    ("W", "W.attainment_plus", "vals = (YMAX, SMAX, Q2(MMAX), Q2(F(80, 81)))", "vals = (YMAX, SMAX, Q2(MMAX), Q2(F(79, 81)))"),
    ("W", "W.attainment_plus", "F(2, 3), (Q2(1) - X0) * F(2, 3)", "F(3, 4), (Q2(1) - X0) * F(2, 3)"),
    ("W", "W.attainment_plus", "V = Q2(F(50053, 6718464)", "V = Q2(F(50053, 6718465)"),
    ("W", "W.Q8_plus", "MMAX * F(80, 81) * (128 * 128)", "MMAX * F(81, 81) * (128 * 128)"),
    ("W", "W.Q8_opposite_signs", "Cx(S * F(1, 9), S * t * sign)", "Cx(S * F(1, 9), S * t)"),
    ("W", "W.minimal_polynomial_of_v", "V * 4054293", "V * 4054294"),
    # criticality in all directions, including N = diag(1,-2,1)
    ("K", "K.N_derivative_for_orthogonal_columns", "NDIR = [1, -2, 1]", "NDIR = [1, -1, 0]"),
    ("K", "K.N_derivative_for_orthogonal_columns", "+ 8 * n2 * n3 * (n2 * n4 - n1 * n3)", "+ 7 * n2 * n3 * (n2 * n4 - n1 * n3)"),
    ("K", "K.N_derivative_for_orthogonal_columns", "+ 4 * (n1 * n3 - n2 * n4)", "+ 4 * (n1 * n3 + n2 * n4)"),
    ("K", "K.N_derivative_vanishes_at_both_witnesses", "Cx(S), Cx(M), Cx(M), Cx(S * F(1, 9)", "Cx(S), Cx(M), Cx(M * 2), Cx(S * F(1, 9)"),
    ("K", "K.critical_in_all_78_directions_plus", "MULT = 3 ", "MULT = 4 "),
    ("K", "K.N_derivative_vanishes_at_both_witnesses", "vals = (YMAX, SMAX, Q2(MMAX), Q2(F(80, 81)))", "vals = (YMAX, SMAX, Q2(MMAX), Q2(F(80, 82)))"),
    ("K", "K.critical_in_all_78_directions_minus", "Cx(S * F(1, 9), S * t * sign)", "Cx(S * F(sign, 9), S * t * sign)"),
    # Hessian
    ("H", "H.LDL_test_rejects_indefinite_matrices", "if A[k][k] <= 0:\n            return False", "if A[k][k] <= 0:\n            return True"),
    ("H", "H.rational_point_value", "isqrt_frac(F(80, 81), bits)", "isqrt_frac(F(79, 81), bits)"),
    ("H", "H.negative_on_23_dimensions", "28, 31, 29, 2, 54]", "28, 31, 29, 29, 54]"),
    ("H", "H.second_derivative_from_values", "(2 * g[0][k] * g[2][k]", "(1 * g[0][k] * g[2][k]"),
    ("H", "H.second_derivative_from_values", "r[2][k] += c * (x0 * y2 + x1 * y1", "r[2][k] += c * (x0 * y2 + 2 * x1 * y1"),
    ("H", "H.tangent_values_minus_6v_and_0", "euclid - 3 * v128 * inner", "euclid - 4 * v128 * inner"),
    ("H", "H.tangent_values_minus_6v_and_0", "euclid - 3 * v128 * inner", "euclid + 3 * v128 * inner"),
    ("H", "H.perturbation_budget", "SHIFT_BITS = 20 ", "SHIFT_BITS = 118 "),
    ("H", "H.perturbation_budget", "FLOOR_BITS = 120 ", "FLOOR_BITS = 24 "),
    ("H", "H.perturbation_budget", "POINT_BITS = 180 ", "POINT_BITS = 160 "),
    ("H", "H.negative_on_23_dimensions", "(den >> SHIFT_BITS if i == j else 0)", "(den << 3 if i == j else 0)"),
    # oracle
    ("O", "O.near_maximiser", "d * d <= 95489 ** 2", "d * d <= 95450 ** 2"),
    ("O", "O.near_maximiser", "F(6239, 10000), F(7448, 10000)", "F(6439, 10000), F(7448, 10000)"),
    ("O", "O.agrees_with_main_evaluator", "ok = g == [F(c, 128) for c in G9x128(A, B, C)]", "ok = g == [F(c, 127) for c in G9x128(A, B, C)]"),
    ("O", "O.G8_and_G9_vanish_on_quaternionic_triple", "c if k % 8 < 4 else 0", "c if k % 8 < 5 else 0"),
]

CLI = [(["--bogus"], 2), (["--only", "Z"], 2), (["--only", "I", "--only", "W"], 2), (["--only"], 2), (["extra"], 2)]


def run_source(text, argv):
    ns = {"__name__": "mutant"}
    out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        try:
            exec(compile(text, "mutant", "exec"), ns)
            code = ns["main"](argv)
        except SystemExit as ex:
            code = ex.code
        except Exception as ex:
            return -1, "FAIL exception.%s" % type(ex).__name__, err.getvalue()
    return code, out.getvalue(), err.getvalue()


def first_fail(out):
    for line in out.splitlines():
        if line.startswith("FAIL "):
            return line.split()[1]
    return ""


def job(k):
    with open(TARGET, encoding="utf-8") as fh:
        src = fh.read()
    if k[0] == "base":
        code, out, err = run_source(src, ["--only", k[1]])
        passed = {line.split()[1] for line in out.splitlines() if line.startswith("PASS ")} | {k[1] + ".completeness"}
        known = all(m[1] in passed for m in M if m[0] == k[1])
        return type(code) is int and code == 0 and not err and known and "PARTIAL RUN" in out, "baseline " + k[1]
    if k[0] == "cli":
        code, _, _ = run_source(src, CLI[k[1]][0])
        return code == CLI[k[1]][1], "cli %s" % " ".join(CLI[k[1]][0])
    group, want, old, new = M[k[1]]
    if src.count(old) != 1:
        return None, "mutant %d: text occurs %d times" % (k[1], src.count(old))
    code, out, err = run_source(src.replace(old, new), ["--only", group, "--fail-fast"])
    got = first_fail(out)
    if type(code) is int and code == 0:
        return "SURVIVED", "mutant %d %s" % (k[1], want)
    clean = type(code) is int and code == 1 and not err and "PARTIAL RUN" in out
    return (True if clean and got == want else "MISATTRIBUTED"), "mutant %02d assigned %s first failure %s" % (k[1], want, got)


def main():
    ap = argparse.ArgumentParser(description="mutation audit", allow_abbrev=False)
    ap.add_argument("--jobs", type=int, default=min(8, os.cpu_count() or 1))
    a = ap.parse_args()
    groups = sorted({m[0] for m in M})
    jobs = [("base", g) for g in groups] + [("cli", i) for i in range(len(CLI))] + [("mut", i) for i in range(len(M))]
    with multiprocessing.get_context("fork").Pool(max(1, a.jobs)) as pool:
        res = pool.map(job, jobs, chunksize=1)
    killed = survived = mis = bad = 0
    for k, (r, note) in zip(jobs, res):
        word = "ok" if r is True else ("INVALID" if r is None or r is False else r)
        print("%-13s %s" % ("KILLED" if r is True and k[0] == "mut" else word, note))
        if k[0] == "mut":
            killed += r is True
            survived += r == "SURVIVED"
            mis += r == "MISATTRIBUTED"
        bad += r is not True
    print("mutants: %d  killed: %d  survivors: %d  misattributed: %d  baselines: %d  cli: %d  problems: %d"
          % (len(M), killed, survived, mis, len(groups), len(CLI), bad))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
