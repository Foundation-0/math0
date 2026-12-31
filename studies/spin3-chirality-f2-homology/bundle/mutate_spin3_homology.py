"""Perturbation suite for the exact verifier.

Usage: mutate_spin3_homology.py [--json] [--jobs N] [--reseal]

Three kinds of perturbation are applied in memory:
  data    one entry of the certificate file is changed
  source  one formula of the verifier is changed
  text    one printed number or statement of a document is changed

A perturbation counts as REJECTED only if the first failing check is the one
assigned to it and it fails there because a mathematical condition is false.
SURVIVED: all checks pass.  MISATTRIBUTED: another check fails first.
EXCEPTION: the run stops with an error other than a failed condition.

Every check that can be affected is run, in order, up to the first failure.
For a data perturbation these are the checks that read the changed section.
For a source perturbation these are the checks that execute the function
containing the change; a change outside every function affects all checks.
Both sets are measured in an unperturbed run.  A check outside the set runs
the same code on the same input as before, so its result cannot change.

None of this uses a stored receipt or checksum: every perturbed bundle is judged
by a fresh run of the verifier.  With --reseal the false statements and weakened
checks of the list RESEAL are written to a copy of the bundle on disk, and a
fresh `run_r4.py --write` is started there.  It must fail at the assigned check
and must leave the previous receipt and checksum file untouched.

If the unperturbed bundle does not pass, a report with status BASELINE_FAIL is
printed and nothing is perturbed.
"""
import ast
import copy
import json
import subprocess
import sys
import tempfile
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
TARGET = HERE.joinpath("verify_spin3_homology.py")
CODE_NAME = "perturbed"
MAN, REP = "MANUSCRIPT.md", "STUDY_REPORT.md"
RUNNER, RECEIPT, SUMS = "run_r4.py", "R4_RECEIPT.json", "SHA256SUMS.txt"
FAILURE = "R4_FAILURE.json"
CERT = "spin3_chirality_homology_certificates.json"
TEXT_CHECKS = {"theorem_statements", "documents", "reviewed_text"}
# exact size of the suite; a removed or added case is an error
EXPECTED = {"data": 80, "source": 63, "text": 49}
EXPECTED_RESEAL = 15


def add(k):
    return ("add", k)


def put(v):
    return ("put", v)


def xor(k):
    return ("xor", k)


DATA = [
    # Part I
    ("p1_harmonic_basis", "p1_harmonics", ["2", "rows", 1, 0], add(1)),
    ("p1_harmonic_basis", "p1_harmonics", ["3", "rows", 4, 2], add(-1)),
    ("p1_harmonic_basis", "p1_harmonics", ["4", "rows", 0, 14], add(1)),
    ("p1_harmonic_basis", "p1_harmonics", ["2", "den"], add(1)),
    ("p1_harmonic_basis", "p1_harmonics", ["1", "rows", 0, 0], add(1)),
    ("p1_harmonic_basis", "p1_harmonics", ["3", "rows", 0], ("neg_scale", 2)),
    ("p1_integral_form", "p1_integral", ["2", "K", 0, 0], add(1)),
    ("p1_integral_form", "p1_integral", ["3", "L", 1, 0], add(1)),
    ("p1_integral_form", "p1_integral", ["4", "K", 14, 3], add(-1)),
    ("p1_integral_form", "p1_integral", ["4", "L", 8, 14], add(1)),
    ("p1_polynomial_lift", "p1_integral_D", ["1", 0, 0, 0, 4], add(1)),
    ("p1_polynomial_lift", "p1_integral_D", ["2", 1, 1, 0, 4], add(1)),
    ("p1_polynomial_lift", "p1_integral_D", ["3", 2, 5, 1, 4], add(-1)),
    ("p1_polynomial_lift", "p1_integral_D", ["4", 8, 0, 0, 4], add(2)),
    ("p1_polynomial_lift", "p1_integral_D", ["4", 3, 3, 2, 0], add(1)),
    ("p1_jacobian", "p1_generators", ["1", 0], ("swap", 0, 1)),
    ("p1_jacobian", "p1_generators", ["2", 1, 0, 1], put("5/7")),
    ("p1_jacobian", "p1_generators", ["3", 2], ("swap", 0, 1)),
    ("p1_jacobian", "p1_generators", ["4", 0, 0, 1], put("1/2")),
    ("p1_chart_series", "p1_charts", ["taylor", 1], put("1/3")),
    ("p1_chart_series", "p1_charts", ["taylor", 12], put("1/7")),
    ("p1_chart_series", "p1_charts", ["pade", "1", "p", 1], put("2/15")),
    ("p1_chart_series", "p1_charts", ["pade", "2", "q", 2], put("8/23")),
    ("p1_chart_series", "p1_charts", ["pade", "2", "error"], put("128/72767")),
    ("p1_cg_equivariance", "p1_cg", ["1,1,1", "entries", 0, 3], put(-1)),
    ("p1_cg_equivariance", "p1_cg", ["2,2,3", "norm"], add(1)),
    ("p1_cg_equivariance", "p1_cg", ["1,2,2", "entries", 0, 3], add(1)),
    ("p1_cg_equivariance", "p1_cg", ["2,3,4", "entries", 0, 2], ("cycle", 7)),
    ("p1_cg_equivariance", "p1_cg", ["4,4,4", "entries", 5, 3], add(1)),
    # Part II
    ("p2_templates", "p2_templates", ["T1_generic_tetrahedron", "points", 0, 0], add(1)),
    ("p2_templates", "p2_templates", ["T4_disphenoid_D2", "points", 2, 1], ("neg",)),
    ("p2_templates", "p2_templates", ["T5_twelve_atom_T", "symmetry", 0], add(-1)),
    ("p2_templates", "p2_templates", ["C1_regular_tetrahedron", "symmetry", 1], put(0)),
    ("p2_templates", "p2_templates", ["T3_six_atom_D2", "shells", 0], add(1)),
    ("p2_vector_forms", "p2_kernels", ["111"], add(1)),
    ("p2_vector_forms", "p2_kernels", ["122"], ("neg",)),
    ("p2_vector_forms", "p2_kernels", ["223"], add(5)),
    ("p2_vector_forms", "p2_kernels", ["234"], add(-7)),
    ("p2_pseudoscalars", "p2_templates", ["T1_generic_tetrahedron", "value"], ("neg",)),
    ("p2_pseudoscalars", "p2_templates", ["T3_six_atom_D2", "value"], add(1)),
    ("p2_pseudoscalars", "p2_templates", ["T5_twelve_atom_T", "value"], add(1)),
    ("p2_pseudoscalars", "p2_templates", ["T2_peroxide_C2", "channels", 0], add(1)),
    ("p2_pseudoscalars", "p2_templates", ["T4_disphenoid_D2", "triple", 2], add(1)),
    ("p2_ladder", "p2_ladder", ["T4_disphenoid_D2", "first", 0], put(1)),
    ("p2_ladder", "p2_ladder", ["T3_six_atom_D2", "vanishing", 0, 0], add(1)),
    ("p2_ladder", "p2_ladder", ["T5_twelve_atom_T", "first", 2], add(1)),
    ("p2_closed_forms", "p2_closed_forms", ["disphenoid_234"], add(1)),
    ("p2_closed_forms", "p2_closed_forms", ["six_atom_223"], ("neg",)),
    ("p2_closed_forms", "p2_closed_forms", ["twelve_atom_346"], add(1)),
    ("p2_band_limit", "p2_closed_forms", ["disphenoid_2223"], add(1)),
    ("p2_min_degree", "p2_min_degree", ["centred", 7], put(1)),
    ("p2_min_degree", "p2_min_degree", ["uncentred", 5], put(1)),
    ("p2_min_degree", "p2_min_degree", ["empty_uncentred", 2], add(2)),
    ("p2_min_degree", "p2_min_degree", ["empty_centred", 3], add(-2)),
    ("p2_min_degree", "p2_min_degree", ["witness_uncentred", 3, 2], add(1)),
    ("p2_min_degree", "p2_min_degree", ["value_uncentred"], ("neg",)),
    # Part III
    ("p3_complexes", "p3_codes", ["surface_d3", "HX", 0], xor(4)),
    ("p3_complexes", "p3_codes", ["surface_d7", "HZ", 10], xor(1)),
    ("p3_complexes", "p3_codes", ["color_d3", "HX", 1], xor(1)),
    ("p3_complexes", "p3_codes", ["color_d5", "k"], add(1)),
    ("p3_complexes", "p3_codes", ["toric_3", "rank_HX"], add(1)),
    ("p3_logicals", "p3_codes", ["surface_d5", "LX", 0], xor(1)),
    ("p3_logicals", "p3_codes", ["color_d5", "LZ", 0], xor(2)),
    ("p3_logicals", "p3_codes", ["toric_3", "LX"], ("swap", 0, 1)),
    ("p3_logicals", "p3_codes", ["surface_d3", "LZ", 0], put(0)),
    ("p3_witness", "p3_witnesses", ["surface_d7", "stabilizer"], xor(1)),
    ("p3_witness", "p3_witnesses", ["color_d3", "e3"], xor(1)),
    ("p3_witness", "p3_witnesses", ["color_d5", "pairing"], put(0)),
    ("p3_witness", "p3_witnesses", ["toric_3", "e2"], xor(8)),
    ("p3_distance", "p3_codes", ["surface_d5", "distance"], add(-1)),
    ("p3_distance", "p3_codes", ["color_d7", "distance"], add(1)),
    ("p3_disc", "p3_restriction", ["d5", "colours", 0], ("cycle", 3)),
    ("p3_disc", "p3_restriction", ["d3", "colours"], ("swap", 0, 1)),
    ("p3_restriction", "p3_restriction", ["d3", "maps", 0, "pi1", 0], xor(3)),
    ("p3_restriction", "p3_restriction", ["d5", "maps", 1, "d2", 0], xor(1)),
    ("p3_restriction", "p3_restriction", ["d7", "maps", 2, "d1", 3], xor(1)),
    ("p3_systole", "p3_restriction", ["d7", "cosystole"], add(1)),
    ("p3_systole", "p3_restriction", ["d3", "cosystole"], add(-1)),
    ("certificate_canonical", "p2_templates", ["C2_mirror_disphenoid", "note"], put("0")),
    ("certificate_canonical", "p3_codes", ["color_d3", "label"], put(3)),
]

# Checks weakened so that a wrong lower bound in Theorem 10 would go unnoticed.  The
# computed numbers stay correct, so only the tests of the guard can reveal the change.
WEAKENED = [
    # the search starts at the claimed bound
    ("p2_min_degree", "for g in range(1, len(dims), 2):", "for g in range(claimed, len(dims), 2):"),
    # the comparison with the claimed bound compares a value with itself
    ("p2_min_degree", "if least != claimed:", "if least != least:"),
    # invariants below the claimed bound are ignored
    ("p2_min_degree", "if dims[g] and least is None:",
     "if dims[g] and least is None and g >= claimed:"),
]

SOURCE = WEAKENED + [
    ("p1_chart_blowup", "cosine, sine = 1 - t * t, 2 * t", "cosine, sine = 1 - t * t, 2 * s"),
    ("p1_chart_series", "end = Fraction(3, 4)", "end = Fraction(2)"),
    ("theorem_statements", "(fmt(slope), fmt(ratio)))", "(fmt(slope), fmt(lead)))"),
    ("theorem_statements", "weights[d] = low", "weights[d] = low + d"),
    ("theorem_statements", "triangles[nf], retained[nf] = n, len(edges[0])",
     "triangles[nf], retained[nf] = n, len(edges[0]) + nf"),
    ("theorem_statements", "len(set(x)))\n", "len(set(x)) + 1)\n"),
    ("p2_quartic", "CITED_RATIO = 4", "CITED_RATIO = 3"),
    ("p2_quartic", "a * b + b * e + e * a", "a * b + b * e + 2 * e * a"),
    ("p2_quartic", "true = [u - 3 * p for", "true = [u - 4 * p for"),
    ("p3_disc", "need(ends == (sorted(set(outer) - {v}) if v in outer else []),",
     "need(ends == [],"),
    ("p3_disc", "need(len(vertices) - len(star) + len(tri) == 1,",
     "need(len(vertices) - len(star) + len(tri) == 2,"),
    ("p3_restriction", "every, outer = (1 << n) - 1,", "every, outer = (1 << n) - 2,"),
    ("p3_systole", "c.need(cycle == {1},", "c.need(cycle == {2},"),
    ("p1_square_class", "root *= factorial(2 * k - 1)", "root *= factorial(2 * k)"),
    ("p1_square_class", "== squarefree(2 * factorial(l + m) * factorial(l - m)),",
     "== squarefree(factorial(l + m) * factorial(l - m)),"),
    ("p1_square_class", "if p % 4 == 3:", "if p % 4 == 1:"),
    ("p1_polynomial_lift", "new_u, new_v = [Z(qw, qz), Z(qy, qx)]",
     "new_u, new_v = [Z(qw, qz), Z(qy, -qx)]"),
    ("p1_orthogonality", "target = norm_poly() ** (2 * l) * (den * den)",
     "target = norm_poly() ** l * (den * den)"),
    ("p1_homomorphism", "polymatmul(rotation(p), rotation(q)) == rotation(qmul(p, q))",
     "polymatmul(rotation(p), rotation(q)) == rotation(qmul(q, p))"),
    ("p1_homomorphism", "f = den * n ** (2 * l)", "f = den * n ** l"),
    ("p1_degree_sharp", "lap = psum([diff(diff(p, i), i) for i in range(4)])",
     "lap = psum([diff(diff(p, i), i) for i in range(3)])"),
    ("p1_jacobian", "w = 4 * l * (2 * l + 1) * qnorm2(q)", "w = 4 * l * (2 * l + 2) * qnorm2(q)"),
    ("p1_jacobian", "field = qmul(qv, tuple(P.of(t) for t in units[a]))",
     "field = qmul(tuple(P.of(t) for t in units[a]), qv)"),
    ("p1_chart_blowup", "a = (3 * e - nn) * (e + nn)", "a = (3 * e - nn) * (3 * e + nn)"),
    ("p1_chart_blowup", "c.need(valuation(a) == 2,", "c.need(valuation(a) == 1,"),
    ("p1_chart_blowup", "fro == Fraction(2, h * h)", "fro == Fraction(2, h)"),
    ("p1_chart_series", "u = [(int(k == 0) - t) * Fraction(1, 2)",
     "u = [(int(k == 0) - t) * Fraction(1, 4)"),
    ("p1_rational_charts", "c.need(tr + n2 == 4 * w * w,", "c.need(tr + n2 == 2 * w * w,"),
    ("p1_rational_charts", "lead = h * x - (1 + trace) * h * Fraction(x, 4)",
     "lead = h * x - (1 + trace) * h * Fraction(x, 2)"),
    ("p1_cg_equivariance", "rhs = scale(matmul(c.dval(L, q), cm), qnorm2(q) ** k * da * db)",
     "rhs = scale(matmul(c.dval(L, q), cm), da * db)"),
    ("p1_cg_racah", "s += Fraction((-1) ** k, d)", "s += Fraction(1, d)"),
    ("p1_cg_racah", "pre = Fraction((2 * L + 1) *", "pre = Fraction((2 * L + 2) *"),
    ("p1_cg_completeness", "for L in range(abs(a - b), a + b + 1):\n                norm, cm",
     "for L in range(abs(a - b) + 1, a + b + 1):\n                norm, cm"),
    ("p1_cg_completeness", "tot[i][j] += Fraction(v * w, norm)",
     "tot[i][j] += Fraction(v * w, norm + 1)"),
    ("p2_parity", "all(not (s * (-1) ** l + t * -1) for s, t in zip(f, g))",
     "all(not (s * (-1) ** (l + 1) + t * -1) for s, t in zip(f, g))"),
    ("p2_parity", "if t[0] <= t[1] <= t[2] <= t[0] + t[1] and not sum(t) & 1]",
     "if t[0] <= t[1] <= t[2] <= t[0] + t[1]]"),
    ("p2_vector_forms", "f[3][2]), d * (5 * xz * yz - xy * zz)", "f[3][2]), d * (5 * xz * yz + xy * zz)"),
    ("p2_rotation", "y = rotate(x, q, n)", "y = rotate(x, q, n + 1)"),
    ("p2_rotation", "w, _ = triple(*[multipole(neg(y), l, a)", "w, _ = triple(*[multipole(y, l, a)"),
    ("p2_antisymmetry", "c.need(v == -w and v != 0,", "c.need(v == w and v != 0,"),
    ("p2_antisymmetry", "min(dis, key=sum) == (2, 3, 4)", "min(dis, key=sum) == (3, 4, 6)"),
    ("p2_ladder", "for l in (1, 2, 5):\n            c.need(is_zero_form(multipole(cl[",
     "for l in (1, 2, 3):\n            c.need(is_zero_form(multipole(cl["),
    ("p2_closed_forms", "vander = (aa - bb) * (bb - ee) * (ee - aa)",
     "vander = (aa - bb) * (bb - ee) * (ee + aa)"),
    ("p2_band_limit", "for l in (0, 1, 2):", "for l in (0, 1, 2, 3):"),
    ("p2_controls", "c.need(odd_vanishes(x, t, 2), \"achiral",
     "c.need(not odd_vanishes(x, t, 2), \"achiral"),
    ("p2_controls", "c.need(det3(*x[:3]) != 0,", "c.need(det3(*x[:3]) == 0,"),
    ("p3_complexes", "is_x = (r + c) % 2 == 0", "is_x = (r + c) % 2 == 1"),
    ("p3_equivalence", "joint = sz + ez", "joint = sz"),
    ("p3_equivalence", "c.need(len(ker) == rank2(sx),", "c.need(len(ker) == rank2(sx) + 1,"),
    ("p3_exhaustive", "c.need(good == (1 << n) * len(members),",
     "c.need(good == (1 << n) * len(ker),"),
    ("p3_exhaustive", "pairing = not syndrome(lz, z)", "pairing = not syndrome(lz, e1)"),
    ("p3_structured", "c.need(p == ok and (w is not None) == ok and (not ok or combine(hx, w) == z),",
     "c.need(p == ok and (w is not None) == ok and (not ok or combine(hx, w) == e1),"),
    ("p3_structured", "c.need(good == len(members), \"all", "c.need(good == len(ker), \"all"),
    ("p3_distance", "dist[(u, p ^ t)] = dist[(v, p)] + 1", "dist[(u, p ^ t)] = dist[(v, p)] + 2"),
    ("p3_disc", "c.need(nf + 3 - ne + n == 1,", "c.need(nf + 3 - ne + n == 2,"),
    ("p3_restriction", "c.need(img == (d2[drop.index(f)] if f in drop else 0),",
     "c.need(img == (d2[drop.index(f)] if f in drop else 1),"),
    ("p3_unfolding", "c.need(3 * m - rank2(inc) == n,", "c.need(3 * m - rank2(inc) == n + 1,"),
    ("p3_unfolding", "c.need(rank2(two) == n - len(common),", "c.need(rank2(two) == n,"),
    ("p3_unfolding", "for v in common + [nf + a]]", "for v in common]"),
    ("p3_systole", "outer = [i for i, k in enumerate(keys) if min(k) >= nf]",
     "outer = [i for i, k in enumerate(keys) if min(k) < nf][:1]"),
]

# False versions of the central statements: (check, document, old, new).
FALSE_STATEMENTS = [
    ("theorem_statements", MAN, "If p is not zero then its degree is at least 7.",
     "If p is not zero then its degree is at least 5."),
    ("theorem_statements", MAN, "its degree is at least 9.", "its degree is at least 7."),
    ("theorem_statements", REP, "pseudoscalar is 7 with", "pseudoscalar is 5 with"),
    ("theorem_statements", REP, "and 9 if also", "and 7 if also"),
    ("theorem_statements", MAN, "= 4l(2l+1) |q|^(4l-2) I", "= 4l(2l+2) |q|^(4l-2) I"),
    ("theorem_statements", REP, "derivatives is 4l(2l+1)", "derivatives is 4l(2l+2)"),
    ("theorem_statements", MAN, "S_c has a nontrivial cycle of weight 1,",
     "S_c has a nontrivial cycle of weight 3,"),
    ("theorem_statements", REP, "have a nontrivial cycle of weight 1 for",
     "have a nontrivial cycle of weight 3 for"),
    ("theorem_statements", MAN, "| T5 | T(1,2,3); 12 points", "| T5 | T(1,2,3); 13 points"),
    ("theorem_statements", MAN, "* on T(a,b,c), generically 12 points",
     "* on T(a,b,c), generically 13 points"),
    ("theorem_statements", MAN, "is an invariant; table for l <= 4 |",
     "is an invariant; table for l <= 5 |"),
    ("theorem_statements", REP, "on twelve points is U - 3P, not U - 4P as printed",
     "on twelve points is U - 4P, not U - 3P as printed"),
]

TEXT = FALSE_STATEMENTS + [
    ("theorem_statements", MAN, "identity with the constant 4l(2l+1)",
     "identity with the constant 4l(2l+2)"),
    ("theorem_statements", REP, "* Jacobian constants 4l(2l+1)", "* Jacobian constants 4l(2l+2)"),
    ("theorem_statements", REP, "(3,4,6) on generically 12 points",
     "(3,4,6) on generically 13 points"),
    ("theorem_statements", MAN, "= 2 C3 abc V (U - 3P)", "= 2 C3 abc V (U - 4P)"),
    ("theorem_statements", MAN, "V (2U - 6P)", "V (2U - 8P)"),
    ("theorem_statements", MAN, "The exact factor is U - 3P.", "The exact factor is U - 4P."),
    ("theorem_statements", REP, "is a constant times abc V (U - 3P)",
     "is a constant times abc V (U - 4P)"),
    ("theorem_statements", REP, "prints U - 4P", "prints U - 3P"),
    ("theorem_statements", MAN, "that is 2, 3, 4:", "that is 2, 3, 5:"),
    ("theorem_statements", REP, "least cocycle weights 2, 3, 4", "least cocycle weights 3, 3, 4"),
    ("theorem_statements", MAN, "cocycle is (d+1)/2 at", "cocycle is (d-1)/2 at"),
    ("theorem_statements", MAN, "are attained for n = 4.", "are attained for n = 3."),
    ("theorem_statements", REP, "both attained by 4 points", "both attained by 3 points"),
    ("theorem_statements", MAN, "K has T = 2F+1 triangles", "K has T = 2F+3 triangles"),
    ("theorem_statements", MAN, "homogeneous of degree 2l and even in q",
     "homogeneous of degree 4l and even in q"),
    ("theorem_statements", MAN, "D^l(q)^T D^l(q) = |q|^(4l) I.", "D^l(q)^T D^l(q) = |q|^(2l) I."),
    ("theorem_statements", MAN, "that is, 12/65 of the couplings", "that is, 13/65 of the couplings"),
    ("theorem_statements", MAN, "inequality is (2,3,4), and it", "inequality is (3,4,6), and it"),
    ("theorem_statements", MAN, "symmetric in the points and homogeneous of odd degree",
     "symmetric in the points and of odd degree"),
    ("theorem_statements", MAN, "Exactly one of two types of certificate exists",
     "Exactly one certificate exists"),
    ("theorem_statements", MAN, "`P2.min_degree_centred = 9`", "`P2.min_degree_centred = 7`"),
    ("theorem_statements", MAN, "`P1.cg_rational_isometries = 12`",
     "`P1.cg_rational_isometries = 13`"),
    ("theorem_statements", MAN, "`P2.closed.six_atom_223 = -2123366400`",
     "`P2.closed.six_atom_223 = 2123366400`"),
    ("theorem_statements", REP, "`P1.jacobian_square.l3 = 84`", "`P1.jacobian_square.l3 = 48`"),
    ("theorem_statements", REP, "`P3.cosystole.d7 = 4`", "`P3.cosystole.d7 = 7`"),
    ("documents", MAN, "`P1.pade2_error = 128/72765`", "`P1.pade2_error = 128/72756`"),
    ("documents", MAN, "`P3.params.color_d5 = 19,1,5`", "`P3.params.color_d5 = 19,1,7`"),
    ("documents", MAN, "- `P3.systole.d7 = 1`\n", ""),
    ("documents", MAN, "- `P3.systole.d7 = 1`", "- `P3.systole.d9 = 1`"),
    ("documents", MAN, "of the 65 cases", "of the 66 cases"),
    ("documents", REP, "`P2.value.T1 = -14976000`", "`P2.value.T1 = -14976001`"),
    ("documents", REP, "Python 3.10 or later", "Python 3.10 or later on 4096 cores"),
    ("reviewed_text", MAN, "so 3T = 2E - 3.", "so 3T = 2E - 5."),
    ("reviewed_text", MAN, "= n - rank H_Z - k = rank H_X", "= n - rank H_Z + k = rank H_X"),
    ("reviewed_text", MAN, "one-sided slopes at h = 0 are 2 and -2",
     "one-sided slopes at h = 0 are 1 and -1"),
    ("reviewed_text", REP, "remain subject to mathematical peer review", "are verified by machine"),
    ("reviewed_text", REP, "couplings cover degrees up to 4", "couplings cover degrees up to 8"),
]

# Cases for --reseal: (check, file, old, new)
RESEAL = FALSE_STATEMENTS + [(chk, TARGET.name, old, new) for chk, old, new in WEAKENED]


def inventory():
    out = []
    for i, (chk, sec, path, op) in enumerate(DATA):
        name = "%s/%s:%s" % (sec, "/".join(map(str, path)), "_".join(map(str, op)))
        out.append(("data", chk, name, (sec, path, op)))
    for i, (chk, old, new) in enumerate(SOURCE):
        out.append(("source", chk, "source_%02d" % i, (old, new)))
    for i, (chk, doc, old, new) in enumerate(TEXT):
        out.append(("text", chk, "%s_%02d" % (doc.split(".")[0].lower(), i),
                    (doc, old, new)))
    return out


def apply_op(cert, sec, path, op):
    """Apply one change in place; returns False if nothing was changed."""
    node = cert[sec]
    for k in path[:-1]:
        node = node[k]
    k = path[-1]
    if op[0] == "put":
        old = node.get(k) if isinstance(node, dict) else node[k]
        node[k] = op[1]
        return old != op[1]
    old = copy.deepcopy(node[k])
    if op[0] == "add":
        node[k] += op[1]
    elif op[0] == "xor":
        node[k] ^= op[1]
    elif op[0] == "neg":
        node[k] = -node[k]
    elif op[0] == "neg_scale":
        node[k] = [-op[1] * t for t in node[k]]
    elif op[0] == "cycle":
        node[k] = (node[k] + 1) % op[1]
    elif op[0] == "swap":
        node[k][op[1]], node[k][op[2]] = node[k][op[2]], node[k][op[1]]
    return node[k] != old


STATE = {}


def load_module(source):
    space = {"__name__": "perturbed", "__file__": str(TARGET)}
    exec(compile(source, CODE_NAME, "exec"), space)
    return space


def start():
    """Load the inputs and the baseline once per process."""
    if not STATE:
        src = TARGET.read_text()
        mod = load_module(src)
        cert, docs = mod["load"]()
        STATE.update(src=src, mod=mod, cert=cert, docs=docs)
    return STATE


def functions(source):
    """Line ranges (first, last, name) of all top level functions and methods."""
    out = []
    for node in ast.parse(source).body:
        for sub in ([node] if isinstance(node, ast.FunctionDef) else
                    node.body if isinstance(node, ast.ClassDef) else []):
            if isinstance(sub, ast.FunctionDef):
                first = min([sub.lineno] + [d.lineno for d in sub.decorator_list])
                out.append((first, sub.end_lineno, "%s:%d" % (sub.name, first)))
    return out


def enclosing(ranges, line):
    return next((name for a, b, name in ranges if a <= line <= b), None)


def baseline():
    """Unperturbed run that also records which functions each check executes.

    Every check starts with empty caches, so nothing is hidden by reuse."""
    s = start()
    ranges = functions(s["src"])
    mon, tool = sys.monitoring, 3
    seen = set()

    def hook(code, offset):
        if code.co_filename == CODE_NAME:
            seen.add(code.co_firstlineno)
        return mon.DISABLE
    res = s["mod"]["run"](s["cert"], s["docs"])
    res["used"] = used = {}
    if res["status"] != "PASS":
        return res  # nothing to trace: later checks were never reached
    mon.use_tool_id(tool, "dependency trace")
    mon.register_callback(tool, mon.events.PY_START, hook)
    mon.set_events(tool, mon.events.PY_START)
    for name in res["checks"]:
        seen.clear()
        mon.restart_events()
        load_module(s["src"])["run"](s["cert"], s["docs"], {name}, res["facts"])
        used[name] = {enclosing(ranges, n) for n in seen} - {None}
    mon.set_events(tool, 0)
    mon.free_tool_id(tool)
    # the statements and the ledger are compared with the facts of all other checks
    every = set().union(*used.values())
    used["theorem_statements"] |= every
    used["documents"] |= every
    return res


def safe_baseline():
    """Baseline run; inputs that cannot be loaded are reported like a failure."""
    try:
        return baseline()
    except (OSError, ValueError, SyntaxError, KeyError) as exc:
        return {"status": "ERROR", "first_failure": "load", "checks": {},
                "detail": "inputs cannot be loaded (%s)" % type(exc).__name__}


def affected(source, old, used):
    """Checks to run after a change of `old`; None means all of them."""
    at = source.index(old)
    lines = range(source.count("\n", 0, at) + 1, source.count("\n", 0, at + len(old)) + 2)
    names = {enclosing(functions(source), n) for n in lines}
    if None in names:
        return None
    return {chk for chk, fns in used.items() if fns & names}


def judge(job):
    (kind, chk, name, spec), only, facts = job
    s = start()
    if kind == "data":
        cert = copy.deepcopy(s["cert"])
        if not apply_op(cert, *spec):
            return "BAD_ANCHOR", "", ""
        res = s["mod"]["run"](cert, s["docs"], only, facts)
    elif kind == "source":
        old, new = spec
        if s["src"].count(old) != 1 or old == new:
            return "BAD_ANCHOR", "", str(s["src"].count(old))
        res = load_module(s["src"].replace(old, new))["run"](s["cert"], s["docs"], only, facts)
    else:
        doc, old, new = spec
        docs = dict(s["docs"])
        if old not in docs[doc] or old == new:
            return "BAD_ANCHOR", "", ""
        docs[doc] = docs[doc].replace(old, new, 1)
        res = s["mod"]["run"](s["cert"], docs, TEXT_CHECKS, facts)
    if res["status"] == "PASS":
        return "SURVIVED", "", ""
    if res["status"] == "ERROR":
        return "EXCEPTION", res["first_failure"], res["detail"]
    if res["first_failure"] != chk:
        return "MISATTRIBUTED", res["first_failure"], res["detail"]
    return "REJECTED", res["first_failure"], res["detail"]


def judge_reseal(job):
    """Apply one case to a copy of the bundle on disk and try to seal it afresh."""
    (chk, name, old, new), only, facts = job
    row = {"assigned": chk, "file": name, "old": old, "new": new, "first_failure": "", "exit": None,
           "seals_untouched": None}
    source = TARGET.parent.joinpath(name).read_text()
    if old not in source or old == new:
        return dict(row, verdict="BAD_ANCHOR")
    # If the fresh verifier accepts the change the case has survived already.  The
    # runner is started only otherwise, so it stops at its first stage.
    kind = "source" if name == TARGET.name else "text"
    spec = (old, new) if kind == "source" else (name, old, new)
    verdict, first, _ = judge(((kind, chk, "", spec), only, facts))
    if verdict != "REJECTED":
        return dict(row, verdict=verdict, first_failure=first)
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        for f in (TARGET.name, Path(__file__).name, RUNNER, CERT, MAN, REP):
            base.joinpath(f).write_bytes(TARGET.parent.joinpath(f).read_bytes())
        base.joinpath(name).write_text(source.replace(old, new, 1))
        seals = {RECEIPT: b"previous receipt\n", SUMS: b"previous checksums\n"}
        for f, data in seals.items():
            base.joinpath(f).write_bytes(data)
        before = sorted(q.name for q in base.iterdir())
        run = subprocess.run([sys.executable, "-I", "-B", str(base.joinpath(RUNNER)), "--write",
                              "--jobs", "1"], capture_output=True, timeout=600)
        kept = all(base.joinpath(f).read_bytes() == data for f, data in seals.items())
        after = sorted(q.name for q in base.iterdir())
        try:
            first = json.loads(base.joinpath(FAILURE).read_text())["verifier"]["first_failure"]
        except (OSError, ValueError, KeyError, TypeError):
            first = "no diagnostics"
    kept = kept and after == sorted(before + [FAILURE])
    ok = run.returncode == 1 and not run.stderr and kept and first == chk
    return dict(row, verdict="REJECTED" if ok else "SURVIVED", first_failure=first,
                exit=run.returncode, seals_untouched=kept)


def pooled(fn, work, jobs):
    if jobs == 1:
        return [fn(w) for w in work]
    with ProcessPoolExecutor(max_workers=jobs) as pool:
        return list(pool.map(fn, work, chunksize=1 if fn is judge_reseal else 4))


def reseal_report(base, jobs, js):
    work = []
    for case in RESEAL:
        weak = case[1] == TARGET.name and case[2] in start()["src"]
        only = affected(start()["src"], case[2], base["used"]) if weak else TEXT_CHECKS
        work.append((case, only, base["facts"]))
    rows = pooled(judge_reseal, work, jobs)
    good = sum(r["verdict"] == "REJECTED" for r in rows)
    ok = good == len(rows) == EXPECTED_RESEAL
    if js:
        sys.stdout.write(json.dumps({"status": "PASS" if ok else "FAIL", "cases": len(rows),
                                     "expected_cases": EXPECTED_RESEAL, "rejected": good,
                                     "results": rows}, sort_keys=True, indent=1) + "\n")
        return 0 if ok else 1
    for r in rows:
        sys.stdout.write("%-10s %-20s %s: %s -> %s\n" % (r["verdict"], r["first_failure"], r["file"],
                                                        r["old"], r["new"]))
    sys.stdout.write("RESULT %s: %d of %d fresh writes refused, %d expected\n" % (
        "PASS" if ok else "FAIL", good, len(rows), EXPECTED_RESEAL))
    return 0 if ok else 1


def parse(argv):
    js, jobs, reseal, i = False, 1, False, 0
    while i < len(argv):
        if argv[i] == "--json" and not js:
            js = True
        elif argv[i] == "--reseal" and not reseal:
            reseal = True
        elif argv[i] == "--jobs" and i + 1 < len(argv) and argv[i + 1] in map(str, range(1, 65)):
            jobs = int(argv[i + 1])
            i += 1
        else:
            return None
        i += 1
    return js, jobs, reseal


def main(argv):
    opts = parse(argv)
    if opts is None:
        sys.stdout.write("usage: mutate_spin3_homology.py [--json] [--jobs N] [--reseal]\n")
        return 2
    js, jobs, reseal = opts
    base = safe_baseline()
    if base["status"] != "PASS":
        report = {"status": "BASELINE_FAIL", "baseline_status": base["status"],
                  "first_failure": base["first_failure"], "detail": base["detail"],
                  "checks_passed": sorted(base["checks"]), "perturbations": 0}
        if js:
            sys.stdout.write(json.dumps(report, sort_keys=True, indent=1) + "\n")
        else:
            sys.stdout.write("RESULT BASELINE_FAIL: %s: %s (%d checks passed before)\n" % (
                base["first_failure"], base["detail"], len(base["checks"])))
        return 1
    if reseal:
        return reseal_report(base, jobs, js)
    items = inventory()
    work = []
    for it in items:
        if it[0] == "data":
            only = {n for n, d in base["deps"].items() if it[3][0] in d}
        elif it[0] == "source" and it[3][0] in start()["src"]:
            only = affected(start()["src"], it[3][0], base["used"])
        else:
            only = TEXT_CHECKS
        work.append((it, only, base["facts"]))
    got = pooled(judge, work, jobs)
    tally = {k: 0 for k in ("REJECTED", "SURVIVED", "MISATTRIBUTED", "EXCEPTION", "BAD_ANCHOR")}
    kinds, covered, results = {}, set(), []
    for (kind, chk, name, _), (verdict, first, detail) in zip(items, got):
        tally[verdict] += 1
        kinds[kind] = kinds.get(kind, 0) + 1
        covered.add(chk)
        results.append({"kind": kind, "assigned": chk, "name": name, "verdict": verdict,
                        "first_failure": first, "detail": detail})
    missing = sorted({n for n, _ in start()["mod"]["CHECKS"]} - covered)
    ok = tally["REJECTED"] == len(items) and not missing and kinds == EXPECTED
    summary = {"status": "PASS" if ok else "FAIL", "perturbations": len(items), "kinds": kinds,
               "expected_kinds": EXPECTED,
               "tally": tally, "checks_without_perturbation": missing}
    if js:
        summary["results"] = results
        sys.stdout.write(json.dumps(summary, sort_keys=True, indent=1) + "\n")
        return 0 if ok else 1
    for r in results:
        sys.stdout.write("%-13s %-22s %-6s %s%s\n" % (
            r["verdict"], r["assigned"], r["kind"], r["name"],
            "" if r["verdict"] == "REJECTED" else "  [%s: %s]" % (r["first_failure"], r["detail"])))
    sys.stdout.write("RESULT %s: %d perturbations, %s; checks without perturbation: %s\n" % (
        summary["status"], len(items), ", ".join("%s %d" % kv for kv in tally.items()),
        ", ".join(missing) or "none"))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
