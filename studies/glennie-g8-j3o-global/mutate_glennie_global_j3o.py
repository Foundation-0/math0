#!/usr/bin/env python3
"""mutate_glennie_global_j3o.py -- mutation gate for verify_glennie_global_j3o.py.

Every mutant edits how something is COMPUTED (kind "math") or how completeness is ENFORCED
(kind "guard").  Formulas, inputs, algorithms and guards are edited; expected constants, ranks,
inertias, eigenvalues and tolerances are not, since such edits only test sensitivity.  Each runs the complete verifier in the
same interpreter mode as this script.  Strict kill criterion, all of:
  exit code 1; empty stderr; exactly one FAIL line, and it is the last line of stdout;
  the failing ID is the one declared here for this mutant; no SUMMARY line.
Anything else is reported as survived (exit code 0), misattributed, crashed or invalid
(an edit pattern not found exactly once, or a mutant that does not compile), and fails the gate.
Options: --json FILE, --workers N.
"""
import json
import os
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
TARGET = os.path.join(HERE, "verify_glennie_global_j3o.py")
EXPECTED_MUTANTS = 101
EXPECTED_VERIFIER_SUMMARY = "SUMMARY 102/102 checks passed, 0 failed"
# (name, kind, ((old, new), ...), ID of the check that must fail)
M = [
    ("oct.cayley_dickson_sign", "math", (("return -s * cj(j - h), k", "return s * cj(j - h), k"),),
     "S1.octonion_table_equals_independent_Fano_table"),
    ("oct.missing_conjugation", "math", (("return s * cj(j), k + h", "return s, k + h"),),
     "S1.octonion_table_equals_independent_Fano_table"),
    ("oct.swapped_factor_order", "math", (("s, k = cd(h, j - h, i)\n", "s, k = cd(h, i, j - h)\n"),),
     "S1.octonion_table_equals_independent_Fano_table"),
    ("oct.conjugation_trivial", "math", (("return [x[0]] + [-t for t in x[1:]]", "return [x[0]] + [t for t in x[1:]]"),),
     "S1.linearised_norm_laws_symbolic"),
    ("oracle.fano_line_reversed", "math", (("(1, 7, 6), (2, 5, 7)", "(1, 6, 7), (2, 5, 7)"),),
     "S1.octonion_table_equals_independent_Fano_table"),
    ("oracle.triple_product_term_sign", "math", (("(-2, mat_jordan(mat_jordan(X, Z), Y))", "(2, mat_jordan(mat_jordan(X, Z), Y))"),),
     "S1.G8_all_27_coordinates_agree_with_independent_oracle_off_slice"),
    ("jordan.triality_conjugation_dropped", "math", (("s = s * cj(k)\n", "s = s * 1\n"),),
     "S1.Jordan_table_equals_octonion_matrix_product"),
    ("jordan.wrong_peirce_adjacency", "math", (("ADJ = {1: (1, 2), 2: (2, 0)", "ADJ = {1: (1, 2), 2: (2, 1)"),),
     "S1.Jordan_table_equals_octonion_matrix_product"),
    ("jordan.norm_coefficient", "math", (("put(u, u, d, 2)", "put(u, u, d, 1)"),),
     "S1.Jordan_table_equals_octonion_matrix_product"),
    ("jordan.trace_metric", "math", (("METRIC = [1] * 3 + [2] * 24", "METRIC = [1] * 3 + [1] * 24"),),
     "S1.trace_form_associative_<XoY,Z>=<X,YoZ>"),
    ("jordan.symbolic_product_table_weight", "math", (("                    v = v * c\n", "                    v = v * abs(c)\n"),),
     "S4.MASTER_IDENTITY_Q=-2V(c)Im(x1x2x3)[z1(z2z3)]_e1"),
    ("U.sign_of_square_term", "math", (("P(P(x, x), y), -1)", "P(P(x, x), y), 1)"),),
     "S1.Q_agrees_with_independent_oracle_off_slice"),
    ("U.leading_coefficient", "math", (("scal(2, P(x, P(x, y)))", "scal(3, P(x, P(x, y)))"),),
     "S1.Q_agrees_with_independent_oracle_off_slice"),
    ("Q.commutator_to_anticommutator", "math", (("return ip(c, add(U4(b, U4(a, w)), U4(a, U4(b, w)), -1))", "return ip(c, add(U4(b, U4(a, w)), U4(a, U4(b, w)), 1))"),),
     "S1.Q_agrees_with_independent_oracle_off_slice"),
    ("Q.adjoint_order_swapped", "math", (("add(U4(a, U4(b, c)), U4(b, U4(a, c)), -1)", "add(U4(b, U4(a, c)), U4(a, U4(b, c)), -1)"),),
     "S1.Q_agrees_with_independent_oracle_off_slice"),
    ("G8.H8_antisymmetrisation", "math", (("H8_128(B, A, C), -1)", "H8_128(B, A, C), 1)"),),
     "S1.G8_all_27_coordinates_agree_with_independent_oracle_off_slice"),
    ("G8.triple_product_sign", "math", (("P(P(X, Z), Y), -1)", "P(P(X, Z), Y), 1)"),),
     "S1.G8_all_27_coordinates_agree_with_independent_oracle_off_slice"),
    ("G8.H8_coefficient", "math", (("scal(2, triple2(", "scal(1, triple2("),),
     "S1.G8_all_27_coordinates_agree_with_independent_oracle_off_slice"),
    ("G8.projected_to_diagonal", "math", (("return add(H8_128(A, B, C), H8_128(B, A, C), -1)", "return add(H8_128(A, B, C), H8_128(B, A, C), -1)[:3] + [0] * 24"),),
     "S1.G8_all_27_coordinates_agree_with_independent_oracle_off_slice"),
    ("G8.one_offdiagonal_coordinate_lost", "math", (("return add(H8_128(A, B, C), H8_128(B, A, C), -1)", "return add(H8_128(A, B, C), H8_128(B, A, C), -1)[:26] + [0]"),),
     "S1.G8_all_27_coordinates_agree_with_independent_oracle_off_slice"),
    ("f4.commutator_sign", "math", (("P(y, P(x, E(k))), -1)", "P(y, P(x, E(k))), 1)"),),
     "S3.fixer_of_both_unit_slot_vectors_has_dim_14"),
    ("f4.duplicate_peirce_block", "math", (("((0, 3), (1, 1), (2, 2))", "((0, 3), (1, 1), (1, 1))"),),
     "S2.dim_span_D_1..D_52_is_52"),
    ("f4.so8_block_wrong_slot", "math", (("D_op(E(3 + i), E(3 + j))", "D_op(E(3 + i), E(11 + j))"),),
     "S3.fixer_of_both_unit_slot_vectors_has_dim_14"),
    ("f4.leibniz_equation_sign", "math", (("row.get(27 * i + a, 0) - PB[a][j][k]", "row.get(27 * i + a, 0) + PB[a][j][k]"),),
     "S2.derivation_equations_hold_for_all_52_D_k"),
    ("triality.slot_s_plus_2_not_conjugated", "math", (("omul(omul(ub, slot(x, r)), ub)", "omul(omul(u, slot(x, r)), u)"),),
     "S3.phi_u_is_automorphism_for_all_|u|=1"),
    ("triality.slot_s_plus_1_wrong_side", "math", (("t: omul(slot(x, t), u)", "t: omul(u, slot(x, t))"),),
     "S3.phi_u_is_automorphism_for_all_|u|=1"),
    ("triality.slot_roles_exchanged", "math", (("s % 3 + 1, (s + 1) % 3 + 1", "(s + 1) % 3 + 1, s % 3 + 1"),),
     "S3.phi_u_is_automorphism_for_all_|u|=1"),
    ("rotation.right_factor_not_transposed", "math", (("f = R[i][k] * R[j][l]", "f = R[i][k] * R[l][j]"),),
     "S3.real_plane_rotation_is_automorphism"),
    ("step1.wrong_eigenvector", "math", (("v = (rho, lam - C[i])", "v = (rho, lam - C[j])"),),
     "S3.step1_jacobi_executed_all_slots_incl_equal_diagonal"),
    ("step1.phase_not_removed", "math", (("return lambda y: conj_real(R, tri(u, s, y))", "return lambda y: conj_real(R, y)"),),
     "S3.step1_jacobi_executed_all_slots_incl_equal_diagonal"),
    ("step2.symbolic_order_of_a_and_b", "math", (("y = tri(a, 2, tri(b, 2, E(OFF[1])))", "y = tri(a, 2, tri(b, 1, E(OFF[1])))"),),
     "S3.step2b_real_x1_is_fixed"),
    ("step2a.conjugate_dropped", "math", (("u = scal(qinv(r), oconj(x1))", "u = scal(qinv(r), x1)"),),
     "S3.step2_normal_form_reached"),
    ("step2a.negative_real_x1_ignored", "math", (("if not is_zero(x1): ", "if not is_zero(x1[1:]): "),),
     "S3.step2_normal_form_reached"),
    ("step2b.sign_of_a", "math", (("a = scal(-1, omul(b, w))", "a = omul(b, w)"),),
     "S3.step2_normal_form_reached"),
    ("step2b.order_of_the_two_factors", "math", (("lambda x: tri(a, 2, tri(b, 2, x))", "lambda x: tri(b, 2, tri(a, 2, x))"),),
     "S3.step2_normal_form_reached"),
    ("step2b.wrong_slot_role", "math", (("lambda x: tri(a, 2, tri(b, 2, x))", "lambda x: tri(a, 1, tri(b, 1, x))"),),
     "S3.step2_normal_form_reached"),
    ("step2b.b_not_orthogonal", "math", (("b[i], b[j], b[k], b[l] = -y[j] * f", "b[i], b[j], b[k], b[l] = y[j] * f"),),
     "S3.step2_normal_form_reached"),
    ("step2b.skipped_when_x1_vanishes", "math", (("if not is_zero(x2): ", "if not (is_zero(x2) or is_zero(x1)): "),),
     "S3.step2_normal_form_reached"),
    ("step2c.inverse_forgotten", "math", (("g = transpose(from_triple(p, *basic_triple(p)))", "g = from_triple(p, *basic_triple(p))"),),
     "S3.step2_normal_form_reached"),
    ("step2c.skipped_when_x1_x2_vanish", "math", (("if not is_zero(m): ", "if not (is_zero(m) or is_zero(x1 + x2)): "),),
     "S3.step2_normal_form_reached"),
    ("step2c.negative_e1_ignored", "math", (("if not is_zero(m): ", "if not is_zero(m[2:]): "),),
     "S3.step2_normal_form_reached"),
    ("step2c.second_mirror_omitted", "math", (("return q, mirror(add(s, t, -1), w)", "return q, w"),),
     "S3.step2c_every_imaginary_unit_moves_to_e1_by_Aut(O)"),
    ("step2c.e7_image_wrong_order", "math", (("omul(q, r), omul(s, r)]", "omul(q, r), omul(r, s)]"),),
     "S3.step2c_every_imaginary_unit_moves_to_e1_by_Aut(O)"),
    ("G2.fixer_of_one_slot_only", "math", (("act(D, e1) + act(D, e2) for D", "act(D, e1) + act(D, e1) for D"),),
     "S3.fixer_of_both_unit_slot_vectors_has_dim_14"),
    ("identity.vandermonde", "math", (("V = (C[0] - C[1]) * (C[1] - C[2]) * (C[0] - C[2])\n    xs", "V = (C[0] - C[1]) * (C[1] - C[2]) * (C[0] + C[2])\n    xs"),),
     "S4.MASTER_IDENTITY_Q=-2V(c)Im(x1x2x3)[z1(z2z3)]_e1"),
    ("identity.C3_complex_structure", "math", (("(t[6], -t[7])) for t in z]", "(t[6], t[7])) for t in z]"),),
     "S4.[z1(z2z3)]_e1=-Im_det_M"),
    ("identity.im_det_permutation_sign", "math", (("((0, 2, 1), -1), ((2, 1, 0), -1)", "((0, 2, 1), -1), ((2, 1, 0), 1)"),),
     "S4.[z1(z2z3)]_e1=-Im_det_M"),
    ("identity.det_commutator", "math", (("t1[1] + t2[1]", "t1[1] - t2[1]"),),
     "S4.det[A,C]=2i_V(c)_Im(x1x2x3)"),
    ("identity.transverse_part_of_wrong_argument", "math", (("zs = [[0, 0] + slot(B, s)[2:]", "zs = [[0, 0] + slot(A, s)[2:]"),),
     "S4.MASTER_IDENTITY_Q=-2V(c)Im(x1x2x3)[z1(z2z3)]_e1"),
    ("mechanism.real_part_instead_of_imaginary_part", "math", (("im = im + cm(cm(rows[0][i], rows[1][j]), rows[2][k])[1] * s", "im = im + cm(cm(rows[0][i], rows[1][j]), rows[2][k])[0] * s"),),
     "S4.[z1(z2z3)]_e1=-Im_det_M"),
    ("bound.spectral_discriminant", "math", (("F(3, 4) * t3 * t3", "F(1, 4) * t3 * t3"),),
     "S9.frame_bound_is_attained_for_non_spin1_spectra"),
    ("bound.chain_loses_a_transverse_coordinate", "math", (("dot(slot(B, k)[2:], slot(B, k)[2:])", "dot(slot(B, k)[2:7], slot(B, k)[2:7])"),),
     "S5.bound_chain_Q^2<=(4/27)^2_link_by_link"),
    ("frame.vandermonde_factor", "math", (("VV = VV * (a - b) * (b - c) * (a - c)", "VV = VV * (a - b) * (b - c) * (a + c)"),),
     "S5.frame_factorisation_Q=Phi*V(a)V(b)V(c)_symbolic"),
    ("witness.A_entry", "math", (("oct_(e1=r6 * F(1, 3))", "oct_(e1=r6 * F(1, 6))"),),
     "S6.Q(A*,B*,C*)=4/27_exactly"),
    ("witness.C_direction", "math", (("C = elem([0] * 3, oct_(e4=r6", "C = elem([0] * 3, oct_(e3=r6"),),
     "S6.Q(A*,B*,C*)=4/27_exactly"),
    ("witness.scaled_C", "math", (("oct_(e4=2)", "oct_(e4=3)"),),
     "S6.rescaled_witness_lies_in_Z[sqrt2]"),
    ("canonical.degenerate_third_direction", "math", (("elem([0] * 3, OCT_E[2], OCT_E[4], OCT_E[7])", "elem([0] * 3, OCT_E[2], OCT_E[4], OCT_E[6])"),),
     "S6.canonical_slice_maximisers_signed_values"),
    ("field.sqrt6_structure", "math", (("SCALE = (1, 2, 3, 6)", "SCALE = (1, 2, 3, 5)"),),
     "S6.Q(A*,B*,C*)=4/27_exactly"),
    ("field.sqrt2_square", "math", (("self.a * o.a + 2 * self.b * o.b", "self.a * o.a + 3 * self.b * o.b"),),
     "GUARD.elimination_stalled"),
    ("field.sign_rule", "math", (("return sa if d > 0 else sb", "return sb if d > 0 else sa"),),
     "S9.exact_field_laws_and_signs_in_Q(sqrt2)"),
    ("su3.conjugate_transpose_without_conjugation", "math", (("cbar(X[j][i]) for j", "X[j][i] for j"),),
     "S8.SU(3)_moves_any_optimal_B_to_any_other_of_equal_sign"),
    ("su3.determinant_ignores_odd_permutations", "math", (("zip(PERMS, (1, 1, 1, -1, -1, -1), strict=True):\n        m", "zip(PERMS, (1, 1, 1, 0, 0, 0), strict=True):\n        m"),),
     "S8.hadamard_|z1|^2|z2|^2|z3|^2-|det|^2=sum_of_squares"),
    ("su3.inverse_coordinates_sign", "math", (("z[2][0], -z[2][1]]", "z[2][0], z[2][1]]"),),
     "S8.left_multiplication_by_C_is_complex_scalar_multiplication"),
    ("equality.minor_index", "math", (("w = [minor(1, 2), minor(2, 0), minor(0, 1)]", "w = [minor(1, 2), minor(0, 2), minor(0, 1)]"),),
     "S8.hadamard_|z1|^2|z2|^2|z3|^2-|det|^2=sum_of_squares"),
    ("equality.generation_from_A_and_C_only", "math", (("generated(canonical(s), P, rank_q, 27) == 27", "generated(canonical(s)[::2], P, rank_q, 27) == 27"),),
     "S8.canonical_triples_generate_J3O"),
    ("equality.enumeration_drops_orthogonality", "math", (("dot(r, p) == 0 and dot(r, q) == 0 and dot(r, s) == 0", "dot(r, p) == 0 and dot(r, q) == 0"),),
     "S8.finite_subgroup_enumeration_stabiliser_order_1"),
    ("equality.stabiliser_ignores_B", "math", (("if [g[2], g[4], g[7]] ==", "if [g[2], OCT_E[4], OCT_E[7]] =="),),
     "S8.finite_subgroup_enumeration_stabiliser_order_1"),
    ("variation.gradient_term", "math", (("g = add(g, P(P(c, z), w), 2)", "g = add(g, P(P(c, z), w), 1)"),),
     "S7.gradient_formula_at_a_non_stationary_point"),
    ("variation.second_order_curve_term", "math", (("R2.lift(ip(g0[s], sec)) * F(1, 2)", "R2.lift(ip(g0[s], sec)) * F(1, 1)"),),
     "S7.hessian_form_equals_second_order_Taylor_coefficient"),
    ("variation.taylor_product", "math", (("a[0] * b[2] + a[1] * b[1] + a[2] * b[0]", "a[0] * b[2] + a[2] * b[0]"),),
     "S7.hessian_form_equals_second_order_Taylor_coefficient"),
    ("hessian.metric_scaling", "math", (("SC = (3, 2, 6)", "SC = (3, 2, 5)"),),
     "S7.exact_hessian_spectrum"),
    ("hessian.diagonal_action", "math", (("co[0][k] + co[1][k] + co[2][k]", "co[0][k] + co[1][k] + co[1][k]"),),
     "S7.diagonal_f4_orbit_dim_52"),
    ("hessian.pivot_sign", "math", (("neg + (s < 0)", "neg + (s > 0)"),),
     "S7.hessian_inertia_(0,20,52)"),
    ("guard.section_omitted", "guard", (("LCG(68))),\n            (\"definition\", s4_definition))", "LCG(68))))"),),
     "GUARD.manifest_incomplete"),
    ("guard.all_sections_omitted", "guard", (("for name, run in sections():", "for name, run in ():"),),
     "GUARD.manifest_incomplete"),
    ("guard.section_and_manifest_entry_both_removed", "guard", (("LCG(68))),\n            (\"definition\", s4_definition))", "LCG(68))))"), ("    (\"definition\", (\n        \"S4.Q_direct_equals_adjoint_form_symbolic\",\n        \"S4.<G8(A,B,C),C>=3Q_symbolic_on_slice\",\n    )),\n", ""),),
     "GUARD.manifest_incomplete"),
    ("guard.section_results_counted_twice", "guard", (("        run()\n        done", "        run()\n        RESULTS.extend(RESULTS[start:])\n        done"),),
     "GUARD.section_incomplete"),
    ("guard.section_run_twice", "guard", (("        run()\n        done", "        run()\n        run()\n        done"),),
     "GUARD.unexpected_check_id"),
    ("guard.sections_reordered", "guard", (("(\"identity\", lambda: (s4_identity(), s4_mechanism())),\n            (\"witness\", s6_witness),", "(\"witness\", s6_witness),\n            (\"identity\", lambda: (s4_identity(), s4_mechanism())),"),),
     "GUARD.unexpected_check_id"),
    ("guard.single_check_silently_dropped", "guard", (("CHECK(\"S8.Lie_stabiliser_of_(C,A)_has_dim_8\"", "(lambda *a: None)(\"S8.Lie_stabiliser_of_(C,A)_has_dim_8\""),),
     "GUARD.unexpected_check_id"),
    ("guard.last_check_of_a_section_dropped", "guard", (("CHECK(\"S6.canonical_slice_maximisers_signed_values\"", "(lambda *a: None)(\"S6.canonical_slice_maximisers_signed_values\""),),
     "GUARD.section_incomplete"),
    ("guard.manifest_entry_removed", "guard", (("        \"S5.projection_|z|<=|x|\",\n", ""),),
     "GUARD.unexpected_check_id"),
    ("guard.gate_accepts_truthy_values", "guard", (("    if cond is not True:\n        return name", "    if not cond:\n        return name"),),
     "S0.check_gate_refuses_non_True_and_unlisted_IDs"),
    ("guard.gate_accepts_any_ID", "guard", (("if position >= len(want) or want[position] != name:", "if position >= len(want):"),),
     "S0.check_gate_refuses_non_True_and_unlisted_IDs"),
    ("guard.counted_loop_ignores_count", "guard", (("    return seen == n\n", "    return True\n"),),
     "S0.counted_loops_reject_vacuity"),
    ("guard.counted_loop_accepts_nonzero_count", "guard", (("    return seen == n\n", "    return seen > 0\n"),),
     "S0.counted_loops_reject_vacuity"),
    ("guard.completeness_ignores_order", "guard", (("if list(got) != want:", "if set(got) != set(want):"),),
     "S0.completeness_guard_rejects_tampering"),
    ("guard.completeness_accepts_empty_suite", "guard", (("if count <= 0 or len(want) != count:", "if len(want) != count:"),),
     "S0.completeness_guard_rejects_tampering"),
    ("guard.completeness_accepts_repeated_ID", "guard", (("if len(set(want)) != len(want):", "if len(want) < 0:"),),
     "S0.completeness_guard_rejects_tampering"),
    ("guard.all_random_test_points_removed", "guard", (("for _ in range(40):\n        t, q = [], []", "for _ in range(0):\n        t, q = [], []"),),
     "S9.universal_bound_on_dense_J3O_triples"),
    ("guard.fewer_test_points", "guard", (("    def frames():\n        for _ in range(3):", "    def frames():\n        for _ in range(2):"),),
     "S5.frame_factorisation_Q=Phi*V(a)V(b)V(c)_symbolic"),
    ("guard.degenerate_masks_removed", "guard", (("masks = [(a, b, c) for a in (0, 1) for b in (0, 1) for c in (0, 1)]", "masks = [(1, 1, 1)]"),),
     "S3.step2_normal_form_reached"),
    ("guard.bare_assert_inserted", "guard", (("RESULTS = []\n", "RESULTS = []\nassert RESULTS == []\n"),),
     "S0.no_bare_asserts"),
    ("guard.inexact_literal_inserted", "guard", (("RESULTS = []\n", "RESULTS = []\nHALF = 0.5\n"),),
     "S0.only_int_str_bool_none_literals"),
    ("guard.true_division_inserted", "guard", (("RESULTS = []\n", "RESULTS = []\nHALF = 1 / 2\n"),),
     "S0.no_true_division"),
    ("guard.unlisted_import_inserted", "guard", (("import json\n", "import json\nimport random\n"),),
     "S0.stdlib_imports_only"),
    ("guard.b1_mask_labels_collapsed", "guard",
     (("masks = [(a, b, c) for a in (0, 1) for b in (0, 1) for c in (0, 1)]",
       "masks = [(a, b, b) for a in (0, 1) for b in (0, 1) for c in (0, 1)]"),),
     "S3.step2_normal_form_reached"),
    ("guard.b1_generated_mask_mismatch", "guard",
     (("generic_A(rng, m)", "generic_A(rng, (m[0], m[1], m[1]))"),),
     "S3.step2_normal_form_reached"),
    ("guard.b2_single_determinant_phase", "guard",
     (("        for n in range(12):\n            eps = (1, -1)[n % 2]\n            N1, N2 = random_unitary(rng, (0, eps)), random_unitary(rng, (0, eps))",
       "        for n in range(12):\n            eps = (1, 1)[n % 2]\n            N1, N2 = random_unitary(rng, (0, eps)), random_unitary(rng, (0, eps))"),),
     "S8.SU(3)_moves_any_optimal_B_to_any_other_of_equal_sign"),
    ("guard.b2_three_spectral_orders_only", "guard",
     (("perm_matrix(PERMS[n % 6])", "perm_matrix(PERMS[n % 3])"),),
     "S8.scrambled_maximisers_reduce_to_the_canonical_triple"),
    ("guard.b2_single_witness_sign", "guard",
     (("        for n in range(12):\n            eps = (1, -1)[n % 2]\n            A0, B0, C0 = canonical(eps)\n            got = scramble(n, eps)",
       "        for n in range(12):\n            eps = (1, 1)[n % 2]\n            A0, B0, C0 = canonical(eps)\n            got = scramble(n, eps)"),),
     "S8.scrambled_maximisers_reduce_to_the_canonical_triple"),
]


def child_flags():
    fl = ["-I", "-B"]
    if sys.flags.optimize:
        fl.append("-O")
    for w in sys.warnoptions:
        fl += ["-W", w]
    return fl


def run(path):
    try:
        p = subprocess.run([sys.executable] + child_flags() + [path], capture_output=True, text=True, timeout=120)
    except subprocess.TimeoutExpired:
        return -1, "timeout", []
    return p.returncode, p.stderr, p.stdout.splitlines()


def build(src, edits):
    for old, new in edits:
        if old == new or src.count(old) != 1:
            return None, "pattern count %d" % src.count(old)
        src = src.replace(old, new)
    try:
        compile(src, "mutant", "exec")
    except SyntaxError:
        return None, "syntax"
    return src, ""


def classify(rc, err, lines, want):
    fails = [ln[5:].split("  -- ")[0] for ln in lines if ln.startswith("FAIL ")]
    if rc == 0:
        return "survived", ""
    if rc != 1 or err or len(fails) != 1 or not lines[-1].startswith("FAIL ") or any(ln.startswith("SUMMARY") for ln in lines):
        return "crashed", "rc=%s %s" % (rc, err.strip().splitlines()[-1] if err.strip() else "")
    return ("killed" if fails[0] == want else "misattributed"), fails[0]


def main(argv):
    opt = dict(zip(argv[::2], argv[1::2]))
    if len(argv) % 2 or not set(opt) <= {"--json", "--workers"}:
        print("FAIL unknown arguments")
        return 1
    with open(TARGET, encoding="utf-8") as fh:
        src = fh.read()
    workers = int(opt.get("--workers", str(max(1, (os.cpu_count() or 2) - 2))))
    with tempfile.TemporaryDirectory() as tmp:
        def one(item):
            n, (name, kind, edits, want) = item
            mut, why = build(src, edits)
            if mut is None:
                return name, kind, "invalid", why
            path = os.path.join(tmp, "mutant_%03d.py" % n)
            with open(path, "w", encoding="utf-8") as out:
                out.write(mut)
            return (name, kind) + classify(*run(path), want)
        with ThreadPoolExecutor(workers) as ex:
            base = ex.submit(run, TARGET)
            rows = list(ex.map(one, enumerate(M)))
            rc, err, lines = base.result()
    base_ok = rc == 0 and not err and bool(lines) and lines[-1] == EXPECTED_VERIFIER_SUMMARY
    states = ("killed", "survived", "misattributed", "crashed", "invalid")
    cnt = {k: sum(r[2] == k for r in rows) for k in states}
    kinds = {k: sum(r[1] == k for r in rows) for k in ("math", "guard")}
    distinct = len({r[0] for r in rows}) == len({m[2] for m in M}) == len(rows) == EXPECTED_MUTANTS
    print("BASELINE unmutated verifier passes: %s" % base_ok)
    print("MUTANTS %d distinct, as expected: %s (%d math, %d guard)" % (len(rows), distinct, kinds["math"], kinds["guard"]))
    for name, _, st, info in rows:
        print("%-13s %-44s %s" % (st.upper(), name, info))
    print("KILLING CHECKS %d distinct" % len({r[3] for r in rows if r[2] == "killed"}))
    print("SUMMARY %d mutants: %s" % (len(rows), ", ".join("%d %s" % (v, k) for k, v in cnt.items())))
    ok = base_ok and distinct and cnt["killed"] == len(rows)
    if "--json" in opt:
        with open(opt["--json"], "w", encoding="utf-8") as fh:
            json.dump({"baseline_passes": base_ok, "n_mutants": len(rows), "kinds": kinds, "counts": cnt, "all_killed": ok,
                       "mutants": [{"name": a, "kind": k, "status": b, "failing_check": c} for a, k, b, c in rows]}, fh, indent=1)
            fh.write("\n")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
