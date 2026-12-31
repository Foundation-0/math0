#!/usr/bin/env python3
"""mutate_j3o_g9_mubs.py -- mutation gate for verify_j3o_g9_mubs.py.

Each mutant is ONE textual edit of the verifier, run on the part named here with --failfast.  It counts as killed only
if the exit code is 1, stderr is empty and the FIRST failure is the check assigned to it below.
  survived = exit code 0;   misattributed = another check failed first;   crashed = anything else;
  invalid  = pattern not found exactly once, or the mutant does not compile.
The suite also requires that EVERY entry of the verifier's table EXPECTED_CHECKS has at least one assigned mutant,
that every named mutant uses a strictly unique textual (old, new) replacement (zero duplicates, enforced
programmatically), and that every command-line regression case in CLI_CASES is rejected by the verifier with a
clean exit code 2 (usage on stderr, no traceback).
Kinds: "math" edits change an algebraic rule, a construction or a hypothesis (no mutant merely replaces an expected
number); "guard" edits shorten, skip or replace verification work; "cli" cases probe the strict argument parser.
SWEEPS apply one guard edit to every item of a domain.
Options: --json FILE, --workers N.
"""
import ast
import json
import os
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
TARGET = os.path.join(HERE, "verify_j3o_g9_mubs.py")
FREE = "G.G8_and_G9_vanish_in_the_free_associative_algebra"
OFF_SLICE = "G.identities_and_all_four_pairings_on_dense_off-slice_triples"
BOTH = "C.both_formulas_on_dense_off-slice_triples_with_nonzero_traces"
SKIP = "(lambda *a: None)("
M = [
    # --- octonions, Jordan product, U-operators
    ("oct.cayley_dickson_sign", "math", "algebra", "A.octonion_norm_multiplicative_symbolic",
     "return -s * cj(j - h), k", "return s * cj(j - h), k"),
    ("oct.missing_conjugation", "math", "algebra", "A.octonion_norm_multiplicative_symbolic",
     "return s * cj(j), k + h", "return s, k + h"),
    ("oct.conjugation_trivial", "math", "algebra", "A.Jordan_table_equals_octonion_matrix_anticommutator",
     "return [x[0]] + [-t for t in x[1:]]", "return [x[0]] + [t for t in x[1:]]"),
    ("jordan.triality_conjugation_dropped", "math", "algebra", "A.Jordan_table_equals_octonion_matrix_anticommutator",
     "s = s * cj(k)\n", "s = s * 1\n"),
    ("jordan.diagonal_part_of_the_square", "math", "algebra", "A.Jordan_table_equals_octonion_matrix_anticommutator",
     "put(u, u, d, 2)", "put(u, u, d, 1)"),
    ("jordan.euclidean_metric_for_trace_form", "math", "algebra", "A.trace_form_associative",
     "METRIC = [1] * 3 + [2] * 24", "METRIC = [1] * 3 + [1] * 24"),
    ("Q8.commutator_to_anticommutator", "math", "algebra", "A.Q8_definition_and_antisymmetry_on_dense_integer_triples",
     "ip(add(U4(a, U4(b, c)), U4(b, U4(a, c)), -1)", "ip(add(U4(a, U4(b, c)), U4(b, U4(a, c)), 1)"),
    ("U.square_term_sign", "math", "special", FREE,
     "return add(scal(2, P(x, P(x, y))), P(P(x, x), y), -1)", "return add(scal(2, P(x, P(x, y))), P(P(x, x), y), 1)"),
    ("U.linearised_sign", "math", "special", FREE, "P(z, P(x, y))), P(P(x, z), y), -1)", "P(z, P(x, y))), P(P(x, z), y), 1)"),
    # --- reduction
    ("reduction.slot_map_third_factor", "math", "reduction", "R.slot_map_phi_u_preserves_the_cubic_form",
     "both = [omul(omul(uc, x), uc) for x in b]", "both = [omul(omul(u, x), uc) for x in b]"),
    ("reduction.rotation_not_orthogonal", "math", "reduction", "R.plane_rotation_is_an_automorphism",
     "R = [[d, a * c * -2, Poly()]", "R = [[d, a * c * 2, Poly()]"),
    ("reduction.permutation_without_slot_move", "math", "reduction", "R.cyclic_permutation_and_sign_changes_are_automorphisms",
     "return [X[1], X[2], X[0]] + X[11:19] + X[19:27] + X[3:11]", "return [X[1], X[2], X[0]] + X[19:27] + X[3:11] + X[11:19]"),
    ("reduction.sign_changes_not_a_coboundary", "math", "reduction", "R.cyclic_permutation_and_sign_changes_are_automorphisms",
     "[e[1] * e[2]] * 8 + [e[2] * e[0]] * 8", "[e[1] * e[2]] * 8 + [e[1] * e[2]] * 8"),
    ("reduction.step2b_wrong_unit", "math", "reduction", "R.step_2b_makes_slot_2_real_and_keeps_slot_1",
     "p = [-t for t in omul(q, w)]", "p = [-t for t in omul(w, q)]"),
    ("reduction.derivation_associator_sign", "math", "reduction", "R.Aut(O)_is_transitive_on_S6_with_SU(3)_stabiliser",
     "s - t - 3 * u for s, t, u", "s - t + 3 * u for s, t, u"),
    ("reduction.hadamard_cofactor", "math", "reduction", "R.Hadamard_inequality_with_remainder",
     "cmul(M[1][(k + 2) % 3], M[2][(k + 1) % 3]), -1) for k", "cmul(M[1][(k + 2) % 3], M[2][(k + 1) % 3]), 1) for k"),
    ("reduction.colour_orientation_of_e7", "math", "g9_pairings", "R.Q8=2_Delta(C)_Im(a1a2a3)_Im_det_M_B_on_the_slice",
     "X[OFF[s] + 7] * -1)] for s", "X[OFF[s] + 7] * 1)] for s"),
    ("reduction.Q8_argument_order", "math", "g9_pairings", "R.Q8=2_Delta(C)_Im(a1a2a3)_Im_det_M_B_on_the_slice",
     "q = Q128(A, B, C)\n    g9 = G9x128(A, B, C)", "q = Q128(B, A, C)\n    g9 = G9x128(A, B, C)"),
    # --- Glennie identities
    ("G8.H8_missing_factor", "math", "special", FREE,
     "add(scal(2, U2(U4(x, U4(y, z)), w, z))", "add(scal(1, U2(U4(x, U4(y, z)), w, z))"),
    ("G8.symmetrised", "math", "special", FREE, "H8x128(y, x, z), -1)", "H8x128(y, x, z), 1)"),
    ("G9.symmetrised", "math", "special", FREE, "H9x128(y, x, z), -1)", "H9x128(y, x, z), 1)"),
    ("G9.y2_replaced_by_xy", "math", "special", FREE, "U4(z, P(y, y))", "U4(z, P(x, y))"),
    ("G9.first_factor_swapped", "math", "special", FREE, "P(U4(x, z), U2(y, x,", "P(U4(z, x), U2(y, x,"),
    ("G9.second_term_order", "math", "special", FREE, "U4(x, U4(z, U2(x, y, U4(y, z))))", "U4(x, U4(z, U2(x, y, U4(z, y))))"),
    ("G9.A_pairing_trace_vs_entry", "math", "g9_pairings", "G.<G9,A>=4_tr(A)_Q8",
     "ip(g9, A) == tr(A) * q * 4", "ip(g9, A) == A[0] * q * 12"),
    ("G9.B_pairing_uses_tr(A)", "math", "g9_pairings", "G.<G9,B>=4_tr(B)_Q8",
     "ip(g9, B) == tr(B) * q * 4", "ip(g9, B) == tr(A) * q * 4"),
    ("G9.C_pairing_with_C^2", "math", "g9_pairings", "G.<G9,C>=0", "ip(g9, C) == 0, \"so", "ip(g9, P(C, C)) == 0, \"so"),
    ("G9.structure_sign_of_C_term_on_slice", "math", "g9_from_g8", "G.G9=A.G8(B,C,A)+B.G8(C,A,B)-C.G8(A,B,C)",
     "P(C, G8x128(A, B, C)), -1)", "P(C, G8x128(A, B, C)), 1)"),
    ("G9.structure_argument_order", "math", "g9_generic", OFF_SLICE, "P(b, G8x128(c, a, b))", "P(b, G8x128(a, c, b))"),
    ("G8.gradient_in_the_wrong_slot", "math", "g9_structure", "G.G8x128=grad128_standard_G8_std=grad_C_Q8",
     "gseq = grad128(A, B, C)", "gseq = grad128(B, A, C)"),
    ("Q8.gradient_term", "math", "g9_generic", "G.gradient_formula_oracle_in_every_coordinate",
     "g = add(g, P(P(c, z), w), 2)", "g = add(g, P(P(c, z), w), 1)"),
    ("bound.maximiser_orientation", "math", "g9_generic", "G.sup<G9,I>=8/9_attained_at_the_Q8_maximiser",
     "A, B, C = witness_K()\n    q = K.lift", "B, A, C = witness_K()\n    q = K.lift"),
    ("bound.homogeneity_degree_in_C", "math", "g9_generic", "G.polarisation_bound_arithmetic", "F(4, 27) * 4 * F(1, 8)", "F(4, 27) * 2 * F(1, 8)"),
    ("bound.G9_norm_in_wrong_metric", "math", "g9_generic", "G.|G9|^2=160/243_at_the_Q8_maximiser",
     "K.lift(ip(g9, g9)) == F(160, 243)", "K.lift(dot(g9, g9)) == F(160, 243)"),
    ("bound.G9_at_maximiser_sign_of_C^2", "math", "g9_generic", "G.G9=(4/9)(A^2+B^2-C^2)_at_the_Q8_maximiser",
     "add(add(sq[0], sq[1]), sq[2], -1))))", "add(add(sq[0], sq[1]), sq[2], 1))))"),
    # --- frames and grading
    ("field.sqrt3_i_structure", "math", "mub_frames", "M.27_homogeneous_elements_u_g^2=u_-g_and_u_-g=conj(u_g)",
     "SCALE = (1, 3, -1, -3)", "SCALE = (1, 3, -1, 3)"),
    ("field.sixth_root_for_cube_root", "math", "mub_frames", "M.27_homogeneous_elements_u_g^2=u_-g_and_u_-g=conj(u_g)",
     "OM = K(F(-1, 2), 0, 0, F(1, 2))", "OM = K(F(1, 2), 0, 0, F(1, 2))"),
    ("witness.A_real_product", "math", "mub_frames", "M.27_homogeneous_elements_u_g^2=u_-g_and_u_-g=conj(u_g)",
     "A[3], A[11], A[20] = r, r, r ", "A[3], A[11], A[19] = r, r, r "),
    ("witness.B_quaternionic", "math", "mub_frames", "M.27_homogeneous_elements_u_g^2=u_-g_and_u_-g=conj(u_g)",
     "B[5], B[15], B[26]", "B[5], B[15], B[25]"),
    ("witness.B_orientation", "math", "mub_frames", "M.Z3^3_grading_with_explicit_phases", "= -r, -r, -r ", "= r, r, r "),
    ("grading.normalisation_sign", "math", "mub_frames", "M.27_homogeneous_elements_u_g^2=u_-g_and_u_-g=conj(u_g)",
     "u[(a, b, 0)] = scal(-1,", "u[(a, b, 0)] = scal(1,"),
    ("grading.phase_rule_symmetrised", "math", "mub_frames", "M.Z3^3_grading_with_explicit_phases",
     "* (h[2] - g[2]) % 3", "* (h[2] + g[2]) % 3"),
    ("grading.phase_rule_dropped", "math", "mub_frames", "M.Z3^3_grading_with_explicit_phases",
     "k = phase(g, h)\n            c =", "k = 0\n            c ="),
    ("mub.repeated_cube_root", "math", "mub_frames", "M.13_exact_Jordan_frames_over_Q(sqrt3)",
     "w = [K(1), OM, OM * OM][j]", "w = [K(1), OM, OM][j]"),
    ("mub.frame_against_itself", "math", "mub_frames", "M.13_frames_PAIRWISE_MUTUALLY_UNBIASED",
     "for q in fr[h]:", "for q in fr[g]:"),
    ("mub.spin_factor_product", "math", "mub_frames", "M.H2(O)_has_9_MUB_frames", "scal(F(1, 2), add(e12, s, c)) for c in (1, -1)]", "scal(F(1, 2), add(ID, s, c)) for c in (1, -1)]"),
    ("phi.permanent_for_determinant", "math", "triples", "T.54_Phi8(g,h,k)=det(g,h,k)_mod_3",
     "- p[1][(i + 2) % 3] * p[2][(i + 1) % 3])", "+ p[1][(i + 2) % 3] * p[2][(i + 1) % 3])"),
    ("phi.spin_element_from_neighbours", "math", "triples", "T.54_Phi8(g,h,k)=det(g,h,k)_mod_3",
     "for t in add(f[0], f[2], -1):", "for t in add(f[2], f[0], -1):"),
    ("rigidity.degree_condition", "math", "triples", "T.rigidity_combinatorics_h+k=-g_iff_h=k=g",
     "(dadd(h, k) == dneg(g)) == (h == g and k == g)", "(dadd(h, k) == g) == (h == g and k == g)"),
    ("rigidity.colour_part_by_A-exponent", "math", "triples", "T.colour_part_M3(C)=span_of_degrees_with_nonzero_B-exponent",
     "(outer if g[1] == 0 else inner)", "(outer if g[0] == 0 else inner)"),
    # --- stabilisers and moduli
    ("stab.conjugation_phase", "math", "stabilisers", "S.27_characters_are_automorphisms_fixing_every_frame_setwise",
     "(d, k), (dneg(d), -k % 3)", "(d, k), (dneg(d), k % 3)"),
    ("stab.structure_constants_ignored", "math", "stabilisers", "S.labelled_frames_unlabelled_idempotents_order_108",
     "+ phase(M[g][0], M[h][0]) - phase(g, h) - s[1]", "- s[1]"),
    ("stab.oriented_frames_only", "math", "stabilisers", "S.labelled_frames_unlabelled_idempotents_order_108",
     "for sg in itertools.product((1, 2), repeat=3):", "for sg in itertools.product((1, 1), repeat=3):"),
    ("stab.cyclic_map_with_wrong_phase", "math", "stabilisers", "S.cyclic_automorphism_(A,B,C)->(B,C,A)_exists",
     "cyc = extend([((0, 1, 0), 0), ((0, 0, 1), 0), ((1, 0, 0), 0)])", "cyc = extend([((0, 1, 0), 0), ((0, 0, 2), 0), ((1, 0, 0), 0)])"),
    ("stab.isotropy_of_a_side_point", "math", "stabilisers", "S.the_four_extensions_form_one_orbit_with_isotropy_27",
     "d = M[(1, 1, 1)][0]", "d = M[(1, 1, 0)][0]"),
    ("stab.tangent_weights_sums", "math", "stabilisers", "S.tangent_characters_at_[1:1:1]",
     "for w in (dadd(e[i], dneg(e[j])), dadd(e[j], dneg(e[i])))}", "for w in (dadd(e[i], e[j]), dneg(dadd(e[i], e[j])))}"),
    ("moduli.conjugate_equations_dropped", "math", "moduli", "V.solution_space_smooth_of_dimension_12_at_[1:+-1:+-1]",
     "(ip(v, u[b]), ip(v, vbar(u[b])))", "(ip(v, u[b]), ip(v, u[b]))"),
    ("moduli.derivation_sign", "math", "moduli", "V.solution_space_smooth_of_dimension_12_at_[1:+-1:+-1]",
     "P(y, P(x, d)), -1) for x, y in ds]", "P(y, P(x, d)), 1) for x, y in ds]"),
    ("moduli.explicit_frame_orientation", "math", "moduli", "V.explicit_non_grading_4th_frame_signed_values_(0,1,-1)",
     "K(0, 0, -h)", "K(0, 0, h)"),
    # --- norm of G9
    ("norm.offdiagonal_vector_sign", "math", "g9_norm", "N.|G9|^2_formula_in_terms_of_s_and_the_Gram_matrix_RR^T",
     "v2 = (-2 * s1 * s2 * (s3 * S12 + s1 * S23)", "v2 = (-2 * s1 * s2 * (s3 * S12 - s1 * S23)"),
    ("norm.determinant_term_weight", "math", "g9_norm", "N.|G9|^2_formula_in_terms_of_s_and_the_Gram_matrix_RR^T",
     "(c2 + n2(v1) + n2(v2) + n2(v3))", "(c2 + n2(v1) + n2(v2) + n2(v2))"),
    ("norm.conjugate_root_y", "math", "g9_norm", "N.critical_equations_vanish_exactly_in_Q(sqrt2329)",
     "Y0 = S(F(123, 192), F(-1, 192))", "Y0 = S(F(123, 192), F(1, 192))"),
    ("norm.conjugate_root_w", "math", "g9_norm", "N.critical_equations_vanish_exactly_in_Q(sqrt2329)",
     "w = S(F(50, 19), F(-1, 19))", "w = S(F(50, 19), F(1, 19))"),
    ("norm.field_multiplication", "math", "g9_norm", "N.critical_equations_vanish_exactly_in_Q(sqrt2329)",
     "self.a * o.a + S.D * self.b * o.b", "self.a * o.a - S.D * self.b * o.b"),
    ("norm.exact_sign_rule", "math", "g9_norm", "N.the_square_roots_in_the_witness_are_real",
     "S.D * self.b * self.b else sb", "S.D * self.b * self.b else sa"),
    ("norm.witness_factor_not_lower_triangular_gram", "math", "g9_norm", "N.witness_elements_are_spin-1",
     "[t_ * w, l_ * t_, 0]", "[t_ * w, l_ * s_, 0]"),
    ("norm.witness_sign_of_S23", "math", "g9_norm", "N.|G9|^2=v_at_the_explicit_Hermitian_witness",
     "[s_ * m, s_ * l_ * nl, s_ * k_]", "[s_ * m, s_ * l_ * nl * -1, s_ * k_]"),
    ("norm.colour_orientation_in_family", "math", "g9_norm", "N.Q8=4_s1_s2_s3_det(R)", "R[2][0], R[2][1], -R[2][2]", "R[2][0], R[2][1], R[2][2]"),
    ("norm.family_with_nonzero_cubic_trace", "math", "g9_norm", "N.family_consists_of_trace0_det0_elements",
     "A[3], A[11], A[20] = s\n", "A[3], A[11], A[19] = s\n"),
    # --- low-degree uniqueness
    ("unique.counterexample_without_bracket", "math", "unique_proof", "U.counterexample_without_degree_restriction",
     "return Q128(a, add(P(a, P(c, b)), P(c, P(a, b)), -1), c)", "return Q128(a, P(a, P(c, b)), a)"),
    ("unique.counterexample_not_an_s-identity", "math", "unique_proof", "U.counterexample_vanishes_on_quaternionic_triples",
     "ok = ok and twisted(*X) == 0 and any(Y)", "ok = ok and ip(Y, X[1]) + ip(Y, Y) == 0 and any(Y)"),
    ("unique.weyl_alternation", "math", "unique_proof", "U.step1_SU(3)-invariants_of_degree_0..3_are_1,Gram,det",
     "((3, 0), 1), ((0, 3), 1)", "((3, 0), -1), ((0, 3), 1)"),
    ("unique.real_rank_one_matrices_only", "math", "unique_proof", "U.step2_rank_one_colour_matrices_span_the_Gram_terms",
     "lam = [(1, 0), (0, 1), (1, 1)]", "lam = [(1, 0), (-1, 0), (2, 0)]"),
    ("unique.counterexample_with_wrong_directions", "math", "unique_proof", "U.counterexample_without_degree_restriction",
     "B[5], B[15], B[25] = 1, 1, 1", "B[5], B[15], B[24] = 1, 1, 1"),
    ("unique.colour_matrix_rows_reversed", "math", "unique_proof", "U.step3_real_A_and_C_with_B=(0|e2,e4,e6)_quaternionic_det_M=1",
     "dm = cdet(color(B))", "dm = cdet(color(B)[::-1])"),
    ("unique.reversal_not_multiplicative", "math", "unique_proof", "U.step4_reversal_of_e1_conjugates_M_and_A",
     "flip = [1, -1, 1, -1, 1, -1, 1, -1]", "flip = [1, -1, 1, 1, 1, 1, 1, 1]"),
    ("unique.phase_map_without_conjugate", "math", "unique_proof", "U.step5_divisibility_by_stv_diagonal_phases_preserve_det_M_and_a1a2a3",
     "omul(omul(oconj(u), X[19:27]), oconj(u))", "omul(omul(u, X[19:27]), oconj(u))"),
    ("unique.one_coincidence_condition_missing", "math", "unique_proof", "U.step6_divisibility_by_Delta(C)_coincident_eigenvalues",
     "for i, j in ((0, 1), (0, 2), (1, 2)):      # cubic", "for i, j in ((0, 1), (0, 2), (0, 2)):      # cubic"),
    ("unique.sign_symmetry_missing", "math", "unique_proof", "U.step8_degree_(4,3,3)_multiplier_space_is_tr(A)",
     "if s and t and vv and s % 2 == t % 2 == (uu + vv) % 2:", "if s and t and vv:"),
    ("unique.degree_3_case_skipped", "guard", "unique_proof", "U.step7_degree_(3,3,3)_multiplier_space_is_const",
     "for deg in (3, 4):", "for deg in (4,):"),
    ("unique.special_algebra_H3(C)_instead_of_H3(H)", "math", "unique_rank",
     "U.restriction_to_H3(H)_loses_exactly_one_dimension,_at_(3,3,3)", "not quat or (i - 3) % 8 < 4", "not quat or (i - 3) % 8 < 2"),
    ("unique.only_connected_trace_polynomials", "math", "unique_rank", "U.trace_polynomials_span_all_invariants_up_to_degree_(4,3,3)",
     "if e in conn and min(sub(d, e)) >= 0", "if e in conn and not any(sub(d, e))"),
    # --- coordinate-free formulas
    ("free.alternation_sign", "math", "free_generic", BOTH, "s = 1 - 2 * ((i + j + k) % 2)", "s = 1 - 2 * ((i + j) % 2)"),
    ("free.wrong_partner_of_c", "math", "free_generic", BOTH, "(b[1 - j], c[k]), (c[1 - k], a[1 - i])", "(b[j], c[k]), (c[1 - k], a[1 - i])"),
    ("free.D_term_loses_a_factor", "math", "free_generic", BOTH, "D = D + ip(*x) * ip(*y) * ip(*z) * s", "D = D + ip(*x) * ip(*y) * s"),
    ("free.square_not_made_traceless", "math", "free_generic", BOTH, "return x, add(scal(3, s), scal(tr(s), ID), -1)", "return x, scal(3, s)"),
    ("free.trace_not_removed", "math", "free_generic", BOTH, "x = add(scal(3, X), scal(tr(X), ID), -1)", "x = scal(3, X)"),
    ("free.cross_product_trace_term", "math", "free_generic", BOTH, "scal(tr(x) * tr(y) - ip(x, y), ID)", "scal(tr(x) * tr(y) + ip(x, y), ID)"),
    ("free.association_order_on_slice", "math", "free_jordan", "C.Q8=2_Alt<(aob)o(b'oc),c'oa'>+(3/4)_Alt<a,b><b',c><c',a'>",
     "T = T + ip(P(P(*x), P(*y)), P(*z)) * s", "T = T + ip(P(x[0], P(x[1], P(*y))), P(*z)) * s"),
    ("free.Freudenthal_product_replaced_by_Jordan", "math", "free_freudenthal", "C.Q8=(1/8)_Alt_N(axb,b'xc,c'xa')+(1/2)_Alt<a,b><b',c><c',a'>",
     "N = N + ip(cross(cross(*x), cross(*y)), cross(*z)) * s", "N = N + ip(P(cross(*x), cross(*y)), cross(*z)) * s"),
    ("wedge.anticommutator", "math", "free_generic", "C.[L_A,L_A^2]=0_so_A^A^2_has_no_52-component", "P(s, P(x, y)), -1))", "P(s, P(x, y)), 1))"),
    # --- F4 characters
    ("f4.weyl_vector", "math", "characters", "F.Weyl_group_order_1152", "RHO = (11, 5, 3, 1)", "RHO = (11, 5, 3, 3)"),
    ("f4.simple_root_repeated", "math", "characters", "F.Weyl_group_order_1152", "(1, -1, -1, -1))", "(0, 2, -2, 0))"),
    ("f4.weyl_signs_dropped", "math", "characters", "F.one_quadratic_and_one_cubic_invariant_on_26", "t += e * sum(", "t += sum("),
    ("f4.zero_weight_multiplicity", "math", "characters", "F.one_quadratic_and_one_cubic_invariant_on_26",
     "w26[(0, 0, 0, 0)] = 2", "w26[(0, 0, 0, 0)] = 3"),
    ("f4.alternating_projection", "math", "characters", "F.dim_Inv(S3xS3xS3)=77_and_dim_Inv(Lambda^3_S^3(26))=8",
     "F(a - 3 * b + 2 * c, 6)", "F(a - 3 * b - 2 * c, 6)"),
    ("f4.symmetric_square_for_exterior", "math", "characters", "F.Lambda^2(26)=52+273_as_characters",
     "(-1, ch_psi(w26, 2)))", "(1, ch_psi(w26, 2)))"),
    ("f4.weyl_signs_dropped_in_table", "math", "inv_dims", "F.table_of_invariant_dimensions_up_to_degree_(4,3,3)", "t += e * sum(", "t -= e * sum("),
    # --- one dedicated mutant for every remaining entry of the table
    ("hygiene.true_division", "guard", "hygiene", "H.no_bare_asserts_no_true_division_no_nonexact_literals",
     "SCALE_C = 27 ** 4 ", "SCALE_C = 27 ** 8 / 27 ** 4 "),
    ("hygiene.inexact_conversion", "guard", "hygiene", "H.no_banned_names", "SCALE_C = 27 ** 4 ", "SCALE_C = int(float(27)) ** 4 "),
    ("hygiene.foreign_import", "guard", "hygiene", "H.stdlib_imports_only", "import tokenize\n", "import tokenize\nimport os\n"),
    ("reduction.vandermonde_factor", "math", "reduction", "R.discriminant_identity",
     "return (c[0] - c[1]) * (c[0] - c[2]) * (c[1] - c[2])", "return (c[0] - c[1]) * (c[0] - c[2]) * (c[0] - c[2])"),
    ("reduction.am-gm_remainder", "math", "reduction", "R.AM-GM_certificate", "q * (r - p) * (r - p)", "q * (q - r) * (q - r)"),
    ("reduction.cyclic_order_for_transposed", "math", "g9_pairings", "R.Q8_is_alternating_in_all_three_arguments",
     "Q128(A, C, B) == -q and", "Q128(C, A, B) == -q and"),
    ("reduction.shift_direction", "math", "g9_pairings", "R.Q8_is_invariant_under_scalar_shifts",
     "ev[0] + ev[1] + ev[2] == 0", "ev[0] + ev[1] - ev[2] == 0"),
    ("grading.bilinear_for_hermitian_form", "math", "mub_frames", "M.homogeneous_elements_orthogonal_norm_3",
     "r = [ip(u[g], vbar(u[h])) ==", "r = [ip(u[g], u[h]) =="),
    ("mub.other_projective_representatives", "math", "mub_frames", "M.13_points_of_PG(2,3)", "for a in g if a) == 1]", "for a in g if a) == 2]"),
    ("mub.one_vector_per_plane", "math", "mub_frames", "M.traceless_planes_fill_J3(O)_0", "for f in fr.values() for i in (0, 1)]", "for f in fr.values() for i in (0, 0)]"),
    ("mub.base_frames_permuted", "math", "mub_frames", "M.canonical_maximal_triple_is_three_of_the_13", "zip(BASE, can))", "zip(BASE, can[::-1]))"),
    ("phi.collinear_triple_for_the_base", "math", "mub_frames", "M.canonical_triple_has_Phi8=1/54",
     "ph = q8_sixth(*[spin_of(u[g]) for g in BASE])", "ph = q8_sixth(*[spin_of(u[g]) for g in ((1, 0, 0), (0, 1, 0), (1, 1, 0))])"),
    ("rigidity.only_two_base_points", "math", "triples", "T.exactly_4_points_give_four_maximal_triples",
     "itertools.combinations(BASE + (g,), 3))]", "itertools.combinations(BASE[:2] + (g,), 3))]"),
    ("rigidity.lines_through_two_base_points_only", "math", "triples", "T.no_two_of_them_can_coexist_without_a_vanishing_triple",
     "% 3 == 0 for e in BASE) for g, h in prs)", "% 3 == 0 for e in BASE[:2]) for g, h in prs)"),
    ("rigidity.some_triple_for_every_triple", "math", "triples", "T.PG(2,3)_has_234_four-arcs_and_no_five-arc", "arcs = [sum(all(", "arcs = [sum(any("),
    ("stab.two_elements_do_not_generate", "math", "stabilisers", "S.canonical_triple_generates_J3(O)",
     "span, todo = [ID, A, B, C], True", "span, todo = [ID, A, C], True"),
    ("stab.cyclic_permutations_only", "math", "stabilisers", "S.unordered_triple_of_frames_order_648",
     "for p in itertools.permutations(range(3)):", "for p in ((0, 1, 2), (1, 2, 0), (2, 0, 1)):"),
    ("moduli.derivations_missing", "math", "moduli", "V.orbit_directions_span_f4",
     "for i in range(8) for j in range(i)]\n\n\ndef reim", "for i in range(8) for j in range(i) if i != 7]\n\n\ndef reim"),
    ("moduli.side_rank_claimed_for_mixed_points", "math", "moduli", "V.rank_drops_to_10_at_the_six_side_points",
     "(24, 10) for g in SIDES)", "(24, 10) for g in MIXED + SIDES)"),
    ("G8.words_of_G8_for_H8", "math", "special", "G.H8_and_H9_are_the_expected_associative_words", "H8x128(*w).t == {", "G8x128(*w).t == {"),
    ("G9.degenerate_triple", "math", "special", "G.G9_nonzero_on_J3(O)", "A, B = [t * 3 for t in A], [t * 3 for t in B] ", "A, B = [t * 3 for t in A], [t * 3 for t in A] "),
    ("G9.trace_replaced_by_one_entry", "math", "g9_pairings", "G.<G9,I>=6_Q8", "tr(g9) == q * 6", "g9[0] * 3 == q * 6"),
    ("G8.pairing_with_C^2", "math", "g9_structure", "G.<G8x128,C>=3_Q128_standard_<G8_std,C>=3_Q8_and_<G8x128,A>=<G8x128,B>=<G8x128,I>=0", "ip(gc, C) == q * 3", "ip(gc, P(C, C)) == q * 3"),
    ("bound.G8_paired_with_G9", "math", "g9_generic", "G.|G8|^2=32/81_at_the_Q8_maximiser",
     "K.lift(ip(g8, g8)) == F(32, 81)", "K.lift(ip(g8, g9)) == F(32, 81)"),
    ("norm.diagonal_positions", "math", "g9_norm", "N.diag_G9=Q8(1,4,1)", "g[0] == q and g[1] == q * 4", "g[0] == q * 4 and g[1] == q"),
    ("norm.gram_sign_in_subfamily", "math", "g9_norm", "N.symmetric_subfamily_formula",
     "[[a, p, z], [p, b, -p], [z, -p, a]], det3(", "[[a, p, z], [p, b, p], [z, p, a]], det3("),
    ("norm.value_off_the_critical_point", "math", "g9_norm", "N.critical_value_minimal_polynomial",
     "val = S.lift(h.at(pt)) * F(1, 8)", "val = S.lift(h.at([pt[0], pt[1], pt[2], -pt[3]])) * F(1, 8)"),
    ("norm.overlap_with_C_instead_of_C^2", "math", "g9_norm", "N.witness_frames_are_not_unbiased", "T4.lift(ip(a0, c0))", "T4.lift(ip(a0, C))"),
    ("norm.comparison_reversed", "math", "g9_norm", "N.sup|G9|^2>=v>160/243_so_the_Q8_maximiser_is_not_a_G9_norm_maximiser",
     "(val - F(160, 243)).sign() == 1", "(F(160, 243) - val).sign() == 1"),
    ("unique.transposition_for_cyclic", "math", "unique_proof", "U.step8_degree_(4,3,3)_multiplier_space_is_tr(A)",
     "vandermonde([c[1], c[2], c[0]])", "vandermonde([c[1], c[0], c[2]])"),
    ("free.independence_from_one_triple", "math", "free_generic", "C.the_two_invariants_are_independent",
     "vals[0][0] * vals[1][1] != vals[0][1] * vals[1][0]", "vals[0][0] * vals[1][1] == vals[0][1] * vals[1][0]"),
    ("free.octonionic_triple_for_H3(C)", "math", "free_generic", "C.on_H3(C)_T=-6D!=0,_so_Q8_is_the_only_s-identity_in_the_span",
     "(n - 3) % 8 < 2 else 0 for n, t", "(n - 3) % 8 < 8 else 0 for n, t"),
    ("f4.zero_weight_counted_as_root", "math", "characters", "F.rho_is_half_the_sum_of_the_24_positive_roots",
     "zip(a, RHO)) > 0]", "zip(a, RHO)) >= 0]"),
    ("f4.reducible_module", "math", "characters", "F.26,_52_and_273_are_irreducible", "for w in (w26, ad, w273)]\n    CHECK(\"F.26", "for w in (w26, ad, l2)]\n    CHECK(\"F.26"),
    # --- completeness guards: the audit's surviving edits
    ("guard.audit1_omit_the_first_triple", "guard", "triples", "T.index_set_is_all_286_triples",
     "enumerate(itertools.combinations(POINTS, 3))]", "enumerate(list(itertools.combinations(POINTS, 3))[1:])]"),
    ("guard.audit1b_omit_it_in_the_evaluation_loop", "guard", "triples", "T.54_Phi8(g,h,k)=det(g,h,k)_mod_3",
     "for t in index:\n", "for t in index[:2] + index[3:]:\n"),
    ("guard.audit2_B_diagonal_zero_in_pairings", "guard", "g9_pairings", "G.pairings_domain_is_the_whole_39-variable_slice",
     "v[12:39], v[:3] + [0] * 24", "[0] * 3 + v[15:39], v[:3] + [0] * 24"),
    ("guard.audit2_B_diagonal_zero_in_gradient", "guard", "g9_structure", "G.gradient_domain_is_the_whole_39-variable_slice",
     "v[12:39], v[:3] + [0] * 24", "v[15:39] + [0] * 3, v[:3] + [0] * 24"),
    ("guard.audit2_B_diagonal_zero_in_structure", "guard", "g9_from_g8", "G.structure_domain_is_the_whole_39-variable_slice",
     "v[12:39], v[:3] + [0] * 24", "v[12:39], [0] * 27"),
    ("guard.audit3_omit_a_maximal_moduli_point", "guard", "moduli", "V.all_grading_frames_outside_the_base_are_visited",
     "(1, 2, 1), (1, 2, 2), (0, 1, 1)", "(1, 2, 1), (0, 1, 1)"),
    ("guard.audit3b_omit_it_in_the_loop", "guard", "moduli", "V.solution_space_smooth_of_dimension_12_at_[1:+-1:+-1]",
     "for g in pts:\n", "for g in pts[:3] + pts[4:]:\n"),
    ("guard.audit4_omit_an_off-diagonal_coordinate_Jordan", "guard", "free_jordan", "C.Jordan_formula_domain_is_the_whole_39-variable_slice",
     "v[12:39], v[:3] + [0] * 24", "v[12:38] + [0], v[:3] + [0] * 24"),
    ("guard.audit4_omit_an_off-diagonal_coordinate_Freudenthal", "guard", "free_freudenthal",
     "C.Freudenthal_formula_domain_is_the_whole_39-variable_slice", "v[12:39], v[:3] + [0] * 24", "v[12:39], v[:2] + [0] * 25"),
    ("guard.audit5_conjugate_the_explicit_frame", "guard", "moduli", "V.explicit_non_grading_4th_frame_signed_values_(0,1,-1)",
     "    f = frame_of(U)\n    ok = ok", "    U = vbar(U)\n    f = frame_of(U)\n    ok = ok"),
    ("guard.audit6_spurious_polynomial", "guard", "g9_norm", "N.reduced_polynomial_is_the_full_formal_substitution",
     "    sub, n, even = Poly(), 0, True ", "    h = h + (4 * y - 1) * (y - b) * (y - b)\n    sub, n, even = Poly(), 0, True "),
    ("guard.audit6b_the_same_after_the_substitution_check", "guard", "g9_norm", "N.critical_equations_vanish_exactly_in_Q(sqrt2329)",
     "    pt = critical_point()\n", "    h = h + (4 * y - 1) * (y - b) * (y - b)\n    pt = critical_point()\n"),
    ("guard.audit7_characters_replaced_by_another_part", "guard", "characters", "MANIFEST missing F.Weyl_group_order_1152",
     "(\"characters\", part_characters)", "(\"characters\", part_free_generic)"),
    ("guard.audit7b_same_edit_seen_by_the_registry", "guard", "hygiene", "H.registry_of_parts_matches_the_table",
     "(\"characters\", part_characters)", "(\"characters\", part_inv_dims)"),
    # --- further completeness guards
    ("guard.part_removed_from_the_registry", "guard", "hygiene", "H.registry_of_parts_matches_the_table",
     "(\"unique_rank\", part_unique_rank), ", ""),
    ("guard.gate_ignores_missing_checks", "guard", "hygiene", "H.completeness_gate_rejects_every_single_tampering",
     "out += [\"missing \" + w for w in want if w not in names]", "out += []"),
    ("guard.gate_ignores_counts", "guard", "hygiene", "H.completeness_gate_rejects_every_single_tampering",
     "if g[0] in want and g[1] != dict(expected)[g[0]]]", "if g[0] in want and g[1] > dict(expected)[g[0]]]"),
    ("guard.gate_ignores_order", "guard", "hygiene", "H.completeness_gate_rejects_every_single_tampering",
     "if not out and names != want:", "if not out and len(names) != len(want):"),
    ("guard.table_entry_deleted", "guard", "inv_dims", "MANIFEST unexpected F.table_of_invariant_dimensions_up_to_degree_(4,3,3)",
     "        (\"F.table_of_invariant_dimensions_up_to_degree_(4,3,3)\", 30),", ""),
    ("guard.character_check_skipped", "guard", "characters", "MANIFEST missing F.dim_Inv(273^3)=2,_both_alternating",
     "CHECK(\"F.dim_Inv(273^3)=2", SKIP + "\"F.dim_Inv(273^3)=2"),
    ("guard.sign_conjugation_check_skipped", "guard", "moduli", "MANIFEST missing V.reversing_that_frame_negates_the_values",
     "CHECK(\"V.reversing", SKIP + "\"V.reversing"),
    ("guard.determinant_law_skipped", "guard", "triples", "MANIFEST missing T.54_Phi8(g,h,k)=det(g,h,k)_mod_3",
     "CHECK(\"T.54_Phi8", SKIP + "\"T.54_Phi8"),
    ("guard.check_recorded_twice", "guard", "inv_dims", "MANIFEST repeated F.table_of_invariant_dimensions_up_to_degree_(4,3,3)",
     "    RESULTS.append({\"check\": name,", "    RESULTS.append({\"check\": name, \"pass\": ok, \"n\": n, \"detail\": \"\"})\n    RESULTS.append({\"check\": name,"),
    ("guard.one_pair_of_frames_skipped", "guard", "mub_frames", "M.13_frames_PAIRWISE_MUTUALLY_UNBIASED",
     "for g, h in itertools.combinations(POINTS, 2):", "for g, h in list(itertools.combinations(POINTS, 2))[1:]:"),
    ("guard.gradient_oracle_on_four_coordinates", "guard", "g9_generic", "G.gradient_formula_oracle_in_every_coordinate",
     "for k in range(27):                        # cubic", "for k in (0, 4, 13, 22):                        # cubic"),
    ("guard.quaternionic_instances_skipped", "guard", "special", "MANIFEST count of G.G8=G9=0_but_H9!=0_on_special_integer_instances is 6, not 8",
     "(\"H3(H)\", 3, 4), ", ""),
    ("guard.rational_triples_skipped", "guard", "free_generic",
     "MANIFEST count of C.both_formulas_on_dense_off-slice_triples_with_nonzero_traces is 3, not 5",
     "for X in dense_triples(rng, 3) + dense_triples(rng, 2, True):", "for X in dense_triples(rng, 3):"),
    ("guard.wedge_on_diagonal_directions_only", "guard", "free_generic", "MANIFEST count of C.[L_A,L_A^2]=0_so_A^A^2_has_no_52-component is 3, not 27",
     "    for i in range(27):\n        y = E(i)\n        r.append", "    for i in range(3):\n        y = E(i)\n        r.append"),
    ("guard.multidegree_(4,3,3)_skipped", "guard", "unique_rank", "U.trace_polynomials_span_all_invariants_up_to_degree_(4,3,3)",
     "        if not any(d):\n            continue\n        prs", "        if not any(d) or d == (4, 3, 3):\n            continue\n        prs"),
    # --- regression mutants for operand-binding and domain-completeness guards
    ("guard.reaudit_omit_q8_sixth_on_index2", "guard", "triples", "T.54_Phi8(g,h,k)=det(g,h,k)_mod_3",
     "if q8_sixth(*ev) == [d, 0, 0, 0]:", "if t != index[2] and q8_sixth(*ev) == [d, 0, 0, 0]:"),
    ("guard.reaudit_substitute_triple_index3", "guard", "triples", "T.54_Phi8(g,h,k)=det(g,h,k)_mod_3",
     "ev = [X[g] for g in t]", "ev = [X[g] for g in (index[3] if t == index[2] else t)]"),
    ("guard.reaudit_empty_trace_assoc_domain", "guard", "algebra", "A.trace_form_associative",
     "for k in range(27)\n             if PB[i][j][k]", "for k in range(0)\n             if PB[i][j][k]"),
    ("guard.reaudit_repeat_one_frame_pair", "guard", "mub_frames", "M.13_frames_PAIRWISE_MUTUALLY_UNBIASED",
     "for p in fr[g]:\n            for q in fr[h]:", "for p in fr[POINTS[0]]:\n            for q in fr[POINTS[1]]:"),
    ("guard.reaudit_repeat_zero_phase_tuple", "guard", "stabilisers", "S.labelled_frames_unlabelled_idempotents_order_108",
     "for ks in itertools.product(range(3), repeat=3):\n                phase_tuples.add(ks)",
     "for ks in [(0, 0, 0)] * 27:\n                phase_tuples.add(ks)"),
    ("guard.reaudit_reuse_one_tangent", "guard", "moduli", "V.solution_space_smooth_of_dimension_12_at_[1:+-1:+-1]",
     "h, T, L = tangent_data(u, u[g], ds)", "h, T, L = tangent_data(u, u[pts[0] if g in MIXED else pts[4]], ds)"),
    ("guard.reaudit_grading_imposter_frame", "guard", "moduli", "V.explicit_non_grading_4th_frame_signed_values_(0,1,-1)",
     "U = add(U, [0] * 19 + [K.lift(t).bar() * h for t in Z[19:]])", "U = u[(2, 2, 0)]"),
    ("guard.reaudit_zero_B_diagonal_post_check", "guard", "g9_pairings", "R.Q8=2_Delta(C)_Im(a1a2a3)_Im_det_M_B_on_the_slice",
     "q = Q128(A, B, C)\n    g9 = G9x128(A, B, C)", "B[:3] = [0] * 3\n    q = Q128(A, B, C)\n    g9 = G9x128(A, B, C)"),
    ("guard.reaudit_zero_B_slot_post_check_jordan", "guard", "free_jordan",
     "C.Q8=2_Alt<(aob)o(b'oc),c'oa'>+(3/4)_Alt<a,b><b',c><c',a'>",
     "q = Q128(A, B, C)\n    T, D, _ = alternate(tl_pair(A), tl_pair(B), tl_pair(C), \"TD\")",
     "B[3] = 0\n    q = Q128(A, B, C)\n    T, D, _ = alternate(tl_pair(A), tl_pair(B), tl_pair(C), \"TD\")"),
    ("guard.reaudit_zero_B_slot_post_check_freudenthal", "guard", "free_freudenthal",
     "C.Q8=(1/8)_Alt_N(axb,b'xc,c'xa')+(1/2)_Alt<a,b><b',c><c',a'>",
     "q = Q128(A, B, C)\n    _, D, N = alternate(tl_pair(A), tl_pair(B), tl_pair(C), \"N\")",
     "B[3] = 0\n    q = Q128(A, B, C)\n    _, D, N = alternate(tl_pair(A), tl_pair(B), tl_pair(C), \"N\")"),
    ("guard.reaudit_repeat_E0_direction", "guard", "g9_generic", "G.gradient_formula_oracle_in_every_coordinate",
     "h = E(k)                               # the exact direction about to be evaluated",
     "h = E(0)                               # the exact direction about to be evaluated"),
    ("guard.reaudit_repeat_first_gradient_component", "guard", "g9_structure", "G.G8x128=grad128_standard_G8_std=grad_C_Q8",
     "s, t = gseq[i], gc[i]          # the exact component pair about to be compared",
     "s, t = gseq[0], gc[0]          # the exact component pair about to be compared"),
    ("guard.reaudit_shorten_rank_points_127", "guard", "unique_rank", "U.trace_polynomials_span_all_invariants_up_to_degree_(4,3,3)",
     "NPT, rng = 130, LCG(77)", "NPT, rng = 127, LCG(77)"),
    ("guard.reaudit_repeat_trivial_multidegree", "guard", "inv_dims", "F.table_of_invariant_dimensions_up_to_degree_(4,3,3)",
     "big, small = ch_mul(S_[a], S_[b]), S_[c]      # the exact operands about to be evaluated",
     "big, small = S_[0], S_[0]      # the exact operands about to be evaluated"),
    ("guard.reaudit_shorten_shift_derivatives", "guard", "g9_pairings", "R.Q8_is_invariant_under_scalar_shifts",
     "dirs = (0, 1, 2, 3, 4, 5, 12, 13, 14)", "dirs = (0, 1, 2, 3)"),
    ("unique.homogeneity_wrong_scaling_factor", "math", "unique_proof", "U.counterexample_multidegree_(6,3,6)_exact_homogeneity",
     "F(twisted([t * 2 for t in A], B, C), 64 * 128) == 64 * f0", "F(twisted([t * 3 for t in A], B, C), 64 * 128) == 64 * f0"),
    # --- normalization scale cross-check (part norm_scale): each edit must fail ONLY its assigned check
    ("normscale.std_scale_uses_mccrimmon_divisor", "math", "norm_scale",
     "N.standard_scale_<G8_std,C>=3_Q8_and_|G8_std|^2=8/81_at_the_canonical_triple",
     "g_std = scal(F(1, 128), g_raw)", "g_std = scal(F(1, 64), g_raw)"),
    ("normscale.mccrimmon_scale_uses_standard_divisor", "math", "norm_scale",
     "N.mccrimmon_scale_<G8_McCrimmon,C>=6_Q8_and_|G8_McCrimmon|^2=32/81_equals_2x_vector_4x_norm2",
     "g_mcc = scal(F(1, 64), g_raw)", "g_mcc = scal(F(1, 128), g_raw)"),
    ("normscale.canonical1_wrong_C_spectrum", "math", "norm_scale",
     "N.canonical1_Q128=512_|G8_std|^2=72_<G8_std,C>=12=3_Q8_and_G8x128==grad128",
     "Ci = [1, 0, -1] + [0] * 24", "Ci = [1, 0, -2] + [0] * 24"),
]
SLICE = "v = [Poly.var(i) for i in range(39)]\n    return"
PTS = ("(1, 1, 1), ", "(1, 1, 2), ", "(1, 2, 1), ", "(1, 2, 2), ", "(0, 1, 1), ", "(0, 1, 2), ", "(1, 0, 1), ", "(1, 0, 2), ", "(1, 1, 0), ", "(1, 2, 0)")
PTS_SRC = "pts = [" + "".join(PTS) + "]"
SWEEPS = [
    ("omit_each_of_the_286_triples", "triples", "T.index_set_is_all_286_triples", "enumerate(itertools.combinations(POINTS, 3))]",
     ["enumerate(itertools.combinations(POINTS, 3)) if n != %d]" % n for n in range(286)]),
    ("zero_each_of_the_39_slice_coordinates", "free_jordan", "C.Jordan_formula_domain_is_the_whole_39-variable_slice", SLICE,
     [SLICE.replace("\n", "\n    v[%d] = Poly()\n" % n) for n in range(39)]),
    ("omit_each_of_the_10_moduli_points", "moduli", "V.all_grading_frames_outside_the_base_are_visited", PTS_SRC,
     ["pts = [" + "".join(PTS[:n] + PTS[n + 1:]) + "]" for n in range(10)]),
]
# command-line regression cases: each invocation must be rejected cleanly with exit code 2,
# a usage message on stderr and no traceback
CLI_CASES = [
    ("guard.cli_unknown_flag_bogus", ["--only", "hygiene", "--bogus"]),
    ("guard.cli_repeated_conflicting_only", ["--only", "hygiene", "--only", "algebra"]),
    ("guard.cli_unknown_section_name", ["--only", "bad"]),
    ("guard.cli_missing_jobs_value", ["--jobs"]),
    ("guard.cli_ignored_input_flag", ["--only", "algebra", "--input", "fake-data.json"]),
]


def uncovered(src):
    """entries of EXPECTED_CHECKS to which no mutant is assigned"""
    tab = next(ast.literal_eval(n.value) for n in ast.parse(src).body
               if isinstance(n, ast.Assign) and getattr(n.targets[0], "id", "") == "EXPECTED_CHECKS")
    killers = {w for m in M for w in (m[3], m[3].split(" is ")[0].split(" ")[-1])}
    return [c for _, cs in tab for c, _ in cs if c not in killers], sum(len(cs) for _, cs in tab)


def child_flags():
    fl = ["-I", "-B"]
    if sys.flags.optimize:
        fl.append("-O")
    for w in sys.warnoptions:
        fl += ["-W", w]
    return fl


def run(path, extra):
    try:
        p = subprocess.run([sys.executable] + child_flags() + [path] + extra, capture_output=True, text=True, timeout=240)
    except subprocess.TimeoutExpired:
        return "timeout", "", []               # counted as crashed, never as killed
    return p.returncode, p.stderr, [ln for ln in p.stdout.splitlines() if ln.startswith("FAIL ")]


def classify(res, killer):
    rc, err, fails = res
    if rc == 0 and not err:
        return "survived", ""
    if rc == 1 and not err and fails:
        first = fails[0].split("  -- ")[0][5:].split(" [n=")[0]
        return ("killed" if first == killer else "misattributed"), first
    return "crashed", "rc=%s %s" % (rc, err.strip().splitlines()[-1] if err.strip() else "")


def main():
    with open(TARGET, encoding="utf-8") as fh:
        src = fh.read()
    workers = int(sys.argv[sys.argv.index("--workers") + 1]) if "--workers" in sys.argv else 6
    # every named mutant must use a strictly unique textual replacement: zero duplicate (old, new) pairs,
    # also across the sweeps (enforced programmatically below)
    pair_users = {}
    for m in M:
        pair_users.setdefault((m[4], m[5]), []).append(m[0])
    for name, part, killer, old, news in SWEEPS:
        for i, new in enumerate(news):
            pair_users.setdefault((old, new), []).append("%s#%d" % (name, i))
    dup_pairs = {p for p, users in pair_users.items() if len(users) > 1}
    todo = [(name, kind, part, killer, old, new) for name, kind, part, killer, old, new in M]
    for name, part, killer, old, news in SWEEPS:
        todo += [("%s#%d" % (name, i), "sweep", part, killer, old, new) for i, new in enumerate(news)]
    with tempfile.TemporaryDirectory() as tmp:
        def one(item):
            n, (name, kind, part, killer, old, new) = item
            if src.count(old) != 1 or old == new:
                return name, kind, part, killer, "invalid", "pattern count %d" % src.count(old)
            if (old, new) in dup_pairs:
                return name, kind, part, killer, "invalid", "duplicate textual replacement shared by %s" % (pair_users[(old, new)],)
            mut = src.replace(old, new)
            try:
                compile(mut, name, "exec")
            except SyntaxError:
                return name, kind, part, killer, "invalid", "syntax"
            path = os.path.join(tmp, "mutant_%03d.py" % n)
            with open(path, "w", encoding="utf-8") as out:
                out.write(mut)
            return (name, kind, part, killer) + classify(run(path, ["--only", part, "--failfast"]), killer)

        def cli_one(item):
            name, argv = item
            rc, err, fails = run(TARGET, argv)
            if rc == 2 and err and "Traceback" not in err:
                return name, "cli", "-", "exit code 2", "killed", "exit code 2"
            if rc == 0 and not err:
                return name, "cli", "-", "exit code 2", "survived", "accepted with rc=0"
            return name, "cli", "-", "exit code 2", "crashed", "rc=%s" % (rc,)
        with ThreadPoolExecutor(workers) as ex:
            base = ex.submit(run, TARGET, ["--jobs", "3"])
            rows = list(ex.map(one, enumerate(todo))) + list(ex.map(cli_one, CLI_CASES))
            base_ok = classify(base.result(), "")[0] == "survived"
    states = ("killed", "survived", "misattributed", "crashed", "invalid")
    single, sweep = [r for r in rows if r[1] != "sweep"], [r for r in rows if r[1] == "sweep"]
    cnt = {k: sum(r[4] == k for r in single) for k in states}
    swc = [{"sweep": s[0], "part": s[1], "assigned_check": s[2], "n": len(s[4]),
            "killed": sum(r[4] == "killed" for r in sweep if r[0].split("#")[0] == s[0])} for s in SWEEPS]
    print("BASELINE unmutated verifier passes in full: %s" % base_ok)
    for name, kind, part, killer, st, info in rows:
        if kind != "sweep" or st != "killed":
            print("%-13s %-5s %-58s [%s] %s%s" % (st.upper(), kind, name, part, info, "" if st == "killed" else "  (assigned: %s)" % killer))
    for s in swc:
        print("SWEEP %-40s %d/%d killed by %s" % (s["sweep"], s["killed"], s["n"], s["assigned_check"]))
    names = [r[0] for r in rows]
    miss, n_checks = uncovered(src)
    print("COVERAGE %d/%d checks have an assigned mutant%s" % (n_checks - len(miss), n_checks, "".join("\n  none for " + c for c in miss)))
    if dup_pairs:
        print("DUPLICATE textual replacements (forbidden): %s" % sorted(pair_users[p] for p in dup_pairs))
    ok = not miss and base_ok and not dup_pairs and cnt["killed"] == len(single) \
        and all(s["killed"] == s["n"] for s in swc) and len(set(names)) == len(names)
    print("SUMMARY %d mutants: %s; sweeps %d/%d" % (len(single), ", ".join("%d %s" % (cnt[k], k) for k in states),
                                                    sum(s["killed"] for s in swc), len(sweep)))
    if "--json" in sys.argv:
        with open(sys.argv[sys.argv.index("--json") + 1], "w", encoding="utf-8") as fh:
            json.dump({"baseline_passes": base_ok, "n_mutants": len(single), "counts": cnt, "all_killed": ok,
                       "checks_with_assigned_mutant": n_checks - len(miss), "n_checks": n_checks, "sweeps": swc,
                       "mutants": [{"name": a, "kind": k, "part": p, "assigned_check": q, "status": b, "first_failure": c}
                                   for a, k, p, q, b, c in single]}, fh, indent=1)
            fh.write("\n")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
