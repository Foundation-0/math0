#!/usr/bin/env python3
"""In-memory mutation test for verify_f4_glennie_reduction.py.

Every mutant is one unique textual replacement, piped to a fresh interpreter through stdin; nothing is
written to disk. Attribution is local to a group: only the group of the mutant is run, and the mutant is killed
if the exit code is 1, the first failing check of that group is the assigned one, and it fails with an assertion.
A failure by any other exception is counted separately and is not a kill.
Usage: mutate_f4_glennie_reduction.py [--jobs N] [--show]     Exit codes: 0 all killed, 1 not, 2 usage.
"""
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
TARGET = "verify_f4_glennie_reduction.py"

# (class, group, assigned check, old text, new text); class M = mathematics, W = workload, S = guard
MUTANTS = [
    # octonions, Jordan product, identities
    ("M", "O", "octonion_tables_agree_and_compose", "conj(k[i])) for i in range(3)])", "k[i]) for i in range(3)])"),
    ("M", "O", "octonion_tables_agree_and_compose", "cmul(conj(b), z[i])", "cmul(b, z[i])"),
    ("M", "O", "octonion_tables_agree_and_compose", "(1, 7, 6), (2, 5, 7)", "(1, 6, 7), (2, 5, 7)"),
    ("M", "O", "octonion_tables_agree_and_compose", "== 1 else -1), k", "== 2 else -1), k"),
    ("M", "O", "jordan_product_equals_matrix_oracle", "w = ocon(add(omul(x[j], y[k]), omul(y[j], x[k])))", "w = add(omul(x[j], y[k]), omul(y[j], x[k]))"),
    ("M", "O", "jordan_product_equals_matrix_oracle", "X[i] * Y[i] * (1 if i < 3 else 2)", "X[i] * Y[i] * (1 if i < 3 else 1)"),
    ("M", "O", "jordan_product_equals_matrix_oracle", "sa, sb = a[j] + a[k], b[j] + b[k]", "sa, sb = a[j] + a[i], b[j] + b[k]"),
    ("M", "O", "identities_equal_oracle_on_dense_triples", "    return sub(scal(2, trip), U4(x, U4(y, U4(z, m))))", "    return sub(scal(1, trip), U4(x, U4(y, U4(z, m))))"),
    ("M", "O", "identities_equal_oracle_on_dense_triples", "return sub(H8_128(a, b, c), H8_128(b, a, c))", "return add(H8_128(a, b, c), H8_128(b, a, c))"),
    ("M", "O", "identities_equal_oracle_on_dense_triples", "U4(x, U4(z, T2(x, y, U4(y, z)))))", "U4(x, U4(z, T2(x, y, U4(z, y)))))"),
    ("M", "O", "identities_equal_oracle_on_dense_triples", "    return ip(c, sub(U4(b, U4(a, w)), U4(a, U4(b, w))))", "    return ip(c, sub(U4(a, U4(b, w)), U4(b, U4(a, w))))"),
    ("M", "O", "identities_equal_oracle_on_dense_triples", "return sub(P(P(a, b), c), P(a, P(b, c)))", "return sub(P(P(a, c), b), P(a, P(b, c)))"),
    ("M", "O", "identities_equal_oracle_on_dense_triples", "a = self.lin(self.jor(self.jor(X, Y), Z), self.jor(self.jor(Z, Y), X))", "a = self.lin(self.jor(self.jor(X, Y), Z), self.jor(self.jor(Z, X), Y))"),
    ("M", "N", "control_1_unnormalised_Q_-4_norm_72", "CTRL1 = el((0, 0, 0), {2: 1}, {4: 1}, {7: 1})", "CTRL1 = el((0, 0, 0), {2: 1}, {4: 1}, {6: 1})"),
    ("M", "N", "control_1_unnormalised_Q_-4_norm_72", "need(o.tr(g, c) == 3 * q, \"<G8,C> = 3 Q8\")", "need(o.tr(g, c) == 6 * q, \"<G8,C> = 3 Q8\")"),
    ("M", "N", "control_1_normalised_Q_-4/27_norm_8/81", "R3INV = Surd(0, 0, Fr(1, 3))", "R3INV = Surd(0, 0, Fr(1, 2))"),
    ("M", "N", "control_1_normalised_Q_-4/27_norm_8/81", "3 * c * g + 6 * d * h", "2 * c * g + 6 * d * h"),
    ("M", "N", "control_2_unnormalised_Q_0_norm_40", "CTRL2 = el((0, 0, 0), {0: 1, 2: 1}, {0: 1, 4: 1}, {0: 1, 6: 1})", "CTRL2 = el((0, 0, 0), {0: 1, 2: 1}, {0: 1, 4: 1}, {0: 1, 7: 1})"),
    ("M", "N", "control_2_normalised_Q_0_norm_5/729", "R6INV = Surd(0, 0, 0, Fr(1, 6))", "R6INV = Surd(0, 0, 0, Fr(1, 3))"),
    ("M", "N", "free_ring_normalisation_and_vanishing", "return trip(uu(a, uu(b, c)), c, jor(a, b))", "return trip(uu(a, uu(b, c)), c, jor(a, b).scale(2))"),
    ("M", "O", "polynomial_powers_equal_binomial_expansions", "        r = ONE\n        for _ in range(n):", "        if n >= 6:\n            return NIL\n        r = ONE\n        for _ in range(n):"),
    ("M", "O", "polynomial_powers_equal_binomial_expansions", "            r = r * self\n", "            r = r * self if len(r) < 9 else r\n"),
    ("M", "O", "polarised_U_and_three_forms_of_Q8", "== scal(2, T2(A, B, C)), \"U_{X,Y}", "== T2(A, B, C), \"U_{X,Y}"),
    ("M", "O", "polarised_U_and_three_forms_of_Q8", "== 3 * q != 0, \"one third", "== 6 * q != 0, \"one third"),
    # reduction
    ("M", "F", "slot_twist_preserves_the_triple_form", "two = [omul(omul(ub, unit(i)), ub) for i in range(8)]", "two = [omul(omul(ub, unit(i)), u) for i in range(8)]"),
    ("M", "F", "real_rotation_is_an_automorphism", "y3 = add(scal(c * c, x3), scal(-s * s, ocon(x3)))", "y3 = add(scal(c * c, x3), scal(-s * s, x3))"),
    ("M", "F", "SU3_acts_by_automorphisms_fixing_H3(C)", "(0, 0), (0, 0), (0, -1)]]", "(0, 0), (0, 0), (0, 1)]]"),
    ("M", "F", "52_derivations_span_f4", "[(3, j) for j in range(4, 11)]", "[(3, j) for j in range(3, 10)]"),
    ("M", "F", "stabilisers_C_alone_and_C_simple", "\"three slots, real\": (14, [(1, 2, 1)", "\"three slots, real\": (14, [(1, 2, {0: 1, 1: 1})"),
    ("M", "F", "stabilisers_C_alone_and_C_simple", "(dg(1, 1, -2), 36), (ID, 52)):", "(dg(1, 2, -3), 36), (ID, 52)):"),
    ("M", "F", "stabilisers_C_alone_and_C_simple", "GENERIC_B = {52: 28, 36: 14, 28: 8, 21: 3,", "GENERIC_B = {52: 28, 36: 14, 28: 8, 21: 0,"),
    ("M", "F", "stabilisers_C_double_every_row", "\"V=0 S=0\": (36, [((1, 1, 7), 0, 0, 0, 0)])", "\"V=0 S=0\": (28, [((1, 1, 7), 0, 0, 0, 0)])"),
    ("M", "F", "stabilisers_C_double_every_row", "\"V=0 S!=0\": (21,", "\"V=0 S!=0\": (14,"),
    ("M", "F", "stabilisers_C_double_every_row", "\"V!=0 S=0\": (28,", "\"V!=0 S=0\": (21,"),
    ("M", "F", "stabilisers_C_double_every_row", "\"aligned\": (21, [((1, 4, 7), 2, 1, 2, 0)", "\"aligned\": (14, [((1, 4, 7), 2, 1, 2, 0)"),
    ("M", "F", "stabilisers_C_double_every_row", "\"not aligned\": (14, [((1, 4, 7), 2, 1, 3, 0)", "\"not aligned\": (14, [((1, 4, 7), 2, 1, 2, 0)"),
    ("M", "F", "stabilisers_C_double_every_row", "return \"not aligned\" if alignment(d, s, t, u, v) else \"aligned\"", "return \"not aligned\""),
    ("M", "F", "stabilisers_C_double_every_row", "return v * v * y * y + x * x", "return x * x"),
    ("M", "F", "alignment_witnesses_21_3_and_14_0", "((2, (21, 3)), (3, (14, 0)))", "((2, (14, 0)), (3, (14, 0)))"),
    ("M", "F", "alignment_witnesses_21_3_and_14_0", "[[1, 2], [-2, 1]], [[1, 2], [2, 4]], [1, 2]", "[[1, 2], [-2, 1]], [[1, 3], [3, 4]], [1, 2]"),
    ("M", "F", "alignment_criterion_identity_and_sweep", "inner = (d1 - d2) * (t * t - s * s) + s * t * u * 4", "inner = (d1 - d2) * (t * t - s * s) + s * t * u * 2"),
    ("M", "F", "stabilisers_C_scalar_by_spectrum_of_A", "el((1, 4, 9), 6, 3, 2)]", "el((1, 4, 9), 6, 3, 1)]"),
    ("M", "F", "both_signs_of_Re_det_on_an_open_set", "cmul((-w[\"dr\"], w[\"di\"]), (w[\"dr\"], -w[\"di\"]))", "cmul((w[\"dr\"], -w[\"di\"]), (w[\"dr\"], -w[\"di\"]))"),
    ("M", "F", "both_signs_of_Re_det_on_an_open_set", "for g in INV[:9] + [\"di\"]]", "for g in INV[:9] + [\"dr\"]]"),
    ("M", "F", "rank_strata_of_M_B_stabilisers_8_3_0_0", "((2,), (2,), (2, 3)), ((2,), (4,), (2, 5))", "((2,), (4,), (2, 3)), ((2,), (4,), (2, 5))"),
    ("M", "F", "rank_strata_of_M_B_stabilisers_8_3_0_0", "t = t + G[i][i][0] * G[j][j][0] - sq(G[i][j])", "t = t + G[i][i][0] * G[j][j][0] + sq(G[i][j])"),
    ("M", "F", "SU3_acts_by_automorphisms_fixing_H3(C)", "            for a, b in zip(M[i], M[j]):\n                t = cadd(t, cmul(a, conj(b)))", "            for a, b in zip(M[i], M[j]):\n                t = cadd(t, cmul(a, b))"),
    ("M", "F", "gram_syzygy_and_e2_as_cofactor_norm", "cross(M[(i + 1) % 3], M[(i + 2) % 3])), NIL)", "cross(M[(i + 1) % 3], M[0])), NIL)"),
    ("M", "F", "gram_syzygy_and_e2_as_cofactor_norm", "need(sq(d) == cdet(G)[0]", "need(d[0] * d[0] == cdet(G)[0]"),
    ("M", "F", "slice_is_transverse_54=44+10", "for i in (0, 1, 2, 3, 11, 19, 20)]", "for i in (0, 1, 2, 3, 11, 19, 21)]"),
    # the vector G8
    ("M", "P", "Q8_slice_factorisation", "DELTA * STV * cdet(rows(SB))[1] * 256)", "DELTA * STV * cdet(rows(SB))[0] * 256)"),
    ("M", "P", "Q8_slice_factorisation", "STV = V[\"s\"] * V[\"t\"] * V[\"v\"]", "STV = V[\"s\"] * V[\"t\"] * V[\"u\"]"),
    ("M", "R", "Q8_cyclic_alternating_and_shear_invariant", "need(Q8_128(SBT, SA, SC) == -q", "need(Q8_128(SBT, SA, SC) == q"),
    ("M", "R", "Q8_cyclic_alternating_and_shear_invariant", "sh = add(SBT, scal(V[\"tau\"], SA)", "sh = add(SBT, scal(V[\"tau\"], SBT)"),
    ("M", "P", "G8_is_the_gradient_of_Q8_in_the_rolled_gauge", "g[i] * (1 if i < 3 else 2) == partial(q, name)", "g[i] * (2 if i < 3 else 4) == partial(q, name)"),
    ("M", "P", "G8_is_the_gradient_of_Q8_in_the_rolled_gauge", "    return G8_128(SC, SA, SB)", "    return G8_128(SA, SC, SB)"),
    ("M", "P", "vector_norm_product_formula", "want = DELTA ** 2 * STV ** 2 * e2_gram(gram(rows(SB))) * (2 * 128 * 128)", "want = DELTA ** 2 * STV ** 2 * e2_gram(gram(rows(SB))) * (8 * 128 * 128)"),
    ("M", "R", "G8_pairings_3Q8_with_C_and_0_with_I_A_B", "need(ip(g, SC) == q * 3, \"C\")", "need(ip(g, SC) == q * 6, \"C\")"),
    ("M", "G", "certificate_spectral_factor", "need(n ** 3 * 4 - d * d ==", "need(n ** 3 * 3 - d * d =="),
    ("M", "G", "certificate_three_slot_factor", "need((e ** 3 - x * y * w * 27) * 2 == sos)", "need((e ** 3 - x * y * w * 26) * 2 == sos)"),
    ("M", "G", "certificate_three_slot_factor", "+ w * (x - y) ** 2) * 6)", "+ w * (x - y) ** 2) * 3)"),
    ("M", "G", "certificate_gram_factor", "need((e1 * e1 - e2 * 3) * 2 == sos)", "need((e1 * e1 - e2 * 4) * 2 == sos)"),
    ("M", "G", "certificate_assembly_8/81", "a ** 3 * (b ** 3 - p * 27) * e * 24", "a ** 3 * (b ** 3 - p * 27) * e * 12"),
    ("M", "G", "scalar_bound_4/27_follows_from_vector_bound", "need(Fr(8, 81) * 2 * Fr(1, 9)", "need(Fr(32, 81) * 2 * Fr(1, 9)"),
    ("M", "G", "equality_circle_of_orbits", "{2: 1}, {4: 1}, {6: phase[0], 7: -phase[1]})", "{2: 1}, {4: 1}, {6: phase[0], 7: phase[1]})"),
    ("M", "G", "equality_circle_of_orbits", "    for f in PHASES:", "    for f in PHASES[:1] * 7:"),
    ("M", "G", "equality_circle_of_orbits", "(Fr(3, 5), Fr(4, 5)), (Fr(-5, 13)", "(Fr(3, 5), Fr(3, 5)), (Fr(-5, 13)"),
    ("M", "G", "colour_determinant_is_-2_Re_det_M", "cdet(rows(X))[0] * (-12))", "cdet(rows(X))[1] * (-12))"),
    ("M", "G", "second_critical_value_2/27_is_a_saddle", "== Fr(2, 27))\n    e = ", "== Fr(8, 81))\n    e = "),
    ("M", "G", "second_critical_value_2/27_is_a_saddle", "ONE + e * 2 - e * e * 3", "ONE - e * 2 - e * e * 3"),
    ("M", "G", "gram_determinant_bounds", "Fr(nsq(G8_128(A, B, C)), 128 ** 2) * 2592 <= d2 * d3 ** 2", "Fr(nsq(G8_128(A, B, C)), 128 ** 2) * 2592 <= d2 ** 2 * d3"),
    ("M", "G", "gram_determinant_bounds", "need(Fr(Q8_128(a, b, c), 128) ** 2 * 23328 == d3 ** 3, \"sharp\")", "need(Fr(Q8_128(a, b, c), 128) ** 2 * 23329 == d3 ** 3, \"sharp\")"),
    ("M", "G", "G8_unchanged_by_allowed_shears_only", "need(G8_128(add(A, scal(2, B), ID), B, C) == g", "need(G8_128(add(A, scal(2, C), ID), B, C) == g"),
    ("M", "G", "G8_unchanged_by_allowed_shears_only", "need(G8_128(A, add(B, C), C) != g", "need(G8_128(A, add(B, A), C) != g"),
    ("M", "G", "singular_gram_matrices", "(A, B, add(A, scal(2, B), ID))", "(A, B, add(A, scal(2, C), ID))"),
    ("M", "G", "rank_two_bound_needs_the_norm_factor", "half(a) ** 3 * half(b) ** 3 * half(c) ** 2", "1"),
    ("M", "G", "rank_two_bound_needs_the_norm_factor", "need(raw == 8 and raw > Fr(2, 27)", "need(raw == Fr(2, 27)"),
    ("M", "R", "standard_gauge_eigenvalue_dependence", "dk = (c[k] - c[i]) * (c[k] - c[j])", "dk = (c[k] - c[i]) * (c[i] - c[j])"),
    # benchmarks
    ("M", "B9r", "G9_gauge_CAB_34482", "dr = mx % 2", "dr = 0"),
    ("M", "B8r", "G8_rolled_gauge_2736_to_171", "w = h.get(a, 0) - c * b", "w = h.get(a, 0) + c * b"),
    ("M", "B8r", "G8_rolled_gauge_2736_to_171", "ROLL, \"CAB\", 2736, 171, 15, 14", "STD, \"CAB\", 2736, 171, 15, 14"),
    ("M", "B9b", "G9_gauge_BCA_34482", "BACK = lambda a, b, c: (b, c, a)", "BACK = lambda a, b, c: (a, b, c)"),
    ("M", "B9b", "G9_gauge_BCA_34482", "G9_128, BACK, \"BCA\"", "G9_128, STD, \"BCA\""),
    ("M", "B9b", "G9_gauge_BCA_34482", "for x in label])) != 0", "for x in \"CAB\"])) != 0"),
    ("M", "B9r", "G9_gauge_CAB_34482", "ROLL = lambda a, b, c: (c, a, b)", "ROLL = lambda a, b, c: (a, b, c)"),
    ("M", "B8", "G8_standard_gauge_1696176_to_34830", "G8_128, STD, \"ABC\", 1696176", "G8_128, MID, \"ABC\", 1696176"),
    ("M", "B9", "G9_standard_gauge_1681008_to_34482", "G9_128, STD, \"ABC\", 1681008", "G8_128, STD, \"ABC\", 1681008"),
    ("M", "B9b", "G9_gauge_BCA_34482", "G9_128, BACK, \"BCA\", None", "G8_128, BACK, \"BCA\", None"),
    ("M", "BA", "associator_902064_raw_to_463_to_243", "g31r=G[2][0][0], g31i=G[2][0][1]", "g31r=G[2][0][0], g31i=G[0][2][1]"),
    ("M", "BA", "associator_transverse_middle_1019_to_469", "MID = lambda a, b, c: (a, c, b)", "MID = lambda a, b, c: (a, b, c)"),
    ("M", "BA", "raw_size_bounds_and_SOS_basis", "comb(32, 6) ** 2 * comb(30, 4) ==", "comb(32, 6) ** 2 * comb(30, 3) =="),
    # spectral collisions
    ("M", "S", "block_space_N_has_nine_separate_axes", "], V[third]), 0, 0, {i: e * eta[i + 1] for i in range(8)})", "], V[third]), 0, 0, {i: e * eta[1] for i in range(8)})"),
    ("M", "S", "block_space_N_has_nine_separate_axes", "0, 0, {i: e * eta[i + 1] for i in range(8)})", "0, 0, {0: e * eta[1]})"),
    ("M", "S", "block_space_N_has_nine_separate_axes", "[0, 1, 2, 0, 1, 1, 0, 1, 3]", "[2, 0, 0, 0, 0, 0, 0, 0, 0]"),
    ("M", "S", "transverse_order_at_a_collision", "q * q * g, 2)):", "q * q * g, 0)):"),
    ("M", "S", "scalar_locus_continuation", "near_collision(eta, \"nA\")", "near_collision(eta, \"nB\")"),
    ("M", "S", "scalar_locus_continuation", "need(stab(dg(1, 1, -2)) == 36 and stab(ID) == 52", "need(stab(dg(1, 1, -2)) == 36 and stab(ID) == 36"),
    ("M", "S", "zero_polynomial_has_no_multiplicity", "    need(bool(p), \"the zero polynomial has no lowest order\")\n", "    if not p:\n        return 0\n"),
    ("M", "S", "residual_kernel_after_known_divisibility", "need(deg + 1 - rank_exact(ev) == max(0, deg - 2), f\"m =", "need(deg + 1 - rank_exact(ev) == deg, f\"m ="),
    ("M", "S", "residual_kernel_after_known_divisibility", "need(f(A, B, dg(3, 2, -5)) != 0", "need(f(A, B, dg(3, 0, -3)) != 0"),
    ("M", "S", "residual_kernel_after_known_divisibility", "((a - b) * (a - c) * (b - c)) ** m", "((a - b) * (b - c) * (b - c)) ** m"),
    ("M", "S", "invariant_restrictions_can_have_a_smaller_kernel", "for e in (ev, sym + ev)]", "for e in (ev, ev)]"),
    ("M", "S", "invariant_restrictions_can_have_a_smaller_kernel", "+ Q8_128(a, b, c) * ip(P(y, y), y) * Fr(1, 128 * 162)", "+ Q8_128(a, b, c) ** 2 * Fr(1, 128 ** 2)"),
    ("M", "S", "block_space_N_has_nine_separate_axes", "{i: e * eta[i + 1] for i in range(8)})", "{i: 1 + e * eta[i + 1] for i in range(8)})"),
    ("M", "S", "block_space_N_has_nine_separate_axes", "V[\"nA\"] - e * eta[0], V[third])", "V[\"nC\"] - e * eta[0], V[third])"),
    ("M", "S", "transverse_order_at_a_collision", "(n * n * n * 2 - k * k * 3)", "(n * n * n * 2 - k * k * 2)"),
    ("M", "S", "R_closed_form_with_double_collisions", "== DELTA ** 2 * STV ** 2 * cdet(rows(SB))[0] * (-512)", "== DELTA ** 2 * STV ** 2 * cdet(rows(SB))[1] * (-512)"),
    ("M", "S", "discriminant_equals_Delta_squared", "need(disc(SC) == DELTA ** 2 * 729)", "need(disc(SC) == DELTA ** 2 * 730)"),
    ("M", "S", "residual_factor_with_genuine_eigenvalue_dependence", "(el((0, 0, 0), 1, 2, {1: 1}), colour((0, 1)))]", "(el((0, 0, 0), 1, 1, {1: 1}), colour((0, 1)))]"),
    ("M", "S", "counterexample_a_norm_maximal_at_a_collision", "A, B, C = CAN_C, CAN_A, colour((1, 0))", "A, B, C = CAN_C, CAN_A, colour((0, 1))"),
    ("M", "S", "spin1_labels_determine_a_form_modulo_c1c2c3", "need(kernel == max(0, deg - 2)", "need(kernel == max(0, deg - 1)"),
    ("M", "S", "counterexample_b_spin1_supremum_below_general", "k * k * 3 - ONE", "k * k * 2 - ONE"),
    ("M", "S", "counterexample_b_spin1_supremum_below_general", "h = Surd(0, 0, Fr(1, 4))", "h = Surd(0, 0, Fr(1, 3))"),
    # transfer to G9
    ("M", "U", "G9_from_gradients_of_Q8", "P(SBT, G8_128(SC, SA, SBT))), P(SC,", "P(SBT, G8_128(SA, SC, SBT))), P(SC,"),
    ("M", "U", "G9_pairings_with_all_words_of_degree_at_most_2", "return sub(H9_128(a, b, c), H9_128(b, a, c))", "return sub(H9_128(a, b, c), H9_128(b, c, a))"),
    ("M", "U", "G9_pairings_with_all_words_of_degree_at_most_2", "\"CC\": 1, \"AB\": 3", "\"CC\": 3, \"AB\": 3"),
    ("M", "U", "G9_pairings_with_all_words_of_degree_at_most_2", "[X[0], X[1], -X[0] - X[1]]", "[X[0], X[1], X[0] - X[1]]"),
    ("M", "U", "G9_pairings_with_all_words_of_degree_at_most_2", "word[pair[0]], word[pair[1]]", "word[pair[0].replace(\"B\", \"A\")], word[pair[1]]"),
    ("M", "U", "G9_pairings_with_all_words_of_degree_at_most_2", "for pair, w in QUADRATIC.items():", "for pair, w in [*list(QUADRATIC.items())[:5], (\"AC\", 2)]:"),
    ("M", "T", "common_zeros_and_separating_points_of_Q8_and_G9", "(CAN_A, CTRL2, CAN_C, 128)", "(CAN_A, CAN_A, CAN_C, 128)"),
    ("M", "T", "common_zeros_and_separating_points_of_Q8_and_G9", "need(Q8_128(a, b, c) == 0 and not any(G9_128(a, b, c)), \"diag", "need(Q8_128(a, b, c) == 0 and any(G9_128(a, b, c)), \"diag"),
    ("M", "T", "G9_contraction_suprema_8/9_and_8/27_attained", "need(ip(g, sqr(C)) == Fr(8, 27))", "need(ip(g, sqr(C)) == Fr(8, 9))"),
    ("M", "T", "G9_is_SL2_but_not_SL3_invariant", "need(defect == scal(-6,", "need(defect == scal(6,"),
    ("M", "T", "G9_norm_is_not_a_product_in_any_gauge", "(G8_128, ROLL, True)", "(G8_128, ROLL, False)"),
    ("M", "T", "G9_norm_is_not_a_product_in_any_gauge", "(G9_128, STD, False)", "(G9_128, STD, True)"),
    ("M", "T", "G9_survives_where_the_determinant_product_vanishes", "real = el((1, 2, -3), 1, 2, 1)", "real = el((1, 2, -3), 1, 2, {1: 1})"),
    ("M", "T", "each_term_of_G9_reaches_its_norm_bound", "need(Fr(nsq(P(X, g)), 4 * 128 ** 2 * w) == Fr(8, 81))", "need(Fr(nsq(P(X, g)), 4 * 128 ** 2 * w) == Fr(32, 81))"),
    ("M", "T", "G9_rational_witness_just_below_v", "{3: 56, 5: -56, 7: -547}", "{3: 56, 5: -56, 7: -540}"),
    ("M", "T", "G9_rational_witness_just_below_v", "(50053 + 95489 * lo)", "(50053 + 95488 * lo)"),
    # transfer to the associator
    ("M", "A", "associator_norm_as_commutator_plus_colour_term", "Kb = [[conj(z) for z in r] for r in K]", "Kb = K"),
    ("M", "A", "commutator_norm_and_killing_trace", "== PAIR_SUM * 24)", "== PAIR_SUM * 12)"),
    ("M", "A", "certificate_eigenvalue_spread", "== m * m * 3, \"2 sum", "== m * m * 2, \"2 sum"),
    ("M", "A", "associator_equality_circle", "A, C, n = el((0, 0, 0), 0, 1, 0), CAN_C, 0", "A, C, n = el((0, 0, 0), 1, 0, 0), CAN_C, 0"),
    ("M", "A", "associator_equality_circle", "need(stab(A, B, C) == 21", "need(stab(A, B, C) == 14"),
    ("M", "A", "associator_gram_bound_on_dense_triples", "nsq(assoc4(A, B, C)), 16) * 4 < rhs", "nsq(assoc4(A, B, C)), 16) * 400 < rhs"),
    ("M", "A", "maximiser_sits_on_the_most_degenerate_stratum", "[Fr(1, 2), 0, Fr(1, 2), 2, 0]", "[Fr(1, 2), 0, Fr(1, 2), 2, 2]"),
    ("M", "A", "maximiser_sits_on_the_most_degenerate_stratum", "for m in red.d} == {0, 1}", "for m in red.d} == {1}"),
    ("M", "A", "universal_equality_cases", "add(scal(5, A), C, scal(4, ID))", "add(scal(5, A), CAN_A, scal(4, ID))"),
    ("M", "A", "universal_equality_cases", "iK = el((0, 0, 0), 0, {1: 2}, 0)", "iK = el((0, 0, 0), 0, {0: 2}, 0)"),
    ("M", "C", "trace_form_of_derivations_52x351", "need(tr == 12 * T[x]", "need(tr == 8 * T[x]"),
    ("M", "C", "sectional_form_and_second_proof_of_the_associator_bound", "== sectional4(SA, SC) * 12", "== sectional4(SA, SC) * 8"),
    ("M", "C", "sectional_form_and_second_proof_of_the_associator_bound", "Fr(sectional4(A, C), 2) <= Fr(", "Fr(sectional4(A, C) * 100, 2) <= Fr("),
    ("M", "L", "dimensions_1_26_324_2652_and_273", "weyl_dimension((3, 1, 1, 1)) == 273", "weyl_dimension((4, 2, 2, 0)) == 273"),
    ("M", "L", "wedge_vanishes_at_collisions_and_spans_273", "y = traceless(P(x, x))", "y = traceless(P(x, dg(1, 2, 3)))"),
    # shortened work
    ("W", "O", "jordan_product_equals_matrix_oracle", "        for j in range(i, 27):\n            need(scal(2,", "        for j in range(i, 26):\n            need(scal(2,"),
    ("W", "F", "slot_twist_preserves_the_triple_form", "            for k in range(8):\n                got", "            for k in range(7):\n                got"),
    ("W", "F", "SU3_acts_by_automorphisms_fixing_H3(C)", "return 2 + automorphism(lambda X: act(X, SU3))", "return 2"),
    ("W", "P", "G8_is_the_gradient_of_Q8_in_the_rolled_gauge", "for i, name in enumerate(COORD):", "for i, name in enumerate(COORD[1:]):"),
    ("W", "G", "equality_circle_of_orbits", "    for f in PHASES:", "    for f in PHASES[:4]:"),
    ("W", "G", "gram_determinant_bounds", "    for _k in range(6):", "    for _k in range(5):"),
    ("W", "S", "spin1_labels_determine_a_form_modulo_c1c2c3", "for deg in range(1, 10):", "for deg in range(1, 9):"),
    ("W", "U", "G9_from_gradients_of_Q8", "for a, b in zip(got, want):", "for a, b in zip(got[:20], want):"),
    ("W", "A", "associator_gram_bound_on_dense_triples", "    for _k in range(10):", "    for _k in range(1):"),
    ("W", "B8r", "G8_rolled_gauge_2736_to_171", "    for seed in (31, 32):", "    for seed in (31,):"),
    ("W", "F", "stabilisers_C_double_every_row", "        for d, s, t, u, v in pts:", "        for d, s, t, u, v in pts[:1]:"),
    # guards
    ("S", "O", "worker_count_parser", "text.isascii() and text.isdigit()", "text.isdigit()"),
    ("S", "O", "worker_count_parser", "    except ValueError:\n        return None\n    return n if", "    except KeyError:\n        return None\n    return n if"),
    ("S", "O", "guards_reject_false_conditions_and_wrong_counts", "    if not cond:\n        raise Bad(msg)", "    if not cond:\n        pass"),
    ("S", "O", "guards_reject_false_conditions_and_wrong_counts", "    if got != items:\n", "    if got is None:\n"),
    ("S", "N", "manifest", "@check(\"N\", \"control_2_unnormalised_Q_0_norm_40\", 3)\n", ""),
    ("S", "G", "manifest", "@check(\"G\", \"equality_circle_of_orbits\", 8)", "@check(\"G\", \"equality_circle_of_orbits\", 6)"),
    ("S", "A", "manifest", "    \"A.certificate_eigenvalue_spread:3\",\n", ""),
]

# (arguments, expected exit code, text that must occur in stdout)
CLI = [(["--bogus"], 2, ""), (["--only", "ZZ"], 2, ""), (["--only"], 2, ""), (["--jobs", "0"], 2, ""), (["--jobs", "\u00b2"], 2, ""),
       (["--jobs", "\u0663"], 2, ""), (["--jobs", "9" * 5000], 2, ""),
       (["--jobs", "1", "--jobs", "1"], 2, ""), (["--only", "A"], 0, "PARTIAL RUN of group A, not a certificate")]


def flags():
    out = []
    if sys.flags.isolated:
        out.append("-I")
    if sys.flags.dont_write_bytecode:
        out.append("-B")
    out += ["-O"] * sys.flags.optimize
    for w in sys.warnoptions:
        out += ["-W", w]
    return out


def execute(source, args):
    p = subprocess.run([sys.executable, *flags(), "-", *args], input=source, capture_output=True, text=True,
                       timeout=300, cwd=HERE)
    return p.returncode, p.stdout, p.stderr


def first_failure(text):
    """(check, kind) of the first failure line; kind is "assertion" or "exception"."""
    for line in text.split("\n"):
        if line.startswith("FAIL manifest"):
            return "manifest", "assertion"
        if line.startswith("FAIL "):
            name, kind = line[5:].split(": ")[:2]
            return name.split(".", 1)[1], kind.split(" ")[0]
    return None, None


def positive(text):
    """A positive integer in ASCII digits, or None."""
    try:
        n = int(text) if text.isascii() and text.isdigit() else 0
    except ValueError:
        return None
    return n if n > 0 else None


def main(argv):
    jobs, show, i, seen = min(4, os.cpu_count() or 1), False, 0, set()
    while i < len(argv):
        a = argv[i]
        if a in seen or a not in ("--jobs", "--show"):
            print(f"usage error: {a}", file=sys.stderr)
            return 2
        seen.add(a)
        if a == "--show":
            show = True
        else:
            i += 1
            jobs = positive(argv[i]) if i < len(argv) else None
            if jobs is None:
                print("usage error: --jobs needs a positive integer", file=sys.stderr)
                return 2
        i += 1
    with open(os.path.join(HERE, TARGET), encoding="utf-8") as f:
        source = f.read()
    for k, m in enumerate(MUTANTS):
        if source.count(m[3]) != 1 or m[3] == m[4]:
            print(f"INVALID M{k + 1:03d}: the old text occurs {source.count(m[3])} times: {m[3][:70]!r}")
            return 1
    rc, listing, _e = execute(source, ["--list"])
    known = {x.rsplit(":", 1)[0] for x in listing.split()}
    missing = known - {f"{m[1]}.{m[2]}" for m in MUTANTS}
    if rc or not known or missing:
        print(f"INVALID: checks without a mutant: {sorted(missing)}")
        return 1
    groups = sorted({m[1] for m in MUTANTS})

    def attempt(m):
        return execute(source.replace(m[3], m[4]), ["--jobs", "1", "--only", m[1]])

    with ThreadPoolExecutor(jobs) as pool:
        base = list(pool.map(lambda g: execute(source, ["--jobs", "1", "--only", g]), groups))
        cli = list(pool.map(lambda c: execute(source, c[0]), CLI))
        res = list(pool.map(attempt, MUTANTS))
    good = True
    for g, (rc, out, err) in zip(groups, base):
        ok = rc == 0 and not err and first_failure(out)[0] is None
        good &= ok
        print(f"{'ok  ' if ok else 'BAD '} baseline group {g}")
    for (args, want, text), (rc, out, err) in zip(CLI, cli):
        ok = rc == want and text in out and "Traceback" not in err and bool(err) == (want == 2)
        good &= ok
        print(f"{'ok  ' if ok else 'BAD '} command line {ascii(' '.join(args))[:40]} -> {rc}")
    killed = survived = wrong = other = 0
    for k, (m, (rc, out, err)) in enumerate(zip(MUTANTS, res)):
        seen_at, kind = first_failure(out)
        if rc == 0:
            survived += 1
            state = "SURVIVED"
        elif rc != 1 or seen_at != m[2]:
            wrong += 1
            state = f"MISATTRIBUTED (exit {rc}, first failure {seen_at}, {err.strip()[-120:]})"
        elif kind != "assertion":
            other += 1
            state = "EXCEPTION"
        else:
            killed += 1
            state = "killed"
        print(f"{state} M{k + 1:03d} {m[0]} {m[1]}.{m[2]}")
        if show:
            print(f"    - {m[3]!r}\n    + {m[4]!r}")
    kinds = {c: sum(m[0] == c for m in MUTANTS) for c in "MWS"}
    covered = len({(m[1], m[2]) for m in MUTANTS if m[2] != "manifest"})
    print(f"mutants {len(MUTANTS)} (mathematics {kinds['M']}, workload {kinds['W']}, guard {kinds['S']}): "
          f"killed {killed}, survived {survived}, misattributed {wrong}, killed only by an exception {other}; checks with a mutant {covered}")
    good = good and killed == len(MUTANTS)
    print("ALL KILLED" if good else "FAILED")
    return 0 if good else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
