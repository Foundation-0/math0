#!/usr/bin/env python3
"""Mutation suite for verify_equiangular.py.

Each mutant is one exact textual substitution (the old text must occur exactly once).  It is
killed only if the verifier exits non-zero AND its first failing check is the assigned one.
Mutants exist only in memory: each source text is sent through a pipe to a fresh interpreter, which
compiles and runs it as __main__.  No file or directory is created, so a read-only system is enough.
Run:  python3 -I -B mutate_equiangular.py      (no options; any argument is rejected with exit 2)
"""
import argparse
import json
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
G = "manifest_guard"
MUTANTS = [
    # --- source discipline
    ("lint-float", "    count, last = 0, 0", "    count, last = 0, int(0 * 1.0)", "source_lint"),
    ("lint-complex-literal", "    count, last = 0, 0", "    count, last = 0, 0 if 1j else 0", "source_lint"),
    ("lint-complex-call", "    count, last = 0, 0", "    count, last = 0, 0 if complex(1, 1) else 0", "source_lint"),
    ("lint-negative-power", "KNOWN_5 = {", "UNUSED = 2 ** -1\nKNOWN_5 = {", "source_lint"),
    ("lint-variable-power", "KNOWN_5 = {", "UNUSED = [2 ** k for k in (0, 1)]\nKNOWN_5 = {", "source_lint"),
    ("lint-pow-call", "KNOWN_5 = {", "UNUSED = pow(2, -1)\nKNOWN_5 = {", "source_lint"),
    ("lint-truediv-import", "import json\n", "import json\nfrom operator import truediv\n", "source_lint"),
    ("lint-inexact-import", "from math import comb, gcd, isqrt", "from math import comb, gcd, isqrt, sqrt", "source_lint"),
    ("inexact-case-key", "log.case(d, n, m, delta)", "log.case(d, n, m, json.loads(\"1.5\"))", "first_order_1_7"),
    ("lint-div", "    count, last = 0, 0", "    count, last = 0, int(0 / 1)", "source_lint"),
    ("lint-assert", "    r = 0\n    for c in p:", "    r = 0\n    assert r == 0\n    for c in p:", "source_lint"),
    # --- matrix lemmas
    ("charpoly-sign", "out.append(-sum(aux[i][i] for i in range(n)) // k)", "out.append(sum(aux[i][i] for i in range(n)) // k)", "lemma_type2"),
    ("type2-strength", "% ipow(2, i - n % 2) == 0", "% ipow(2, i) == 0", "lemma_type2"),
    ("type2-shift-even", "chi = char_poly(shifted(s, 7))", "chi = char_poly(shifted(s, 6))", "lemma_type2"),
    ("seidel-entry", "s[i][j] = s[j][i] = -1 if (bits >> k) & 1 else 1", "s[i][j] = s[j][i] = 0 if (bits >> k) & 1 else 1", "lemma_type2"),
    ("parity-drop-degree", "(m0[i][j] // 2 - al - deg[i] - deg[j]) % 2", "(m0[i][j] // 2 - al - deg[i]) % 2", "lemma_even_parity"),
    ("parity-f1", "(m1[i][j] // 2 - (a - al) - deg[i] - deg[j]) % 2", "(m1[i][j] // 2 - (a - al)) % 2", "lemma_even_parity"),
    ("parity-diag-class", "bits = [(cube[i] // 4 + deg[i]) % 2 for", "bits = [(cube[i] // 4) % 2 for", "lemma_even_parity"),
    ("parity-alpha", "al = Fr(n - 1 - a * c, 2)", "al = Fr(n + 1 - a * c, 2)", "lemma_even_parity"),
    ("euler-no-switch", "flip = [d % 2 for d in degrees(s)]", "flip = [0 for d in degrees(s)]", "lemma_odd_congruence"),
    ("kappa-value", "kappa0 = n - 1 - a * c", "kappa0 = n + 1 - a * c", "lemma_odd_congruence"),
    ("kappa-one-value", "kappa1 = 2 * a - kappa0", "kappa1 = 2 * a + 2 - kappa0", "lemma_odd_congruence"),
    ("irrational-graph", "if i // 4 == j // 4:", "if i // 2 == j // 2:", "irrational_example"),
    ("kappa-modulus", "(v - kappa0) % 4 == 0", "(v - kappa0) % 8 == 0", "lemma_odd_congruence"),
    # --- classification of exceptional factors
    ("degree-bound-even", "top = int(delta) if lead == 1", "top = int(delta) - 1 if lead == 1", "lemma_low_defect"),
    ("degree-bound-odd", "else int(delta + Fr(7, 5))\n    return factors_up_to", "else int(delta)\n    return factors_up_to", "lemma_low_defect"),
    ("degree-bound-hermite", "else int(delta + Fr(7, 5))) + 1):", "else int(delta)) + 1):", "lemma_low_defect"),
    ("box-too-small", "square = (lead * comb(k, j)) ** 2 * ipow(mean, j)", "square = comb(k, j) * mean", "lemma_low_defect"),
    ("root-one-allowed", "if evaluate(coeffs, 0) != 0 and evaluate(coeffs, 1) != 0:", "if evaluate(coeffs, 0) != 0:", "lemma_low_defect"),
    ("real-rootedness-off", "return distinct == (len(p) - 1) - (len(chain[-1]) - 1)", "return distinct >= (len(p) - 1) - (len(chain[-1]) - 1) - 2", "lemma_low_defect"),
    ("sturm-sign", "chain.append(primitive([-c for c in a]))", "chain.append(primitive([c for c in a]))", "lemma_low_defect"),
    ("hermite-order", "s = [k]\n", "s = [k + 1]\n", "lemma_low_defect"),
    ("hermite-root-one", "if p[-1] != 0 and sum(p) != 0 and", "if p[-1] != 0 and", "lemma_low_defect"),
    ("histogram-pin", "(0, 2, 3, 20, 14, 4, 1)", "(0, 2, 3, 21, 13, 4, 1)", "lemma_low_defect"),
    ("trace-range", "for s1 in range(-lead * reach, lead * reach + 1):", "for s1 in range(0, lead * reach + 1):", "lemma_low_defect"),
    ("half-integer-parity", "if lead == 2 and s1 % 2 == 0:", "if lead == 2 and s1 % 2 == 1:", "lemma_low_defect"),
    ("exp-bound", "for k in range(1, 9):", "for k in range(1, 4):", "lemma_low_defect"),
    ("newton-identity", "+ ipow(-1, k - 1) * k * e[k])", "+ ipow(-1, k - 1) * e[k])", "lemma_low_defect"),
    ("oracle-discriminant", "- 4 * c ** 3 - 27 * d * d", "- 4 * c ** 3 - 23 * d * d", "oracle_low_degree"),
    ("oracle-range", "for t in range(-12, 13):", "for t in range(-1, 13):", "oracle_low_degree"),
    # --- exact root tests
    ("root-epsilon-endpoints", "return len(p) > 1 and roots_below(p, 1) > roots_below(p, 0)", "return len(p) > 1 and roots_below(p, 1 - Fr(1, 1000003)) > roots_below(p, Fr(1, 1000003))", "exact_root_tests"),
    ("root-endpoint-zero", "p = without_root(without_root(p, 0), 1)", "p = without_root(p, 1)", "exact_root_tests"),
    ("positive-weak", "return all(v > 0 for v in e)", "return e[-1] > 0", "exact_root_tests"),
    # --- spectra and first-order bound
    ("second-moment", "Fr(n * (n - 1 + a * a), 4)", "Fr(n * (n + 1 + a * a), 4)", "first_order_1_7"),
    ("relative-bound", "return d * (a * a - 1) // (a * a - d)", "return d * (a * a + 1) // (a * a - d)", "first_order_1_7"),
    ("first-order-sign", "        if delta < 0:\n            return \"P\"", "        if delta < -100:\n            return \"P\"", "first_order_1_7"),
    ("first-order-odd", "if delta < Fr(-1, 4):\n        return \"P\"", "if delta < Fr(-9):\n        return \"P\"", "first_order_1_7"),
    ("first-order-pin", "(14, 19): (4, Fr(-1, 4))", "(14, 19): (4, Fr(-3, 4))", "first_order_1_7"),
    ("excess", "return delta, m, p1 - d * m", "return delta, m, p1 - d * m - 1", "odd_diagonal_1_7"),
    ("odd-diagonal-rank", "for g, rank in ((al, ones), (be, d - ones)):", "for g, rank in ((al, d - ones), (be, ones)):", "other_angles"),
    ("odd-diagonal-margin", "need(rk * (n + g * g - 1) > g * g * n, \"rank inequality\")", "need(rk * (n + g * g - 1) > g * g * n * 2, \"rank inequality\")", "odd_diagonal_1_7"),
    ("odd-diagonal-ineq", "rank * (n + g * g - 1) > g * g * n:\n            return True", "rank * (n + g * g - 1) > g * g * n * 9:\n            return True", "odd_diagonal_1_7"),
    ("odd-diagonal-residue", "if delta == 0 and n % 4 == 2 and", "if delta == 0 and n % 4 == 0 and", "odd_diagonal_1_7"),
    # --- unit diagonal
    ("f1-definition", "return mul([2 * m, 2], [1, -1])", "return mul([2 * m, 2], [1, 1])", "unit_diagonal_1_7"),
    ("unit-threshold", "if diag == 1 and 2 * trace_of(spectrum, mul(poly, poly)) < n * n:", "if diag == 1 and 3 * trace_of(spectrum, mul(poly, poly)) < n * n:", "unit_diagonal_1_7"),
    ("unit-identity", "4 * trace_of(s, mul(mul([m, 1], [m - 1, 1]), [0, -1, 1]))", "4 * trace_of(s, mul(mul([m, 1], [m, 1]), [0, -1, 1]))", "unit_diagonal_1_7"),
    ("unit-worst", "== (5328, 8208)", "== (5328, 8209)", "unit_diagonal_1_7"),
    ("zeros-count", "zeros = d - g - ones", "zeros = d - g - ones + 1", "odd_diagonal_1_7"),
    # --- zero weight
    ("fx-definition", "return mul(f0(m), [-1, 1])", "return mul(f0(m), [-2, 1])", "zero_weight_1_7"),
    ("profile-total", "total = 2 * theta - 4", "total = 2 * theta + 4", "zero_weight_1_7"),
    ("profile-s-row", "2 * cross + within >= 4 * rho", "2 * cross + within >= 0 * rho", "zero_weight_1_7"),
    ("profile-capacity", "2 * rank * (1 + within // 4)", "2 * rank * (3 + within // 4)", "zero_weight_1_7"),
    ("zero-weight-pins", "(1, -2): (24, 6, 44)", "(1, -2): (24, 6, 40)", "zero_weight_1_7"),
    ("zero-weight-theta", "((al, 2 * m + 2, c + 2, ones), (be, 2 * m, c, zeros))", "((al, 4 * m + 2, c + 2, ones), (be, 2 * m, c, zeros))", "zero_weight_1_7"),
    # --- odd order
    ("cubic-factor", "return 4 * trace_of(spectrum, fx(m)) < n", "return 5 * trace_of(spectrum, fx(m)) < n", "cubic_trace_1_7"),
    ("cubic-trace-pin", "== {(2, -3): 57, (2, 1): 45}", "== {(2, -3): 45, (2, 1): 57}", "cubic_trace_1_7"),
    ("kappa-constant", "slack = Fr(1, 2 * n) * (3 * n * n - trace_of(spectrum, mul(big, big)))\n        lifted", "slack = Fr(1, 2 * n) * (2 * n * n - trace_of(spectrum, mul(big, big)))\n        lifted", "kappa_three_1_7"),
    ("kappa-root-floor", "Fr(-7, 4) if 4 * slack > 371", "Fr(-7, 4) if 4 * slack > 271", "kappa_three_1_7"),
    ("kappa-slack-range", "(Fr(14869, 165), Fr(19477, 165))", "(Fr(14869, 165), Fr(19479, 165))", "kappa_three_1_7"),
    ("kappa-one-polynomial", "(1, k1, f1(m))):", "(1, k1, f0(m))):", "kappa_one_dimension_30"),
    ("kappa-one-disabled", "        if k == 3 and slack > 0", "        if k == 3 and j == 0 and slack > 0", "kappa_one_dimension_30"),
    ("odd-k0", "k0 = n - 1 - a * c\n    k1", "k0 = n + 1 - a * c\n    k1", "kappa_three_1_7"),
    # --- table, witnesses
    ("lower-rank", "need((bound + 1) * (49 - r) > 48 * r", "need((bound + 1) * (49 - r) > 53 * r", "lower_ranks_1_7"),
    ("table-row-32", "32: (89, \"D\")", "32: (88, \"D\")", "table_1_7"),
    ("table-row-30", "30: (75, \"\")", "30: (75, \"C\")", "table_1_7"),
    ("table-row-31", "31: (81, \"Z\")", "31: (80, \"Z\")", "table_1_7"),
    ("table-one-rank-only", "for r in range(d, 0, -1)]\n        if None", "for r in range(d - 1, 0, -1)]\n        if None", "table_1_7"),
    ("table-rows-pinned", "== 15, \"improved rows\"", "== 16, \"improved rows\"", "table_1_7"),
    ("witness-index", "WITNESS_18 = (0, 3, 4,", "WITNESS_18 = (0, 3, 5,", "exact_value_14"),
    ("witness-rank", "need(rank(shifted(sub, 7)) == 14", "need(rank(shifted(sub, 5)) == 14", "exact_value_14"),
    ("quadric-type", "need(len(big) == 36 and", "need(len(big) == 28 and", "exact_value_14"),
    ("tensor-shift", "- (1 if i // 2 == j // 2 else 0)) + (1 if i == j else 0)", "+ (1 if i // 2 == j // 2 else 0)) - (1 if i == j else 0)", "tensor_construction_14"),
    ("tensor-core", "squares = {((u * u - v * v) % 3", "squares = {((u * u + v * v) % 3", "tensor_construction_14"),
    ("paley-squares", "squares = {((u * u - v * v) % 7", "squares = {((u * u + v * v) % 7", "tight_systems_1_7"),
    ("affine-order", "(affine_system(3), (64, 28))", "(affine_system(2), (64, 28))", "tight_systems_1_7"),
    # --- infinite family
    ("family-dimension", "d9 = [1, -1, 6]", "d9 = [2, -1, 6]", "infinite_family"),
    ("family-centre", "m2 = [-3, 3]", "m2 = [-1, 3]", "infinite_family"),
    ("family-residue", "power = mul(power, [7, 18])", "power = mul(power, [-3, 18])", "infinite_family"),
    ("family-analytic", "r = 5 * int(delta)", "r = 9 * int(delta)", "infinite_family"),
    ("family-analytic-square", "left * left > 16 * r * r * m * m * r", "left * left > 1600 * r * r * m * m * r", "infinite_family"),
    ("family-square-root", "third = [-4, 1]", "third = [-6, 1]", "infinite_family"),
    ("family-square-root-constant", "root = add(scaled(16, mul(third, third))", "root = add(scaled(14, mul(third, third))", "infinite_family"),
    ("family-members", "(25, 414, 1223)", "(25, 414, 1224)", "infinite_family"),
    ("family-final", "fin = add(scaled(1296,", "fin = add(scaled(696,", "infinite_family"),
    # --- other angles, baselines, controls, corollary
    ("other-angle-row", "60: (227, \"U\")}", "60: (226, \"U\")}", "other_angles"),
    ("other-angle-drop", "94: (416, \"C\")", "95: (416, \"C\")", "other_angles"),
    ("prior-defect", "need(n % 2 == 1 and delta == Fr(3, 4)", "need(n % 2 == 1 and delta == Fr(7, 4)", "prior_art_reductions"),
    ("prior-cubic-sign", "right = n + sign * (n * (n - 1)", "right = n - sign * (n * (n - 1)", "prior_art_reductions"),
    ("prior-theorem-5-25", "need(nu > n // mult - 1", "need(nu < n // mult - 1", "prior_art_reductions"),
    ("baseline-known", "18: 57, 19: 72, 20: 90, 21: 126", "18: 61, 19: 72, 20: 90, 21: 126", "baseline_1_5"),
    ("baseline-row", "8: (10, \"P\"), 12: (21, \"P\")", "8: (10, \"P\"), 12: (22, \"P\")", "baseline_1_5"),
    ("control-false-kill", "((3, 4, 6), (3, 5, 10)", "((3, 4, 7), (3, 5, 10)", "external_parameter_controls"),
    ("control-constructed", "((14, 18), (21, 36), (25, 50)", "((14, 19), (21, 36), (25, 50)", "constructed_controls"),
    ("lift-angle", "cos2 = Fr(width.denominator * 2", "cos2 = Fr(width.denominator * 3", "two_distance_corollary"),
    ("lift-ratio", "s, t = 1 - 3 * r, 1 - 4 * r", "s, t = 1 - 3 * r, 1 - 5 * r", "two_distance_corollary"),
    ("positive-sum-bound", "other = 48 * D // (49 - D)", "other = 48 * D // (47 - D)", "two_distance_corollary"),
    ("linear-range", "s, t = Fr(1, 8), Fr(-1, 6)", "s, t = Fr(1, 8), Fr(-1, 7)", "linear_bound"),
    ("linear-derived", "7 * system[i][j] * system[0][i] * system[0][j] - 1", "7 * system[i][j] - 1", "linear_bound"),
    ("linear-constant", "return 1 + d + int(bottom)", "return 1 + 2 * d + int(bottom)", "linear_bound"),
    ("witness-dimension", "product(range(3), repeat=6)", "product(range(3), repeat=5)", "sign_condition_witness"),
    ("witness-simplex-midpoints", "    s, t = Fr(1, 4), Fr(0)\n", "    s, t = Fr(D - 3, 2 * (D - 1)), Fr(-2, D - 1)\n", "sign_condition_witness"),
    ("witness-line", "(x + 2 * y) % 3 for", "(x + y) % 3 for", "sign_condition_witness"),
    # --- completeness guard
    ("guard-drop-check", "@check\ndef cubic_trace_1_7(log):", "def cubic_trace_1_7(log):", G),
    ("guard-drop-family", "@check\ndef infinite_family(log):", "def infinite_family(log):", G),
    ("guard-drop-manifest-row", "    (\"zero_weight_1_7\", \"proof\", 3, \"469eeb10efa36a4c\"),\n", "", G),
    ("guard-duplicate-row", "    (\"zero_weight_1_7\", ", "    (\"cubic_trace_1_7\", \"proof\", 2, \"0\"),\n    (\"zero_weight_1_7\", ", G),
    ("guard-register-twice", "@check\ndef cubic_trace_1_7(log):", "@check\n@check\ndef cubic_trace_1_7(log):", G),
    ("guard-count", "(\"kappa_three_1_7\", \"proof\", 32,", "(\"kappa_three_1_7\", \"proof\", 31,", G),
    ("guard-digest", "(\"kappa_three_1_7\", \"proof\", 32, \"fcaba578517918d0\")", "(\"kappa_three_1_7\", \"proof\", 32, \"0000000000000000\")", G),
    ("guard-skip-spectra", "    return out\n\n\n@lru_cache(maxsize=None)\ndef certified_spectra", "    return [s for s in out if s[0] != (1, 2)]\n\n\n@lru_cache(maxsize=None)\ndef certified_spectra", G),
    ("guard-duplicate-38", "    return out\n\n\n@lru_cache(maxsize=None)\ndef certified_spectra", "    return out[:1] * len(out) if (n, d, a) == (165, 38, 7) else out\n\n\n@lru_cache(maxsize=None)\ndef certified_spectra", G),
    ("guard-duplicate-36", "    return out\n\n\n@lru_cache(maxsize=None)\ndef certified_spectra", "    return out[1:2] * len(out) if (n, d, a) == (132, 36, 7) else out\n\n\n@lru_cache(maxsize=None)\ndef certified_spectra", G),
    ("guard-replace-one-38", "    return out\n\n\n@lru_cache(maxsize=None)\ndef certified_spectra", "    return out[:-1] + out[:1] if (n, d, a) == (165, 38, 7) else out\n\n\n@lru_cache(maxsize=None)\ndef certified_spectra", G),
    ("guard-replace-one-36", "    return out\n\n\n@lru_cache(maxsize=None)\ndef certified_spectra", "    return out[:-1] + out[1:2] if (n, d, a) == (132, 36, 7) else out\n\n\n@lru_cache(maxsize=None)\ndef certified_spectra", G),
    ("guard-pad-38", "    return out\n\n\n@lru_cache(maxsize=None)\ndef certified_spectra", "    return out + out[:1] if (n, d, a) == (165, 38, 7) else out\n\n\n@lru_cache(maxsize=None)\ndef certified_spectra", G),
    ("guard-pad-31", "    return out\n\n\n@lru_cache(maxsize=None)\ndef certified_spectra", "    return out + out[:1] if (n, d, a) == (82, 31, 7) else out\n\n\n@lru_cache(maxsize=None)\ndef certified_spectra", G),
    ("guard-pad-29", "    return out\n\n\n@lru_cache(maxsize=None)\ndef certified_spectra", "    return out + out[:1] if (n, d, a) == (69, 29, 7) else out\n\n\n@lru_cache(maxsize=None)\ndef certified_spectra", G),
    ("guard-pad-32", "    return out\n\n\n@lru_cache(maxsize=None)\ndef certified_spectra", "    return out + out if (n, d, a) == (90, 32, 7) else out\n\n\n@lru_cache(maxsize=None)\ndef certified_spectra", G),
    ("guard-omit-36", "    return out\n\n\n@lru_cache(maxsize=None)\ndef certified_spectra", "    return out[:20] + out[21:] if (n, d, a) == (132, 36, 7) else out\n\n\n@lru_cache(maxsize=None)\ndef certified_spectra", G),
    ("guard-omit-other-angle", "    return out\n\n\n@lru_cache(maxsize=None)\ndef certified_spectra", "    return out[1:] if (n, d, a) == (228, 60, 9) else out\n\n\n@lru_cache(maxsize=None)\ndef certified_spectra", G),
    ("guard-visit-one-38", "        visited.append(s)\n        slacks.append(slack)", "        visited.append((s[0], s[1] + 1, s[2]))\n        slacks.append(slack)", G),
    ("guard-repeat-key", "        log.case(s, floor_x, slack)", "        log.case(visited[0], floor_x, slacks[0])", G),
    ("guard-return-38", "    \"\"\"165 lines in R^38: all 32 spectra\"\"\"", "    return 32", G),
    ("guard-return-14", "    \"\"\"18 lines of angle 1/7 spanning R^14: section of the 36-line system\"\"\"", "    return 18", G),
    ("guard-parity-pairs", "for a, m in ((5, 4), (7, 6), (7, 9)):", "for a, m in ((5, 4),):", G),
    ("guard-parity-same-count", "for a, m in ((5, 4), (7, 6), (7, 9)):", "for a, m in ((5, 4), (5, 4), (5, 4)):", G),
    ("guard-congruence-removed", "good0 = sum(1 for r in m0 for v in r if (v - kappa0) % 4 == 0)\n                need(good0 == n * n, \"kappa_0 congruence\")", "good0 = 0", G),
    ("guard-coverage-off-38", "    exact_cover(visited, n, d, 7)\n    need((min(slacks)", "    visited = visited[1:]\n    exact_cover(visited, n, d, 7)\n    need((min(slacks)", G),
    ("guard-skip-classes", "    for bits in range(1 << comb(n - 1, 2)):", "    for bits in range(1, 1 << comb(n - 1, 2)):", G),
    ("guard-stride", "((5, 1), (7, 2003))", "((5, 1), (7, 4003))", G),
    ("guard-family-instances", "for t in range(0, 12):", "for t in range(0, 11):", G),
    ("guard-ranks", "        if bound < relative_bound(d, 7):\n            for r in range(1, d):", "        if bound < relative_bound(d, 7):\n            for r in range(2, d):", G),
    ("guard-controls", "for k in range(16, len(s) + 1, 6):", "for k in range(16, len(s) + 1, 12):", G),
    # --- B1.1 post-loop spectral consumption ledger
    ("b11-first-two-even", "        try:\n            for s in covered:\n                if unit_diagonal(n, m, al, be, s):",
     "        try:\n            for s in covered[:2]:\n                if unit_diagonal(n, m, al, be, s):", G),
    ("b11-every-second-even", "        try:\n            for s in covered:\n                if unit_diagonal(n, m, al, be, s):",
     "        try:\n            for s in covered[::2]:\n                if unit_diagonal(n, m, al, be, s):", G),
    ("b11-first-two-odd", "    try:\n        for s in covered:\n            if cubic_trace(n, m, s):",
     "    try:\n        for s in covered[:2]:\n            if cubic_trace(n, m, s):", G),
    ("b11-omit-first-228", "        try:\n            for s in covered:\n                if unit_diagonal(n, m, al, be, s):",
     "        try:\n            for s in (covered[1:] if (n, d, a) == (228, 60, 9) else covered):\n                if unit_diagonal(n, m, al, be, s):", G),
    ("b11-duplicate-228", "        try:\n            for s in covered:\n                if unit_diagonal(n, m, al, be, s):",
     "        try:\n            for s in (covered + covered if (n, d, a) == (228, 60, 9) else covered):\n                if unit_diagonal(n, m, al, be, s):", G),
    ("b11-substitute-first-228", "        try:\n            for s in covered:\n                if unit_diagonal(n, m, al, be, s):",
     "        try:\n            for s in ([covered[0]] * len(covered) if (n, d, a) == (228, 60, 9) else covered):\n                if unit_diagonal(n, m, al, be, s):", G),
    ("b11-early-return-u-228", "                    consumed.append((s, \"U\"))",
     "                    return \"U\" if (n, d, a) == (228, 60, 9) else consumed.append((s, \"U\"))", G),
    ("b11-exact-cover-prefix-228", "    return visited\n\n\ndef trace_of",
     "    return visited[:1] if (n, d, a) == (228, 60, 9) else visited\n\n\ndef trace_of", G),
    # --- B1.2 execution ledger in dispatch
    ("b12-drop-last-check", "    for name, fn in CHECKS.items():",
     "    for name, fn in list(CHECKS.items())[:-1]:", G),
    # --- B1.3 generic kappa wrapper verification
    ("b13-kappa-wrapper-zero", "    return kappa_branches(n, m, k0, k1, spectrum) != ()",
     "    return kappa_branches(n, m, k0, k1, spectrum) == (0,)", "kappa_one_dimension_30"),
]


# executed by the child: source text on stdin, nothing on disk
LOADER = """import sys
text = sys.stdin.read()
path = sys.argv.pop(1)
space = {"__name__": "__main__", "__file__": path, "__verifier_source__": text}
exec(compile(text, "<verifier in memory>", "exec"), space)
"""
VERIFIER = os.path.join(HERE, "verify_equiangular.py")


def run(source):
    """(exit status, failed checks, stderr) of a verifier text"""
    done = subprocess.run([sys.executable, "-I", "-B", "-c", LOADER, VERIFIER, "--json", "--fail-fast"], input=source,
                          capture_output=True, text=True, encoding="utf-8", timeout=240)
    failed = json.loads(done.stdout)["failed"] if done.stdout else ["crash"]
    return done.returncode, failed, done.stderr


def main():
    parser = argparse.ArgumentParser(prog="mutate_equiangular.py", allow_abbrev=False, add_help=False,
                                     description="mutation suite, in memory only")
    parser.add_argument("-h", "--help", action="store_true", help="print this help and exit")
    args, unknown = parser.parse_known_args()
    if unknown:
        parser.print_usage(sys.stderr)
        sys.exit(2)
    if args.help:
        parser.print_help()
        sys.exit(0)
    with open(VERIFIER, encoding="utf-8") as handle:
        source = handle.read()
    names = [m[0] for m in MUTANTS]
    if len(names) != EXPECTED_MUTANTS or len(set(names)) != len(names) or len({m[1:3] for m in MUTANTS}) != len(names):
        print("FAIL mutant manifest: %d" % len(names))
        return 1
    bad = [m[0] for m in MUTANTS if source.count(m[1]) != 1 or m[1] == m[2]]
    if bad:
        print("FAIL mutation anchors not unique: %s" % bad)
        return 1
    texts = [source] + [source.replace(old, new) for _, old, new, _ in MUTANTS]
    with ThreadPoolExecutor(max_workers=max(2, (os.cpu_count() or 2) // 2)) as pool:
        results = list(pool.map(run, texts))
    if results[0] != (0, [], ""):
        print("FAIL baseline does not pass: %s" % (results[0],))
        return 1
    survivors = misattributed = 0
    for (name, _, _, target), (code, failed, noise) in zip(MUTANTS, results[1:]):
        first = failed[0] if failed else "none"
        if code == 0 or not failed:
            survivors += 1
            state = "SURVIVED"
        elif first != target or noise:
            misattributed += 1
            state = "MISATTRIBUTED(%s)" % first
        else:
            state = "KILLED"
        print("%-28s %-28s %s" % (name, target, state))
    killed = len(MUTANTS) - survivors - misattributed
    print("mutants=%d killed=%d survivors=%d misattributed=%d" % (len(MUTANTS), killed, survivors, misattributed))
    return 0 if killed == len(MUTANTS) else 1


EXPECTED_MUTANTS = 153

if __name__ == "__main__":
    sys.exit(main())
