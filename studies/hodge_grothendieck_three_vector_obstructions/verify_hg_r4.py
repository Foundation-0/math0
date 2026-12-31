#!/usr/bin/env python3
"""Build exact certificates from the defining equations and finite inputs."""

import argparse
import hashlib
import json
import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import comb, gcd, prod
from pathlib import Path

V1_N = 75
V1_LAMBDA = -7
V1_LAW_MOD = 4
V1_PASSING = [[-7, 45], [9, 9], [11, 20], [14, 1]]
V1_REF_LINEAR_ROOT = -7
V1_REF_LINEAR_MULT = 45
V1_REF_QUAD_SUM = 21
V1_REF_QUAD_PRODUCT = 109
V1_REF_QUAD_MULT = 15
V1_POW7_EXP = 5
V1_GRAM_DEN = 7
V1_PRIOR_DENOMINATORS = [18033911, 45395707, 226978535]

V2_HEAD_Q = [[2, 1], [1, 2]]
V2_HEAD_CF = [[3, 1], [1, 3]]
V2_HEAD_PHI = [[0, 2], [2, 0]]
V2_HEAD_G = [[1, 2], [2, 1]]
V2_HEAD_QG = 4
V2_FROZEN_PHI = [[0, -2], [-1, 0]]
V2_FROZEN_G = [[1, -2], [-2, 2]]
V2_FROZEN_QG = 2
V2_FROZEN_Q = [[1, -1], [-1, 2]]
V2_FROZEN_CF = [[3, 0], [0, 3]]
V2_ADV_PHI = [[1, 2], [2, -1]]
V2_ADV_G = [[1, -2], [-2, 3]]
V2_ADV_QG = 5
V2_ADV_Q = [[1, -1], [-1, 2]]
V2_ADV_CF = [[1, 0], [0, 1]]

def det_cofactor(matrix):
    """Determinant by recursive Laplace (cofactor) expansion."""
    n = len(matrix)
    if n == 1:
        return matrix[0][0]
    if n == 2:
        return matrix[0][0] * matrix[1][1] - matrix[0][1] * matrix[1][0]
    total = 0
    for j in range(n):
        minor = []
        for r in range(1, n):
            row = []
            for c in range(n):
                if c != j:
                    row.append(matrix[r][c])
            minor.append(row)
        term = matrix[0][j] * det_cofactor(minor)
        if j % 2 == 1:
            total = total - term
        else:
            total = total + term
    return total


def poly_mul(p, q):
    """Multiply descending-coefficient polynomials over Fraction."""
    out = [Fraction(0)] * (len(p) + len(q) - 1)
    for i in range(len(p)):
        for j in range(len(q)):
            out[i + j] = out[i + j] + p[i] * q[j]
    return out


def poly_pow_linear(root, mult):
    """(x - root)^mult as descending coefficients."""
    base = [Fraction(1), Fraction(-root)]
    out = [Fraction(1)]
    for _ in range(mult):
        out = poly_mul(out, base)
    return out


def poly_pow_quad(sumr, prod, mult):
    """(x^2 - sumr x + prod)^mult as descending coefficients."""
    base = [Fraction(1), Fraction(-sumr), Fraction(prod)]
    out = [Fraction(1)]
    for _ in range(mult):
        out = poly_mul(out, base)
    return out


def newton_power_sums(coeffs, kmax):
    """Power sums p_1..p_kmax from char poly coefficients [1, c1, ..., cn]."""
    n = len(coeffs) - 1
    powers = [Fraction(0)] * (kmax + 1)
    for k in range(1, kmax + 1):
        acc = Fraction(0)
        for i in range(1, k):
            if i <= n:
                acc = acc + coeffs[i] * powers[k - i]
        if k <= n:
            acc = acc + k * coeffs[k]
        powers[k] = -acc
    return powers


def factor_trial(n):
    """Prime factorization by trial division, ascending list."""
    out = []
    m = n
    d = 2
    while d * d <= m:
        while m % d == 0:
            out.append(d)
            m = divmod(m, d)[0]
        d = d + 1 if d == 2 else d + 2
    if m > 1:
        out.append(m)
    return out


def mat_mul(a, b):
    n = len(a)
    m = len(b[0])
    inner = len(b)
    out = []
    for i in range(n):
        row = []
        for j in range(m):
            acc = 0
            for k in range(inner):
                acc = acc + a[i][k] * b[k][j]
            row.append(acc)
        out.append(row)
    return out


def mat_transpose(a):
    return [[a[i][j] for i in range(len(a))] for j in range(len(a[0]))]


def mat_scalar(s, a):
    return [[s * x for x in row] for row in a]


def det2(m):
    return m[0][0] * m[1][1] - m[0][1] * m[1][0]


def gram_sign_matrix(den, signs):
    """den*I + S for a zero-diagonal sign matrix given by upper-triangle signs."""
    n = 1
    while n * (n - 1) < 2 * len(signs):
        n = n + 1
    m = [[0] * n for _ in range(n)]
    for i in range(n):
        m[i][i] = den
    idx = 0
    for i in range(n):
        for j in range(i + 1, n):
            m[i][j] = signs[idx]
            m[j][i] = signs[idx]
            idx = idx + 1
    return m


def sign_patterns(count):
    """All 2^count sign patterns as lists of plus or minus one."""
    out = []
    for mask in range(1 << count):
        pat = []
        for b in range(count):
            bit = divmod(mask, 1 << b)[0] % 2
            pat.append(1 if bit == 0 else -1)
        out.append(pat)
    return out


def compute_v1():
    n = V1_N
    lam = V1_LAMBDA
    cs_num = n * (n - 1)
    cs_den = lam * lam + n - 1
    q, r = divmod(cs_num, cs_den)
    cs_bound = q
    cs_remainder = r
    d_min = n - cs_bound

    n_cubic = n * (n - 1) * (n - 2)
    law_residue = n_cubic % V1_LAW_MOD

    # Passing spectrum: power sums straight from the root multiset.
    pass_tr = 0
    pass_tr2 = 0
    pass_tr3 = 0
    for root, mult in V1_PASSING:
        pass_tr = pass_tr + mult * root
        pass_tr2 = pass_tr2 + mult * root * root
        pass_tr3 = pass_tr3 + mult * root * root * root
    pass_tr3_mod = pass_tr3 % V1_LAW_MOD
    tnum = n_cubic - pass_tr3
    triangle_coefficient = 12
    tq, tr = divmod(tnum, triangle_coefficient)
    pass_t_minus = tq
    pass_t_remainder = tr

    # Refuted spectrum: char poly (x - r)^a * (x^2 - s x + p)^b via Newton.
    coeffs = poly_mul(
        poly_pow_linear(V1_REF_LINEAR_ROOT, V1_REF_LINEAR_MULT),
        poly_pow_quad(V1_REF_QUAD_SUM, V1_REF_QUAD_PRODUCT, V1_REF_QUAD_MULT),
    )
    powers = newton_power_sums(coeffs, 3)
    ref_tr, ref_tr2, ref_tr3 = (p.numerator for p in powers[1:])
    ref_tr3_mod = ref_tr3 % V1_LAW_MOD
    ref_fails_law = ref_tr3_mod != law_residue

    pow7_value = prod([7] * V1_POW7_EXP)
    factorizations = []
    divisible = []
    for den in V1_PRIOR_DENOMINATORS:
        factorizations.append(factor_trial(den))
        divisible.append(divmod(den, pow7_value)[1] == 0)
    binom_74_2 = comb(n - 1, 2)
    den2_is_pow7_times_binom = V1_PRIOR_DENOMINATORS[1] == pow7_value * binom_74_2

    # Equiangular Gram determinants at angle one over den: det of (den*I + S)
    # scaled by den^k.
    gram3_counts = {}
    for pat in sign_patterns(3):
        d = det_cofactor(gram_sign_matrix(V1_GRAM_DEN, pat))
        gram3_counts[d] = gram3_counts.get(d, 0) + 1
    gram4_counts = {}
    for pat in sign_patterns(6):
        d = det_cofactor(gram_sign_matrix(V1_GRAM_DEN, pat))
        gram4_counts[d] = gram4_counts.get(d, 0) + 1
    gram3_values = sorted(gram3_counts.keys())
    gram4_values = sorted(gram4_counts.keys())

    computed = {
        "order": n,
        "eigenvalue": lam,
        "angle_denominator": V1_GRAM_DEN,
        "triangle_coefficient": triangle_coefficient,
        "cs_numerator": cs_num,
        "cs_denominator": cs_den,
        "cs_bound": cs_bound,
        "cs_remainder": cs_remainder,
        "d_min": d_min,
        "mult_forced": cs_bound,
        "n_cubic": n_cubic,
        "law_modulus": V1_LAW_MOD,
        "law_residue": law_residue,
        "passing_trace": pass_tr,
        "passing_trace2": pass_tr2,
        "passing_trace3": pass_tr3,
        "passing_trace3_mod": pass_tr3_mod,
        "passing_t_minus": pass_t_minus,
        "passing_t_remainder": pass_t_remainder,
        "refuted_trace": ref_tr,
        "refuted_trace2": ref_tr2,
        "refuted_trace3": ref_tr3,
        "refuted_trace3_mod": ref_tr3_mod,
        "refuted_fails_law": ref_fails_law,
        "pow7_value": pow7_value,
        "denominator_factorizations": factorizations,
        "denominators_divisible_by_pow7": divisible,
        "binom_74_2": binom_74_2,
        "den2_is_pow7_times_binom": den2_is_pow7_times_binom,
        "denominators_divisible_by_triangle_count": [d % binom_74_2 == 0 for d in V1_PRIOR_DENOMINATORS],
        "gram3_det_values": gram3_values,
        "gram3_det_counts": {str(k): gram3_counts[k] for k in gram3_values},
        "gram3_den_cubed": V1_GRAM_DEN ** 3,
        "gram4_det_values": gram4_values,
        "gram4_det_counts": {str(k): gram4_counts[k] for k in gram4_values},
        "gram4_den_fourth": V1_GRAM_DEN ** 4,
    }
    return computed


def integer_det(rows):
    """Bareiss elimination with exact integer pivots."""
    a = [list(row) for row in rows]
    previous, sign = 1, 1
    for k in range(len(a) - 1):
        pivot = next((i for i in range(k, len(a)) if a[i][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            a[k], a[pivot] = a[pivot], a[k]
            sign = -sign
        value = a[k][k]
        for i in range(k + 1, len(a)):
            for j in range(k + 1, len(a)):
                a[i][j] = (value * a[i][j] - a[i][k] * a[k][j]) // previous
        previous = value
    return sign * a[-1][-1]


def leading(matrix):
    return [integer_det([row[:k] for row in matrix[:k]])
            for k in range(1, len(matrix) + 1)]


def finite_differences(values):
    result = []
    while values:
        result.append(values[0])
        values = [y - x for x, y in zip(values, values[1:])]
    return result


def newton_value(coefficients, scale):
    return sum(value * comb(scale, k) for k, value in enumerate(coefficients))


def first_tail(families):
    """Find the exact pass set when it is an integer tail.

    A positive value and nonnegative forward differences certify the tail
    via the Newton expansion in nonnegative binomial coefficients.
    """
    cap = 0
    while True:
        shifted = [finite_differences([newton_value(row, cap + k)
                                      for k in range(len(row))]) for row in families]
        if all(row[0] > 0 and min(row) >= 0 for row in shifted):
            break
        if any(next((v for v in reversed(row) if v), 0) <= 0 for row in families):
            raise MathFailure("tail requires positive leading coefficients")
        cap = max(1, 2 * cap)
    passes = [b for b in range(cap + 1)
              if all(newton_value(row, b) > 0 for row in families)]
    first = passes[0]
    require(passes == list(range(first, cap + 1)), "non-tail positivity pass set")
    return first


def kernel(extra):
    factors = [{(0, 0): 1, direction: -1} for direction in
               [(1, 0), (0, 1), (1, 1)] + extra]
    factors += [{(1, 0): 1, (0, 1): -1}] * 2
    table = {(0, 0): 1}
    for factor in factors:
        updated = Counter()
        for (i, j), a in table.items():
            for (k, l), b in factor.items():
                updated[i + k, j + l] += a * b
        table = {key: value for key, value in updated.items() if value}
    size = max(max(key) for key in table) + 1
    return [[table.get((i, j), 0) for j in range(size)] for i in range(size)]


def gap_specs(size):
    pairs = list(combinations(range(size), 2))
    minors = [((i, j), (k, l), (i, l), (k, j)) for (i, k), (j, l) in product(pairs, repeat=2)]
    logs = [((i, j), (i, j), (i, j - 1), (i, j + 1))
            for i in range(size) for j in range(1, size - 1)]
    logs += [((i, j), (i, j), (i - 1, j), (i + 1, j))
             for j in range(size) for i in range(1, size - 1)]
    return minors, logs


def gap_values(table, specs):
    def entry(position):
        return table[position[0]][position[1]]
    return [entry(a) * entry(b) - entry(c) * entry(d) for a, b, c, d in specs]


def scale_table(background, table, scale):
    return [[scale * x + y for x, y in zip(mrow, arow)]
            for mrow, arow in zip(background, table)]


def primitive(table):
    return [[table[i][j] - table[i + 1][j] - table[i][j + 1] + table[i + 1][j + 1]
             for j in range(len(table) - 1)] for i in range(len(table) - 1)]


def table_thresholds(background, table, specs):
    size = len(table)
    gap_samples = [gap_values(scale_table(background, table, b), specs) for b in range(3)]
    hodge = first_tail([finite_differences(list(values)) for values in zip(*gap_samples)])
    sampled = []
    for b in range(size + 1):
        scaled = scale_table(background, table, b)
        sampled.append(leading(scaled) + leading(primitive(scaled)))
    positive = first_tail([finite_differences(list(values)) for values in zip(*sampled)])
    return {"hdg": hodge, "minors": positive, "combined": max(hodge, positive)}


def compute_flags():
    cases = {}
    for extra in ([], [(2, 1), (1, 2)]):
        difference = kernel(extra)
        size = len(difference)
        tables = [[[max(sign * x, 0) for x in row] for row in difference] for sign in (1, -1)]
        require(difference == mat_transpose(difference) and tables[0] != tables[1],
                "nontrivial symmetric kernel")
        directions = [(1, 0), (0, 1), (1, 1), (1, -1)] + extra
        for a, b in directions:
            lines = Counter()
            for i, j in product(range(size), repeat=2):
                lines[b * i - a * j] += difference[i][j]
            require(not any(lines.values()), "kernel line sums")
        margins = [sum(row) for row in tables[0]]
        mass = sum(margins)
        centroid = Fraction(sum(i * v for i, v in enumerate(margins)), mass)
        base = [[comb(i + j + 2, i + 1) for j in range(size)] for i in range(size)]
        alternate = [[comb(i + j + 3, i + 2) for j in range(size)] for i in range(size)]
        quadratic = [[alternate[i][j] + alternate[j][i] for j in range(size)] for i in range(size)]
        minor_specs, log_specs = gap_specs(size)
        specs = minor_specs + log_specs
        identity = [[int(i == j) for j in range(size)] for i in range(size)]
        backgrounds = {}
        for name, matrix, multiplier in (("pascal", base, 1), ("shift3", alternate, 1),
                                         ("shift3_form", quadratic, 2)):
            require(min(gap_values(matrix, specs)) > 0 and min(leading(matrix)) > 0
                    and min(leading(primitive(matrix))) > 0, "positive background")
            thresholds = [table_thresholds(matrix, t
                                           if multiplier == 1 else [[2 * x for x in row] for row in t],
                                           specs) for t in tables]
            first, second = [item["combined"] for item in thresholds]
            require(first > second, "minus must pass first")
            backgrounds[name] = {"matrix": matrix, "table_multiplier": multiplier,
                                 "thresholds": thresholds, "both": first,
                                 "window": [second, first - 1]}
        obstructions = []
        for table in tables:
            samples = [gap_values(scale_table(identity, table, b), specs) for b in range(3)]
            constant = [a == b == c and a <= 0 for a, b, c in zip(*samples)]
            disjoint = [flag for flag, spec in zip(constant, specs)
                        if all(i != j for i, j in spec)]
            require(any(constant), "diagonal background needs a fixed obstruction")
            obstructions.append([sum(constant), sum(disjoint)])
        bstar = backgrounds["pascal"]["both"]
        certificates = []
        for table in tables:
            t = scale_table(base, table, bstar)
            certificates.append({"leading": leading(t), "primitive_leading": leading(primitive(t)),
                                 "min_minor": min(gap_values(t, minor_specs)),
                                 "min_log": min(gap_values(t, log_specs))})
        cases[str(size - 1)] = {
            "A_plus": tables[0], "A_minus": tables[1], "margins": margins, "mass": mass,
            "centroid": [str(centroid)] * 2, "directions": directions,
            "support": sum(v != 0 for row in difference for v in row),
            "hdg_inequalities": len(specs), "backgrounds": backgrounds,
            "identity_obstructions": obstructions, "r2_excluded_by_principal_minor": in_scope_r2(base, tables, minor_specs),
            "pascal_certificates": certificates,
        }
    return cases


def semilinear_data():
    modulus = 3
    elements = list(product(range(modulus), repeat=2))

    def multiply(x, y):
        a, b = x
        c, d = y
        return ((a * c - b * d) % modulus, (a * d + b * c) % modulus)

    def conjugate(z):
        return (z[0], -z[1] % modulus)

    def add(x, y):
        return tuple((a + b) % modulus for a, b in zip(x, y))

    zero, one, imag, minus_imag = (0, 0), (1, 0), (0, 1), (0, modulus - 1)
    two = (2, 0)
    classes = (zero, one, two, imag)
    fixed = {}
    framed = []
    for c in classes:
        fixed[str(c)] = sum((add(conjugate(x), multiply(c, conjugate(y))), conjugate(y)) == (x, y)
                            for x, y in product(elements, repeat=2))
        tau = add(c, conjugate(c))[0]
        framed.append([*c, tau, det2([[0, tau], [tau, 0]]) % modulus])
    # For P=diag(1,d), the transformed matrix is P^-1 U conjugate(P).
    unit_action = multiply(one, conjugate(two))
    changed_c = multiply(one, conjugate(minus_imag))
    changed_diagonal = multiply(imag, conjugate(minus_imag))
    return {"fixed_vectors": fixed, "framed_mod3": framed, "unit_action": list(unit_action),
            "imaginary_gauge": [list(changed_c), list(changed_diagonal)]}


def rank_two():
    data = {}
    inputs = (
        ("headline", V2_HEAD_PHI, V2_HEAD_G, V2_HEAD_QG, V2_HEAD_Q, V2_HEAD_CF),
        ("max_entry", V2_FROZEN_PHI, V2_FROZEN_G, V2_FROZEN_QG, V2_FROZEN_Q, V2_FROZEN_CF),
        ("absolute_det", V2_ADV_PHI, V2_ADV_G, V2_ADV_QG, V2_ADV_Q, V2_ADV_CF),
    )
    for label, phi, gram, q, metric, filtration in inputs:
        transposed = mat_transpose(phi)
        determinants = [det2(m) for m in (gram, metric, filtration)]
        require(gram[0][0] > 0 and gram[1][1] > 0 and determinants[0] < 0
                and all(m[0][0] > 0 and d > 0
                        for m, d in zip((metric, filtration), determinants[1:])),
                "rank-two signs")
        require(all(mat_mul(mat_mul(transposed, form), phi) == mat_scalar(q, form)
                    for form in (gram, metric)), "rank-two similitudes")
        require(mat_mul(phi, filtration) == mat_mul(filtration, phi), "rank-two commutator")
        trace = phi[0][0] + phi[1][1]
        require(trace == 0 and mat_mul(phi, phi) == [[q, 0], [0, q]], "purity example")
        # The eigenvalues are (trace +/- sqrt(discriminant))/2. Compare the
        # trace to the square root using squares, so no approximation enters.
        gram_trace = gram[0][0] + gram[1][1]
        discriminant = gram_trace * gram_trace - 4 * determinants[0]
        difference = gram_trace * gram_trace - discriminant
        signs = [1, (difference > 0) - (difference < 0)]
        signature = [signs.count(sign) for sign in (1, -1, 0)]
        data[label] = {"input": [phi, gram, q, metric, filtration], "determinants": determinants,
                       "phi_det": det2(phi), "gram_signature": signature}
    box = range(-3, 4)
    count, positives = 0, 0
    for a, b, c in product(box, repeat=3):
        delta = det2([[a, b], [b, c]])
        sylvester = a > 0 and delta > 0
        completed = a > 0 and Fraction(c) - Fraction(b * b, a) > 0
        trace, discriminant = a + c, (a - c) ** 2 + 4 * b * b
        eigen = trace > 0 and trace * trace > discriminant
        require(sylvester == completed == eigen, "Sylvester sweep")
        count += 1
        positives += sylvester
    minimal = min((max(a, abs(b), c), b * b - a * c)
                  for a, b, c in product(range(1, 3), range(-2, 3), range(1, 3))
                  if b * b > a * c)
    return {"examples": data, "sweep": [count, positives], "max_entry_minimum": list(minimal)}


def curve_invariants():
    # y^2 + y = x^3 + x^2 - 2x
    a1, a2, a3, a4, a6 = 0, 1, 1, -2, 0
    b2 = a1 * a1 + 4 * a2
    b4 = a1 * a3 + 2 * a4
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    c4 = b2 * b2 - 24 * b4
    c6 = -b2 ** 3 + 36 * b2 * b4 - 216 * b6
    delta = -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 * b6 + 9 * b2 * b4 * b6
    gap = c4 ** 3 - c6 ** 2
    require(gap == 1728 * delta, "elliptic invariant identity")
    return {"coefficients": [a1, a2, a3, a4, a6], "c4": c4, "c6": c6, "delta": delta,
            "j": str(Fraction(c4 ** 3, delta)), "identity_gap": gap}


def compute_v2():
    return {"framing": semilinear_data(), "rank_two": rank_two(),
            "curve": curve_invariants(), "flags": compute_flags()}


FANO = ((1, 2, 3), (1, 4, 5), (1, 7, 6), (2, 4, 6), (2, 5, 7), (3, 4, 7), (3, 6, 5))
ZERO8 = (0,) * 8
ONE27 = (1, 1, 1) + (0,) * 24


def axis(i, width=8):
    return tuple(int(k == i) for k in range(width))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def octonion_table():
    table = {(0, i): (1, i) for i in range(8)}
    table.update({(i, 0): (1, i) for i in range(8)})
    table.update({(i, i): (-1, 0) for i in range(1, 8)})
    for a, b, c in FANO:
        for i, j, k in ((a, b, c), (b, c, a), (c, a, b)):
            table[i, j] = (1, k)
            table[j, i] = (-1, k)
    return table


OCT_PRODUCTS = octonion_table()


def oct_mul(a, b):
    out = [0] * 8
    nonzero_b = [(j, y) for j, y in enumerate(b) if y]
    for i, x in enumerate(a):
        if x:
            for j, y in nonzero_b:
                sign, k = OCT_PRODUCTS[i, j]
                out[k] += sign * x * y
    return tuple(out)


def conj(octonion):
    return octonion[:1] + tuple(-x for x in octonion[1:])


def rational_rank(rows):
    """Integer elimination, reducing each new row to primitive content."""
    pivots = {}
    for row in rows:
        current = list(row)
        for col, value in enumerate(current):
            if not value:
                continue
            if col not in pivots:
                pivots[col] = current
                break
            earlier = pivots[col]
            current[:] = [earlier[col] * x - value * y for x, y in zip(current, earlier)]
            divisor = gcd(*current)
            if divisor > 1:
                current[:] = [x // divisor for x in current]
    return len(pivots)


def roots_and_reflections():
    def swap(i):
        return 1 - i if i < 2 else i

    planes = {frozenset(map(swap, (0,) + line)) for line in FANO}
    supports = planes | {frozenset(range(8)) - plane for plane in planes}
    roots = {tuple(2 * sign * x for x in axis(i)) for i, sign in product(range(8), (1, -1))}
    for support in supports:
        for signs in product((1, -1), repeat=len(support)):
            entries = dict(zip(sorted(support), signs))
            roots.add(tuple(entries.get(i, 0) for i in range(8)))
    positive = {w for w in roots if w > ZERO8}
    simple = [w for w in sorted(positive)
              if not any(tuple(x - y for x, y in zip(w, t)) in positive for t in positive)]
    require(rational_rank(simple) == len(simple) == 8, "simple roots")
    require(all(reflect(w, alpha) in roots for alpha in simple for w in roots),
            "simple reflections preserve roots")
    grams = Counter(dot(axis(0), w) for w in roots)
    products = 0
    for u in roots:
        for v in roots:
            scaled = oct_mul(u, v)
            require(not any(x % 2 for x in scaled)
                    and tuple(x // 2 for x in scaled) in roots, "Coxeter unit closure")
            products += 1
    return roots, simple, [grams[i] for i in (2, 1, 0, -1, -2)], products


def reflect(point, root):
    pairing = dot(point, root)
    return tuple(x - pairing * y // 2 for x, y in zip(point, root))


def integer_orbit(seed, simple):
    seen = {seed}
    pending = [seed]
    while pending:
        point = pending.pop()
        for root in simple:
            require(dot(point, root) % 2 == 0 or all(x % 2 == 0 for x in root),
                    "reflection leaves the coordinate grid")
            new = reflect(point, root)
            if new not in seen:
                seen.add(new)
                pending.append(new)
    return seen


def primitive_normals():
    base = (0, 0, 1, 1, 0, 0, 0, 0)
    special = [(3,) + (1,) * 7, (-1, 3) + (1,) * 6]
    normals = []
    for slot in range(3):
        pivot = (slot + 1) % 3
        options = [(base, 1)]
        if slot == 0:
            options += [(row, 3) for row in special]
        for i in range(2 if slot == 0 else 0, 8):
            if i in (2, 3):
                point = tuple(-x if i == k else x for k, x in enumerate(base))
            else:
                point = tuple(int(k in (2, i)) for k in range(8))
            options.append((point, 1))
        for point, denominator in options:
            normal = tuple(denominator * x for x in axis(pivot, 3))
            for j in range(3):
                normal += (point if j == slot else ZERO8 if j == pivot
                           else tuple(denominator * x for x in base))
            normals.append(list(normal))
    return normals


def coxeter_cone():
    roots, simple, gram_counts, products = roots_and_reflections()
    require(integer_orbit(tuple(2 * x for x in axis(0)), simple) == roots, "root transitivity")
    seeds = ((0, 0, 6, 6, 0, 0, 0, 0), (6,) + (2,) * 7)
    orbits = [integer_orbit(seed, simple) for seed in seeds]
    incidence, denominators = [], []
    numerator_primes = set()
    for seed, orbit in zip(seeds, orbits):
        pairings = [(dot(seed, u), u) for u in roots]
        active = [u for pairing, u in pairings if pairing == 12]
        require(max(pairing for pairing, _ in pairings) == 12 and rational_rank(active) == 8,
                "polar seed feasibility and rank")
        incidence.append(len(active))
        normalized = {Fraction(x, 6) for point in orbit for x in point}
        denominators.append(sorted({x.denominator for x in normalized}))
        numerator_primes.update(p for x in normalized if x for p in factor_trial(abs(x.numerator)))
    require(not (orbits[0] & orbits[1]), "distinct polar orbits")
    counts = list(map(len, orbits))
    total = dot(counts, incidence)
    require(total % len(roots) == 0, "uniform unit incidence")
    rays = [tuple(2 * x for x in axis(k, 27)) for k in range(3)]
    for slot in range(3):
        diagonal = tuple(2 * (i != slot) for i in range(3))
        rays.extend(diagonal + ZERO8 * slot + w + ZERO8 * (2 - slot) for w in roots)
    normals = primitive_normals()
    incident = Counter()
    for row in normals:
        values = [dot(row, ray) for ray in rays]
        face = [ray for ray, value in zip(rays, values) if value == 0]
        require(min(values) == 0 and gcd(*row) == 1 and rational_rank(face) == len(row) - 1,
                "primitive supporting facet")
        incident[len(face)] += 1
    determinant = integer_det(normals)
    require(determinant != 0, "normal matrix full rank")
    a, b = counts
    return {"units": len(roots), "unit_products": products, "gram_counts": gram_counts,
            "reflections": len(roots) // 2, "orbit_sizes": counts, "incidence_per_vertex": incidence,
            "incidence_total": total, "incidence_per_unit": total // len(roots),
            "polar_vertices_constructed": a + b, "facet_pair_counts": [3 * a * a, 6 * a * b, 3 * b * b],
            "facets_from_constructed_vertices": 3 * (a + b) ** 2,
            "polar_denominators": denominators, "polar_numerator_primes": sorted(numerator_primes),
            "rays": len(set(rays)), "ray_rank": rational_rank(rays), "normals": normals,
            "normal_incidence": dict(incident), "normal_det": determinant,
            "normal_det_factors": factor_trial(abs(determinant))}


def make_albert(diagonal, *slots):
    return diagonal + (sum(slots, ()) if slots else ZERO8 * 3)


def split_albert(point):
    return point[:3], [point[i:i + 8] for i in (3, 11, 19)]


def slot_conjugation(point):
    return point[:11] + conj(point[11:19]) + point[19:]


def change_point(x, y, scale=1):
    return tuple(a + scale * b for a, b in zip(x, y))


def norm_model(point):
    d, x = split_albert(point)
    return prod(d) - sum(a * dot(v, v) for a, v in zip(d, x)) + 2 * oct_mul(oct_mul(x[0], x[1]), x[2])[0]


def norm_albert(point):
    return norm_model(slot_conjugation(point))


def model_gradient(point):
    d, x = split_albert(point)
    diagonal = tuple(d[(i + 1) % 3] * d[(i + 2) % 3] - dot(x[i], x[i]) for i in range(3))
    slots = [change_point(conj(oct_mul(x[(i + 1) % 3], x[(i + 2) % 3])), x[i], -d[i])
             for i in range(3)]
    return make_albert(diagonal, *slots)


def true_gradient(point):
    return slot_conjugation(model_gradient(slot_conjugation(point)))


def crossed(gradient, x, y):
    return change_point(change_point(gradient(change_point(x, y)), gradient(x), -1),
                        gradient(y), -1)


def trace_pairing(x, y):
    return dot(x[:3], y[:3]) + 2 * dot(x[3:], y[3:])


def chart_table(gradient, a, b, c):
    frame = [ONE27, a, b, c]
    for x, y in ((a, b), (b, c), (c, a)):
        z = crossed(gradient, x, y)
        frame.append(change_point(tuple(Fraction(sum(z[:3]), 2) * t for t in ONE27), z, -1))
    crosses = {(i, j): crossed(gradient, frame[i], frame[j])
               for i, j in combinations_with_replacement(range(len(frame)), 2)}
    return [trace_pairing(crosses[i, j], frame[k])
            for i, j, k in combinations_with_replacement(range(len(frame)), 3)]


def jordan_square(point):
    d, x = split_albert(point)
    square = tuple(d[i] ** 2 + sum(dot(x[j], x[j]) for j in range(3) if i != j)
                   for i in range(3))
    cross = (oct_mul(conj(x[2]), x[1]), oct_mul(x[2], x[0]), oct_mul(x[1], conj(x[0])))
    return make_albert(square, *(change_point(cross[i], x[i], sum(d) - d[i]) for i in range(3)))


def rank_hessians(norm):
    bases = [axis(i, 27) for i in range(27)]
    ranks = []
    for k in (1, 2, 3):
        x = tuple(int(i < k) for i in range(27))
        # Centered differences isolate the mixed degree-two term of a cubic.
        def entry(u, v):
            return sum(s * t * norm(change_point(change_point(x, u, s), v, t))
                       for s, t in product((1, -1), repeat=2))
        ranks.append(rational_rank([[entry(u, v) for v in bases] for u in bases]))
    return ranks


def skew_forms():
    basis = [axis(i, 27) for i in range(27)]
    hyperplane = [change_point(basis[i], basis[2], -1) for i in (0, 1)] + basis[3:]

    def trace_free_coordinates(point):
        tr = sum(point[:3])
        return (3 * point[0] - tr, 3 * point[1] - tr) + tuple(3 * x for x in point[3:])

    def skew_pairing(x, y):
        u, v = [trace_free_coordinates(a) for a in (x, y)]
        return sum(u[i] * v[i + 1] - v[i] * u[i + 1] for i in range(0, len(u), 2)) // 3

    standard = [[skew_pairing(x, y) for y in basis] for x in basis]
    restricted = [[skew_pairing(x, y) for y in hyperplane] for x in hyperplane]
    require(all(dot(row, ONE27) == 0 for row in standard), "trace line in kernel")
    trace = [[trace_pairing(x, y) for y in basis] for x in basis]
    zero = [0] * len(basis)
    omega = [[0] + zero + zero + [1]]
    omega += [[0] + zero + row + [0] for row in trace]
    omega += [[0] + [-t for t in row] + zero + [0] for row in trace]
    omega += [[-1] + zero + zero + [0]]
    require(all(a == -b for row, col in zip(omega, zip(*omega)) for a, b in zip(row, col)),
            "Freudenthal alternating form")
    return {"corank_matrix": standard, "corank_rank": rational_rank(standard),
            "corank_restricted_det": integer_det(restricted), "omega_dimension": len(omega),
            "omega_det": integer_det(omega)}


def g2_albert():
    a = make_albert((1, 0, -1))
    b = make_albert((0, 0, 0), axis(0), axis(0), axis(1))
    c = make_albert((0, 0, 0), axis(2), axis(4), axis(6))
    indices = [3 + 8 * k + d for k, d in enumerate((3, 5, 7))]

    def phi(x, y, z):
        return dot(x, oct_mul(y, z))

    def psi(x, y, z, w):
        return Fraction(dot(change_point(oct_mul(oct_mul(x, y), z), oct_mul(x, oct_mul(y, z)), -1), w), 2)

    def evaluate(point):
        quartet = [axis(1), *split_albert(point)[1]]
        return [phi(*triple) for triple in combinations(quartet, 3)], psi(*quartet)

    values, intercept = evaluate(c)
    phi_slopes, psi_slopes, framed = [], [], []
    for index, direction in zip(indices, (3, 5, 7)):
        shifted, form = evaluate(change_point(c, axis(index, 27)))
        phi_slopes.append([x - y for x, y in zip(shifted, values)])
        psi_slopes.append(int(form - intercept))
        framed.append(-4 * sum(phi(axis(1), axis(direction), axis(j)) for j in (2, 4, 6)))

    datasets = {}
    for label, gradient, norm in (("unconjugated", model_gradient, norm_model),
                                  ("albert", true_gradient, norm_albert)):
        baseline = chart_table(gradient, a, b, c)
        quadratic, moved = [], []
        for index in indices:
            direction = axis(index, 27)
            plus = chart_table(gradient, a, b, change_point(c, direction))
            minus = chart_table(gradient, a, b, change_point(c, direction, -1))
            double = chart_table(gradient, a, b, change_point(c, direction, 2))
            coefficients = [x - y for x, y in zip(plus, baseline)]
            require(plus == minus and all(t == y + 4 * x for t, x, y in
                                          zip(double, coefficients, baseline)),
                    "table has zero odd part and degree at most two")
            quadratic.append([str(x) for x in coefficients])
            moved.append(sum(bool(x) for x in coefficients))
        witness = make_albert((0, 0, 0), axis(1), axis(2), axis(3))
        square = jordan_square(witness)
        together = jordan_square(change_point(witness, gradient(witness)))
        adj_square = jordan_square(gradient(witness))
        adjugate_product = tuple(Fraction(a - b - c, 2) for a, b, c in zip(together, square, adj_square))
        norm_value = norm(witness)
        datasets[label] = {"constant": list(map(str, baseline)), "quadratic": quadratic,
                           "moved_counts": moved, "size": len(baseline), "degree": 2 if any(moved) else 0,
                           "hessian_ranks": rank_hessians(norm), "witness_norm": norm_value,
                           "witness_adjugate_scalar": str(adjugate_product[0]),
                           "witness_adjugate_identity": adjugate_product == tuple(norm_value * x for x in ONE27)}
    return {"directions": indices, "phi_intercept": values, "phi_slopes": phi_slopes,
            "psi_intercept": int(intercept), "psi_slopes": psi_slopes,
            "q8_slopes": [-4 * slope for slope in psi_slopes], "framed_slopes": framed,
            "tables": datasets}


def compute_v3():
    return {"coxeter": coxeter_cone(), "g2_albert": g2_albert(), "skew": skew_forms()}


class MathFailure(Exception):
    """A mathematical or certificate check failed."""


def require(condition, message):
    if not condition:
        raise MathFailure(message)


def in_scope_r2(background, tables, minor_specs):
    # Hdg implies positivity on the first two coordinates for any b>=0.
    principal = ((0, 0), (1, 1), (0, 1), (1, 0))
    return (principal in minor_specs and background == mat_transpose(background)
            and all(x >= 0 for matrix in [background, *tables] for row in matrix for x in row))


def headline_rows(values):
    one, two, three = (values[str(i)] for i in (1, 2, 3))
    flags, gram = two["flags"], two["rank_two"]
    cone, forms, skew = three["coxeter"], three["g2_albert"], three["skew"]
    table = forms["tables"]["albert"]
    c_entry = list(combinations_with_replacement(range(7), 3)).index((3, 3, 3))
    curve = two["curve"]
    rows = {
        "Seidel multiplicity bound and minimum dimension": [one["cs_bound"], one["d_min"]],
        "Seidel passing trace cube and negative triangles": [one["passing_trace3"], one["passing_t_minus"]],
        "Seidel excluded trace cube and residue": [one["refuted_trace3"], one["refuted_trace3_mod"]],
        "Gram triple numerators and denominator": [one["gram3_det_values"], one["gram3_den_cubed"]],
        "Gram quadruple numerators, counts and denominator": [
            one["gram4_det_values"], list(one["gram4_det_counts"].values()), one["gram4_den_fourth"]],
        "Sylvester cases and positive forms": gram["sweep"],
        "Regulator determinants": [gram["examples"][k]["determinants"][0]
                                   for k in ("headline", "max_entry", "absolute_det")],
        "Elliptic curve invariants (c4, c6, discriminant, j)": [curve[k] for k in ("c4", "c6", "delta", "j")],
        "Coxeter units, products, rays and ray rank": [cone[k] for k in ("units", "unit_products", "rays", "ray_rank")],
        "Polar orbit sizes and incidences per vertex": [cone["orbit_sizes"], cone["incidence_per_vertex"]],
        "Polar incidences per unit and in total": [cone["incidence_per_unit"], cone["incidence_total"]],
        "Facets from constructed polar vertices, by pair and in total": [
            cone["facet_pair_counts"], cone["facets_from_constructed_vertices"]],
        "Chosen normal rows, determinant and prime factors": [
            len(cone["normals"]), cone["normal_det"], cone["normal_det_factors"]],
        "Associator slopes and both sign readings": [forms[k] for k in ("psi_slopes", "q8_slopes", "framed_slopes")],
        "Chart size, degree and moved counts": [table["size"], table["degree"], table["moved_counts"]],
        "Chart constant for the C triple, Albert and older cubic": [
            int(forms["tables"][name]["constant"][c_entry]) for name in ("albert", "unconjugated")],
        "Hessian ranks": table["hessian_ranks"],
        "Skew rank and restricted determinant": [skew["corank_rank"], skew["corank_restricted_det"]],
        "Freudenthal dimension and determinant": [skew["omega_dimension"], skew["omega_det"]],
    }
    for label, item in flags.items():
        backgrounds = item["backgrounds"]
        rows[f"Width {label} Pascal window and both-pass scale"] = [backgrounds["pascal"][k] for k in ("window", "both")]
        rows[f"Width {label} shift-three leading-minor window and both-pass scale"] = [
            backgrounds["shift3"][k] for k in ("window", "both")]
        rows[f"Width {label} shift-three quadratic-form window and both-pass scale"] = [
            backgrounds["shift3_form"][k] for k in ("window", "both")]
        rows[f"Width {label} diagonal-background obstruction counts"] = item["identity_obstructions"]
    return rows


def formatted_results(rows):
    return "\n".join(f"| {name} | `{json.dumps(value)}` |" for name, value in rows.items())


def build_certificates(root):
    values = {str(i): compute() for i, compute in enumerate((compute_v1, compute_v2, compute_v3), 1)}
    results = headline_rows(values)
    paths = [root.joinpath(n) for n in ("MANUSCRIPT.md", "README.md", "STUDY_REPORT.md")]
    manuscript = paths[0].read_text(encoding="ascii")
    start, stop = "<!-- RESULTS-START -->", "<!-- RESULTS-END -->"
    _, marker, tail = manuscript.partition(start)
    block, end, _ = tail.partition(stop)
    expected = "| Computation | Exact value |\n|---|---|\n" + formatted_results(results)
    require(marker and end and block.strip() == expected, "manuscript result table")
    return {"scheme": "hg-r4-certificates-v2", "independently_computed": values,
            "headline_results": results,
            "document_digests": {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path("."))
    parser.add_argument("--out", type=Path)
    parser.add_argument("--vector", choices=("1", "2", "3"))
    args = parser.parse_args()
    try:
        if args.vector:
            calculations = {"1": compute_v1, "2": compute_v2, "3": compute_v3}
            cert = calculations[args.vector]()
        else:
            cert = build_certificates(args.root)
    except MathFailure as exc:
        print("MATH REFUSE " + json.dumps(str(exc)))
        return 1
    blob = json.dumps(cert, indent=2, sort_keys=True) + "\n"
    if args.out:
        args.out.write_text(blob, encoding="ascii")
    else:
        sys.stdout.write(blob)
    return 0


if __name__ == "__main__":
    sys.exit(main())
