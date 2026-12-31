#!/usr/bin/env python3
"""Independently derive the certificate fields and validate exact JSON types."""

import argparse
import hashlib
import json
import sys
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, gcd, prod
from pathlib import Path

N75 = 75
LAM = -7
LAW_MOD = 4
PASSING = [(-7, 45), (9, 9), (11, 20), (14, 1)]
REF_ROOT = -7
REF_ROOT_MULT = 45
REF_S = 21
REF_P = 109
REF_MULT = 15
POW7_EXP = 5
GRAM_DEN = 7
PRIOR_DENS = [18033911, 45395707, 226978535]

HEAD_Q = [[2, 1], [1, 2]]
HEAD_CF = [[3, 1], [1, 3]]
HEAD_PHI = [[0, 2], [2, 0]]
HEAD_G = [[1, 2], [2, 1]]
HEAD_QG = 4
FRZ_PHI = [[0, -2], [-1, 0]]
FRZ_G = [[1, -2], [-2, 2]]
FRZ_QG = 2
FRZ_Q = [[1, -1], [-1, 2]]
FRZ_CF = [[3, 0], [0, 3]]
ADV_PHI = [[1, 2], [2, -1]]
ADV_G = [[1, -2], [-2, 3]]
ADV_QG = 5
ADV_Q = [[1, -1], [-1, 2]]
ADV_CF = [[1, 0], [0, 1]]

def factor_wheel(n):
    """Prime factors via a 6k plus-or-minus 1 wheel, ascending."""
    out = []
    m = n
    for p in (2, 3):
        while m % p == 0:
            out.append(p)
            m = divmod(m, p)[0]
    d = 5
    step = 2
    while d * d <= m:
        while m % d == 0:
            out.append(d)
            m = divmod(m, d)[0]
        d = d + step
        step = 6 - step
    if m > 1:
        out.append(m)
    return sorted(out)


def switched_grams(size):
    # Switch the first row to all plus. Each representative has 2**(size-1)
    # preimages under this normalization. Expand the determinant by permutations.
    free = list(combinations(range(1, size), 2))
    counts = Counter()
    for signs in product((1, -1), repeat=len(free)):
        weights = dict(zip(free, signs))
        total = 0
        for order in permutations(range(size)):
            inversions = sum(order[i] > order[j] for i, j in combinations(range(size), 2))
            factors = [GRAM_DEN if i == j else weights.get(tuple(sorted((i, j))), 1)
                       for i, j in enumerate(order)]
            total += (1 - 2 * (inversions % 2)) * prod(factors)
        counts[total] += 1 << (size - 1)
    return counts


def recompute_v1():
    num = N75 * (N75 - 1)
    den = LAM * LAM + N75 - 1
    bound = 0
    while (bound + 1) * den <= num:
        bound = bound + 1
    remainder = num - bound * den

    cubic = N75 * (N75 - 1) * (N75 - 2)
    law_res = cubic - divmod(cubic, LAW_MOD)[0] * LAW_MOD

    tr1 = sum(m * r for r, m in PASSING)
    tr2 = sum(m * r * r for r, m in PASSING)
    tr3 = sum(m * r * r * r for r, m in PASSING)
    tr3_mod = tr3 - divmod(tr3, LAW_MOD)[0] * LAW_MOD
    triangle_weight = 2 * factorial(3)
    tq, trem = divmod(cubic - tr3, triangle_weight)

    # Refuted spectrum: linear part direct, quadratic part via Vieta.
    rtr1 = REF_ROOT_MULT * REF_ROOT + REF_MULT * REF_S
    quad_p2 = REF_S * REF_S - 2 * REF_P
    quad_p3 = REF_S * REF_S * REF_S - 3 * REF_S * REF_P
    rtr2 = REF_ROOT_MULT * REF_ROOT * REF_ROOT + REF_MULT * quad_p2
    rtr3 = REF_ROOT_MULT * REF_ROOT * REF_ROOT * REF_ROOT + REF_MULT * quad_p3
    rtr3_mod = rtr3 - divmod(rtr3, LAW_MOD)[0] * LAW_MOD

    pow7 = prod([7] * POW7_EXP)
    facts = [factor_wheel(x) for x in PRIOR_DENS]
    divis = [divmod(x, pow7)[1] == 0 for x in PRIOR_DENS]
    binom = comb(N75 - 1, 2)

    g3, g4 = (switched_grams(k) for k in (3, 4))
    g3v, g4v = sorted(g3), sorted(g4)

    return {
        "order": N75,
        "eigenvalue": LAM,
        "angle_denominator": GRAM_DEN,
        "triangle_coefficient": triangle_weight,
        "cs_numerator": num,
        "cs_denominator": den,
        "cs_bound": bound,
        "cs_remainder": remainder,
        "d_min": N75 - bound,
        "mult_forced": bound,
        "n_cubic": cubic,
        "law_modulus": LAW_MOD,
        "law_residue": law_res,
        "passing_trace": tr1,
        "passing_trace2": tr2,
        "passing_trace3": tr3,
        "passing_trace3_mod": tr3_mod,
        "passing_t_minus": tq,
        "passing_t_remainder": trem,
        "refuted_trace": rtr1,
        "refuted_trace2": rtr2,
        "refuted_trace3": rtr3,
        "refuted_trace3_mod": rtr3_mod,
        "refuted_fails_law": rtr3_mod != law_res,
        "pow7_value": pow7,
        "denominator_factorizations": facts,
        "denominators_divisible_by_pow7": divis,
        "binom_74_2": binom,
        "den2_is_pow7_times_binom": PRIOR_DENS[1] == pow7 * binom,
        "denominators_divisible_by_triangle_count": [not divmod(d, binom)[1] for d in PRIOR_DENS],
        "gram3_det_values": g3v,
        "gram3_det_counts": {str(k): g3[k] for k in g3v},
        "gram3_den_cubed": GRAM_DEN ** 3,
        "gram4_det_values": g4v,
        "gram4_det_counts": {str(k): g4[k] for k in g4v},
        "gram4_den_fourth": GRAM_DEN ** 4,
    }



def expand_flags(directions):
    # Expand by choosing a term from every factor in a single product.
    choices = [[(0, 0, 1), (a, b, -1)] for a, b in directions]
    choices.extend([[(0, 1, 1), (1, 0, -1)]] * 2)
    width = max(sum(max(term[k] for term in factor) for factor in choices) for k in (0, 1))
    grid = [[0] * (width + 1) for _ in range(width + 1)]
    for selection in product(*choices):
        row, col, signs = zip(*selection)
        grid[sum(row)][sum(col)] += prod(signs)
    return grid


def flag_inequalities(n):
    squares = []
    logs = []
    for r, s in combinations(range(n), 2):
        squares.extend(((r, c), (s, d), (r, d), (s, c))
                       for c, d in combinations(range(n), 2))
    for i, j in product(range(n), repeat=2):
        if 0 < i < n - 1:
            logs.append(((i, j), (i, j), (i - 1, j), (i + 1, j)))
        if 0 < j < n - 1:
            logs.append(((i, j), (i, j), (i, j - 1), (i, j + 1)))
    return squares, logs


def gap_coefficients(background, offset, positions):
    u, v, w, z = [background[i][j] for i, j in positions]
    a, b, c, d = [offset[i][j] for i, j in positions]
    return (a * b - c * d, u * b + v * a - w * d - z * c, u * v - w * z)


def polynomial_value(coefficients, b):
    total = 0
    for value in reversed(coefficients):
        total = total * b + value
    return total


def coefficient_tail(polynomials):
    # Past cap, ordinary powers of b-cap have nonnegative coefficients.
    # Any positive-leading polynomial has such a shift. Look below cap too.
    cap = 0
    for coefficients in polynomials:
        degree = max((k for k, c in enumerate(coefficients) if c), default=0)
        demand(coefficients[degree] > 0, "eventual leading sign")
        candidate = 0
        derivatives = [[comb(j, i) * coefficients[j] for j in range(i, degree + 1)]
                       for i in range(degree + 1)]
        while any(polynomial_value(row, candidate) <= 0 for row in derivatives):
            candidate = max(1, 2 * candidate)
        cap = max(cap, candidate)
    passes = [b for b in range(cap + 1)
              if all(polynomial_value(row, b) > 0 for row in polynomials)]
    demand(len(passes) == cap - passes[0] + 1, "gaps in positivity pass set")
    return passes[0]


def minor_polynomial(matrix, offset, size):
    # Subset Laplace expansion. Each subset remembers the polynomial for
    # the selected columns and the first popcount(subset) rows.
    cache = {0: [1]}
    for mask in range(1, 1 << size):
        picked = [j for j in range(size) if mask & (1 << j)]
        row = len(picked) - 1
        coeffs = [0] * (row + 2)
        parity = 1 - 2 * (row % 2)
        for j in picked:
            for k, value in enumerate(cache[mask ^ (1 << j)]):
                coeffs[k] += parity * value * offset[row][j]
                coeffs[k + 1] += parity * value * matrix[row][j]
            parity = -parity
        cache[mask] = coeffs
    return cache[(1 << size) - 1]


def adjacent_restriction(matrix):
    # Apply the basis rows (e_i-e_(i+1)) on the left, then on the right.
    left = [[x - y for x, y in zip(r, s)] for r, s in zip(matrix, matrix[1:])]
    return [[x - y for x, y in zip(row, row[1:])] for row in left]


def flag_analysis(m, a, locations):
    restricted_m, restricted_a = [adjacent_restriction(x) for x in (m, a)]
    full = [minor_polynomial(m, a, k) for k in range(1, len(m) + 1)]
    small = [minor_polynomial(restricted_m, restricted_a, k) for k in range(1, len(m))]
    gaps = [gap_coefficients(m, a, spec) for spec in locations]
    h, d = [coefficient_tail(family) for family in (gaps, full + small)]
    return {"hdg": h, "minors": d, "combined": max(h, d)}, (full, small, gaps)


def rederive_flags():
    result = {}
    for more in ((), ((2, 1), (1, 2))):
        axes = ((1, 0), (0, 1), (1, 1))
        grid = expand_flags(axes + more)
        n = len(grid)
        demand(list(map(tuple, grid)) == list(zip(*grid)), "table transposition")
        plus = [[(abs(x) + x) // 2 for x in row] for row in grid]
        minus = [[(abs(x) - x) // 2 for x in row] for row in grid]
        vectors = axes + ((1, -1),) + more
        positions = list(product(range(n), repeat=2))
        for v, w in vectors:
            offsets = {i * w - j * v for i, j in positions}
            demand(all(sum(grid[i][j] for i, j in positions if i * w - j * v == k) == 0
                       for k in offsets), "line projection")
        row_margins = list(map(sum, plus))
        total = sum(row_margins)
        centers = [str(sum(Q(index, total) * weight for index, weight in enumerate(margins)))
                   for margins in (row_margins, list(map(sum, zip(*plus))))]
        squares, logs = flag_inequalities(n)
        all_gaps = squares + logs
        base = [[comb(i + j + 2, j + 1) for j in range(n)] for i in range(n)]
        third = [[comb(i + j + 3, j + 1) for j in range(n)] for i in range(n)]
        sym = [[a + b for a, b in zip(row, col)] for row, col in zip(third, zip(*third))]
        cases = {}
        for tag, m, factor in (("pascal", base, 1), ("shift3", third, 1), ("shift3_form", sym, 2)):
            analyses = [flag_analysis(m, [[factor * x for x in row] for row in t], all_gaps)
                        for t in (plus, minus)]
            limits, families = zip(*analyses)
            both = max(item["combined"] for item in limits)
            cases[tag] = {"matrix": m, "table_multiplier": factor, "thresholds": list(limits),
                          "both": both, "window": [limits[1]["combined"], both - 1]}
            if tag == "pascal":
                certificates = []
                for full, short, gaps in families:
                    values = [polynomial_value(g, both) for g in gaps]
                    certificates.append({
                        "leading": [polynomial_value(g, both) for g in full],
                        "primitive_leading": [polynomial_value(g, both) for g in short],
                        "min_minor": min(values[:len(squares)]), "min_log": min(values[len(squares):]),
                    })
        identity = [[int(i == j) for j in range(n)] for i in range(n)]
        counts = []
        for table in (plus, minus):
            blocked = {positions for positions in all_gaps
                       if (p := gap_coefficients(identity, table, positions))[0] <= 0
                       and p[1:] == (0, 0)}
            open_off_diagonal = [positions for positions in all_gaps if positions in blocked
                                 and not any(i == j for i, j in positions)]
            demand(blocked, "identity background obstruction")
            counts.append([sum(spec in blocked for spec in all_gaps), len(open_off_diagonal)])
        result[str(n - 1)] = {
            "A_plus": plus, "A_minus": minus, "margins": row_margins, "mass": total,
            "centroid": centers, "directions": list(vectors),
            "support": sum(bool(x) for row in grid for x in row), "hdg_inequalities": len(all_gaps),
            "backgrounds": cases, "identity_obstructions": counts, "r2_excluded_by_principal_minor": (base == list(map(list, zip(*base)))
                and all(v >= 0 for row in base + plus + minus for v in row)
                and any(spec == ((0, 0), (1, 1), (0, 1), (1, 0)) for spec in squares)),
            "pascal_certificates": certificates,
        }
    return result


def rederive_framing():
    # Work in F3[X]/(X^2+1) by comparing real and imaginary coordinates
    # of x+c*conj(y), conj(y) against x,y.
    p = 3
    frame_rows, fixed = [], {}
    for a, b in ((0, 0), (1, 0), (2, 0), (0, 1)):
        possible_y = [(u, v) for u, v in product(range(p), repeat=2)
                      if (2 * v) % p == 0 and (a * u + b * v) % p == 0]
        fixed[str((a, b))] = p * len(possible_y)
        # Trace of c times the two off-diagonal frame vectors.
        trace = (a - (-a)) % p
        frame_rows.append([a, b, trace, (-trace ** 2) % p])
    def polynomial_product(x, y):
        coefficients = [0, 0, 0]
        for (i, a), (j, b) in product(enumerate(x), enumerate(y)):
            coefficients[i + j] += a * b
        return ((coefficients[0] - coefficients[2]) % p, coefficients[1] % p)

    def transformed_diagonal_gauge(d):
        units = product(range(p), repeat=2)
        inverse = next(x for x in units if polynomial_product(x, d) == (1, 0))
        conjugated_d = (d[0], (-d[1]) % p)
        return [list(conjugated_d), list(polynomial_product(inverse, conjugated_d))]

    fixed_unit = transformed_diagonal_gauge((2, 0))
    imaginary = transformed_diagonal_gauge((0, p - 1))
    return {"fixed_vectors": fixed, "framed_mod3": frame_rows, "unit_action": fixed_unit[0],
            "imaginary_gauge": imaginary}


def rederive_regulators():
    models = {
        "headline": (HEAD_PHI, HEAD_G, HEAD_QG, HEAD_Q, HEAD_CF),
        "max_entry": (FRZ_PHI, FRZ_G, FRZ_QG, FRZ_Q, FRZ_CF),
        "absolute_det": (ADV_PHI, ADV_G, ADV_QG, ADV_Q, ADV_CF),
    }

    def determinant(m):
        first, second = zip(*m)
        return first[0] * second[1] - first[1] * second[0]

    def quadratic(m, v):
        x, y = v
        return m[0][0] * x * x + (m[0][1] + m[1][0]) * x * y + m[1][1] * y * y

    def operate(m, v):
        return tuple(sum(x * y for x, y in zip(row, v)) for row in m)

    examples = {}
    for key, (phi, g, scale, q, c) in models.items():
        for v in ((1, 0), (0, 1), (1, 1)):
            pv = operate(phi, v)
            demand(operate(c, pv) == operate(phi, operate(c, v)), "filter law")
            demand(all(quadratic(m, pv) == scale * quadratic(m, v) for m in (g, q)),
                   "similitude of quadratic forms")
        invariants = [determinant(m) for m in (g, q, c)]
        demand(g[0][0] > 0 and g[1][1] > 0 and invariants[0] < 0
               and q[0][0] > 0 and c[0][0] > 0 and min(invariants[1:]) > 0, "matrix signs")
        det_phi = determinant(phi)
        demand(phi[0][0] == -phi[1][1] and -det_phi == scale, "characteristic polynomial")
        # A positive leading entry lets us read the inertia from the LDL pivots.
        pivots = (g[0][0], Q(invariants[0], g[0][0]))
        signature = [sum(p > 0 for p in pivots), sum(p < 0 for p in pivots), pivots.count(0)]
        examples[key] = {"input": [phi, g, scale, q, c], "determinants": invariants,
                         "phi_det": det_phi, "gram_signature": signature}
    sweep = Counter()
    for a, c, abs_b in product(range(-3, 4), range(-3, 4), range(4)):
        b2 = abs_b ** 2
        # Positive diagonal and a strict geometric-mean bound on |b|.
        geometric = a > 0 and c > 0 and b2 < a * c
        demand(geometric == (a > 0 and a * c - b2 > 0), "Sylvester by geometric mean")
        sweep[geometric] += 1 + bool(abs_b)
    candidates = [(m, k * k - a * c)
                  for m in (1, 2) for k in range(m + 1)
                  for a, c in combinations_with_replacement(range(1, m + 1), 2) if k * k > a * c]
    return {"examples": examples, "sweep": [sum(sweep.values()), sweep[True]],
            "max_entry_minimum": list(min(candidates))}


def short_weierstrass():
    # Complete the y square and shift x to remove the x^2 term.
    a2, a3, a4 = 1, 1, -2
    p = a4 - Q(a2 ** 2, 3)
    r = Q(a3 ** 2, 4) - Q(a2 * a4, 3) + Q(2 * a2 ** 3, 27)
    c4, c6 = -48 * p, -864 * r
    disc = -16 * (4 * p ** 3 + 27 * r ** 2)
    return {"coefficients": [0, a2, a3, a4, 0], "c4": c4.numerator, "c6": c6.numerator,
            "delta": disc.numerator, "j": str(Q(c4 ** 3, disc)),
            "identity_gap": (c4 ** 3 - c6 ** 2).numerator}


def recompute_v2():
    return {"framing": rederive_framing(), "rank_two": rederive_regulators(),
            "curve": short_weierstrass(), "flags": rederive_flags()}


def star_conjugate(x):
    return x[:1] + tuple(-n for n in x[1:])


def doubling_multiply(x, y):
    """Cayley-Dickson multiplication, starting with integer scalars."""
    if len(x) == 1:
        return (x[0] * y[0],)
    half = len(x) // 2
    a, b, c, d = x[:half], x[half:], y[:half], y[half:]
    ac = doubling_multiply(a, c)
    db = doubling_multiply(star_conjugate(d), b)
    da = doubling_multiply(d, a)
    bc = doubling_multiply(b, star_conjugate(c))
    return tuple(u - v for u, v in zip(ac, db)) + tuple(u + v for u, v in zip(da, bc))


def basis_vectors(n):
    return [tuple(int(i == j) for j in range(n)) for i in range(n)]


O_BASIS = basis_vectors(8)
J_BASIS = basis_vectors(27)
TABLE_BY_OUTPUT = tuple(
    tuple((i, j, v) for i, x in enumerate(O_BASIS) for j, y in enumerate(O_BASIS)
          if (v := doubling_multiply(x, y)[k]))
    for k in range(8)
)


def oct_product(x, y):
    ny = [(j, b) for j, b in enumerate(y) if b]
    if len(ny) > 3 or sum(map(bool, x)) > 3:
        return tuple(sum(x[i] * y[j] * s for i, j, s in terms) for terms in TABLE_BY_OUTPUT)
    return tuple(sum(x[i] * b * s for i, j, s in terms for m, b in ny if j == m and x[i])
                 for terms in TABLE_BY_OUTPUT)


def pairing(x, y):
    return sum(map(lambda xy: xy[0] * xy[1], zip(x, y)))


def elimination(rows):
    """Rational row echelon form, tracking pivot product and row swaps."""
    remaining = [[Q(x) for x in row] for row in rows]
    dim = len(remaining[0])
    rank = 0
    det = Q(1)
    for j in range(dim):
        index = next((i for i in range(rank, len(remaining)) if remaining[i][j]), None)
        if index is None:
            continue
        if index != rank:
            remaining[index], remaining[rank] = remaining[rank], remaining[index]
            det = -det
        pivot = remaining[rank][j]
        det *= pivot
        tail = [Q(value, pivot) for value in remaining[rank][j:]]
        for i in range(rank + 1, len(remaining)):
            multiple = remaining[i][j]
            if multiple:
                remaining[i][j:] = [x - multiple * y for x, y in zip(remaining[i][j:], tail)]
        rank += 1
        if rank == len(remaining):
            break
    return rank, det if rank == dim == len(remaining) else Q(0)


def modular_rank(rows):
    # A lower bound for rational rank. For active rays the nonzero
    # supporting normal gives the matching upper bound.
    p = 1009
    pivots = {}
    for row in rows:
        vector = [x % p for x in row]
        for i in range(len(vector)):
            if not vector[i]:
                continue
            if i not in pivots:
                inverse = pow(vector[i], -1, int(p))
                pivots[i] = [inverse * x % p for x in vector[i:]]
                break
            scale = vector[i]
            vector[i:] = [(x - scale * y) % p for x, y in zip(vector[i:], pivots[i])]
    return len(pivots)


def code_roots():
    # The affine binary hyperplanes on F_2^3 give the extended Hamming code.
    # Swap the first two labels to obtain the Coxeter order in this basis.
    reorder = (1, 0, 2, 3, 4, 5, 6, 7)
    words = {tuple(((a & i).bit_count() + b) % 2 for i in reorder)
             for a, b in product(range(8), range(2))}
    units = set()
    for x in product(range(-2, 3), repeat=8):
        if sum(v * v for v in x) == 4 and tuple(v % 2 for v in x) in words:
            units.add(x)
    # Check multiplication and the norm by the computed Cayley-Dickson table.
    unit_products = 0
    for x, y in product(units, repeat=2):
        xy = tuple(sum(x[i] * y[j] * s for i, j, s in terms) for terms in TABLE_BY_OUTPUT)
        demand(tuple(2 * z for z in map(lambda t: t // 2, xy)) == xy
               and tuple(t // 2 for t in xy) in units, "Cayley-Dickson product leaves the unit set")
        unit_products += 1
    supports = [tuple(i for i, bit in enumerate(word) if bit) for word in sorted(words) if sum(word) == 4]
    return units, supports, unit_products


def sign_quotient_orbit(seed, supports):
    # Coordinate sign changes are root reflections. Work modulo them, then
    # enumerate the full sign fiber. For a support, fix the first sign
    # since opposite roots give the same reflection.
    seen = {seed}
    frontier = {seed}
    signed = [(support, (1,) + signs) for support in supports
              for signs in product((1, -1), repeat=3)]
    while frontier:
        new = set()
        for point, (support, signs) in product(frontier, signed):
            twice = sum(point[i] * s for i, s in zip(support, signs))
            demand(twice % 2 == 0, "reflection orbit denominator")
            image = list(point)
            for i, s in zip(support, signs):
                image[i] = abs(point[i] - s * (twice // 2))
            new.add(tuple(image))
        frontier = new - seen
        seen.update(frontier)
    return seen


def rederive_coxeter():
    roots, supports, products = code_roots()
    for indices in supports:
        for u in roots:
            total = sum(u[i] for i in indices)
            demand(total % 2 == 0 and tuple(x - (total // 2) * (i in indices)
                                              for i, x in enumerate(u)) in roots,
                   "support reflection symmetry")
    root_orbit = sign_quotient_orbit((2, 0, 0, 0, 0, 0, 0, 0), supports)
    demand(root_orbit == {tuple(map(abs, r)) for r in roots}, "root orbits modulo signs")
    gram = Counter(r[0] for r in roots)
    seeds = (((0, 0, 2, 2, 0, 0, 0, 0), 2), ((3, 1, 1, 1, 1, 1, 1, 1), 3))
    orbit_sizes, incident, denominators = [], [], []
    primes = set()
    for seed, denominator in seeds:
        orbit = sign_quotient_orbit(seed, supports)
        orbit_sizes.append(sum(1 << sum(map(bool, point)) for point in orbit))
        active = [u for u in roots if pairing(seed, u) == 2 * denominator]
        demand(all(pairing(seed, u) <= 2 * denominator for u in roots)
               and modular_rank(active) == len(seed), "polar vertex support")
        incident.append(len(active))
        coordinates = {Q(x, denominator) for point in orbit for x in point}
        denominators.append(sorted({v.denominator for v in coordinates}))
        primes.update(p for v in coordinates if v for p in factor_wheel(v.numerator))
    demand(Q(pairing(seeds[0][0], seeds[0][0]), seeds[0][1] ** 2)
           != Q(pairing(seeds[1][0], seeds[1][0]), seeds[1][1] ** 2), "polar norms differ")
    rays = [tuple(2 * x for x in e) for e in J_BASIS[:3]]
    for root, slot in product(roots, range(3)):
        r = [2, 2, 2] + [0] * 24
        r[slot] = 0
        index = 3 + 8 * slot
        r[index:index + 8] = root
        rays.append(tuple(r))
    base = [0, 0, 1, 1, 0, 0, 0, 0]
    normals, face_counts = [], Counter()
    for s, index in product(range(3), range(-1, 8)):
        support_diagonal = (s + 1) % 3
        denom = 3 if s == 0 and index in (0, 1) else 1
        if index < 0:
            variable = base
        elif denom == 3:
            variable = list(((3, 1), (-1, 3))[index]) + [1] * 6
        elif index in (2, 3):
            variable = [x * (-1 if j == index else 1) for j, x in enumerate(base)]
        else:
            variable = [int(j in (2, index)) for j in range(8)]
        row = [0] * 27
        row[support_diagonal] = denom
        start = 3 + 8 * s
        row[start:start + 8] = variable
        fixed = 3 + 8 * (3 - s - support_diagonal)
        row[fixed:fixed + 8] = [denom * x for x in base]
        pairings = [pairing(row, r) for r in rays]
        zeros = [r for r, value in zip(rays, pairings) if not value]
        demand(min(pairings) == 0 and modular_rank(zeros) == 26 and gcd(*row) == 1,
               "normal support and rational face rank")
        normals.append(row)
        face_counts[len(zeros)] += 1
    rank, determinant = elimination(normals)
    demand(rank == 27 and determinant.denominator == 1, "basis of normals")
    det = determinant.numerator
    a, b = orbit_sizes
    total = sum(occurrence * size for occurrence, size in zip(incident, orbit_sizes))
    facet_counts = [sum(x * y for x, y in pairs) for pairs in
                    ([(a, a)] * 3, [(a, b)] * 6, [(b, b)] * 3)]
    return {"units": len(roots), "unit_products": products, "gram_counts": [gram[i] for i in range(2, -3, -1)],
            "reflections": len({min(r, tuple(-x for x in r)) for r in roots}),
            "orbit_sizes": orbit_sizes, "incidence_per_vertex": incident, "incidence_total": total,
            "incidence_per_unit": divmod(total, len(roots))[0], "polar_vertices_constructed": sum(orbit_sizes),
            "facet_pair_counts": facet_counts, "facets_from_constructed_vertices": sum(facet_counts),
            "polar_denominators": denominators, "polar_numerator_primes": sorted(primes),
            "rays": len(set(rays)), "ray_rank": modular_rank(rays), "normals": normals,
            "normal_incidence": dict(face_counts), "normal_det": det, "normal_det_factors": factor_wheel(det)}


def perturb(vector, index, amount):
    return vector[:index] + (vector[index] + amount,) + vector[index + 1:]


def accumulate(vectors, weights):
    return tuple(sum(w * x for w, x in zip(weights, column)) for column in zip(*vectors))


IDENTITY_J = accumulate(J_BASIS[:3], (1, 1, 1))
TRACE_WEIGHTS = (1, 1, 1) + (2,) * 24


def direct_cubic(v, albert):
    a, b, c = v[:3]
    x, y, z = v[3:11], v[11:19], v[19:]
    diagonal = a * b * c - a * pairing(x, x) - b * pairing(y, y) - c * pairing(z, z)
    if albert:
        # Re((z*x)*conj(y)) = <z*x,y>.
        triple = pairing(oct_product(z, x), y)
    else:
        triple = pairing(oct_product(x, y), star_conjugate(z))
    return diagonal + 2 * triple


def polarize_cubic(x, y, z, norm):
    vectors = (x, y, z)
    return sum((2 * (size % 2) - 1) * norm(accumulate(terms, (1,) * size))
               for size in (1, 2, 3) for terms in combinations(vectors, size))


def gradient_by_difference(point, norm):
    return tuple((norm(perturb(point, i, 1)) - norm(perturb(point, i, -1))) * Q(1, 2 * weight)
                 for i, weight in enumerate(TRACE_WEIGHTS))


def table_evaluate(a, b, c, norm):
    frame = [IDENTITY_J, a, b, c]
    for x, y in ((a, b), (b, c), (c, a)):
        crossed = accumulate([gradient_by_difference(v, norm) for v in
                              (accumulate((x, y), (1, 1)), x, y)], (1, -1, -1))
        frame.append(accumulate((IDENTITY_J, crossed), (Q(sum(crossed[:3]), 2), -1)))
    norms = {}
    def cached_norm(vec):
        if vec not in norms:
            norms[vec] = norm(vec)
        return norms[vec]
    return [polarize_cubic(x, y, z, cached_norm)
            for x, y, z in combinations_with_replacement(frame, 3)]


def matrix_jordan(x, y):
    def matrix(v):
        a, b, c = v[:3]
        r, s, t = v[3:11], v[11:19], v[19:]
        return (((a,) + (0,) * 7, t, s), (star_conjugate(t), (b,) + (0,) * 7, r),
                (star_conjugate(s), star_conjugate(r), (c,) + (0,) * 7))

    a, b = matrix(x), matrix(y)

    def entry(i, j):
        terms = [oct_product(left[i][k], right[k][j])
                 for left, right in ((a, b), (b, a)) for k in range(3)]
        return accumulate(terms, (Q(1, 2),) * 6)

    return tuple(entry(i, i)[0] for i in range(3)) + entry(1, 2) + entry(0, 2) + entry(0, 1)


def hessians_by_polarization(norm):
    # Basis-coordinate second derivatives from the full polarization of N.
    ranks = []
    for p in (J_BASIS[0], accumulate(J_BASIS[:2], (1, 1)), IDENTITY_J):
        hessian = [[polarize_cubic(p, u, v, norm) for u in J_BASIS] for v in J_BASIS]
        ranks.append(elimination(hessian)[0])
    return ranks


def rederive_forms():
    a = accumulate(J_BASIS[:3], (1, 0, -1))
    b = accumulate([J_BASIS[i] for i in (3, 11, 20)], (1, 1, 1))
    c = accumulate([J_BASIS[i] for i in (5, 15, 25)], (1, 1, 1))
    directions = [6, 16, 26]
    quartet = [O_BASIS[i] for i in (1, 2, 4, 6)]

    def three(x, y, z):
        return pairing(oct_product(x, y), z)

    def four(w, x, y, z):
        # <(wx)y,z> = <wx,z*conj(y)> and <w(xy),z> = <xy,conj(w)*z>.
        left = pairing(oct_product(w, x), oct_product(z, star_conjugate(y)))
        right = pairing(oct_product(x, y), oct_product(star_conjugate(w), z))
        return Q(left - right, 2)

    base_three = [three(*subset) for subset in combinations(quartet, 3)]
    base_four = four(*quartet)
    first, second, framed = [], [], []
    for k, d in enumerate((3, 5, 7), 1):
        args = [tuple(0 for _ in range(8)) if i == k else vec for i, vec in enumerate(quartet)]
        args[k] = O_BASIS[d]
        first.append([three(*subset) if k in indices else 0
                      for indices, subset in zip(combinations(range(4), 3), combinations(args, 3))])
        second.append(four(*args).numerator)
        framed.append(sum(-4 * three(quartet[0], O_BASIS[d], x) for x in quartet[1:]))
    datasets = {}
    for key, albert in (("albert", True), ("unconjugated", False)):
        def norm(v):
            return direct_cubic(v, albert)
        baseline = table_evaluate(a, b, c, norm)
        quad, moved = [], []
        for direction in directions:
            samples = [table_evaluate(a, b, perturb(c, direction, t), norm) for t in (1, 2, 3)]
            q = []
            for y0, y1, y2, y3 in zip(baseline, *samples):
                delta1 = y1 - y0
                delta2 = y2 - 2 * y1 + y0
                delta3 = y3 - 3 * y2 + 3 * y1 - y0
                demand(delta3 == 0 and 2 * delta1 == delta2, "cubic table has an odd contribution")
                q.append(delta1)
            quad.append(list(map(str, q)))
            moved.append(sum(map(bool, q)))
        witness = accumulate([J_BASIS[i] for i in (4, 13, 22)], (1, 1, 1))
        value = norm(witness)
        adjugate = matrix_jordan(witness, gradient_by_difference(witness, norm))
        datasets[key] = {"constant": list(map(str, baseline)), "quadratic": quad,
                         "moved_counts": moved, "size": len(baseline), "degree": 2 * int(any(moved)),
                         "hessian_ranks": hessians_by_polarization(norm), "witness_norm": value,
                         "witness_adjugate_scalar": str(adjugate[0]),
                         "witness_adjugate_identity": adjugate == tuple(value * x for x in IDENTITY_J)}
    return {"directions": directions, "phi_intercept": base_three, "phi_slopes": first,
            "psi_intercept": base_four.numerator, "psi_slopes": second,
            "q8_slopes": [(-s) << 2 for s in second], "framed_slopes": framed, "tables": datasets}


def rederive_alternating():
    # In trace-split coordinates, set the trace line to zero and use
    # alternating unit blocks on successive pairs of trace-free coordinates.
    px = (Q(2, 3), Q(-1, 3), Q(-1, 3)) + (0,) * 24
    py = (Q(-1, 3), Q(2, 3), Q(-1, 3)) + (0,) * 24
    dual = [px, py, *J_BASIS[3:]]
    standard = [[sum(3 * (u[i] * v[j] - u[j] * v[i])
                     for u, v in zip(dual[::2], dual[1::2]))
                 for j in range(27)] for i in range(27)]
    demand(all(x.denominator == 1 for row in standard for x in map(Q, row)), "primitive form is integral")
    standard = [[int(x) for x in row] for row in standard]
    rank, _ = elimination(standard)
    e0, e1, e2 = J_BASIS[:3]
    basis = [accumulate((p, e2), (1, -1)) for p in (e0, e1)] + J_BASIS[3:]
    restricted = [[pairing(u, tuple(pairing(row, v) for row in standard))
                   for v in basis] for u in basis]
    demand(all(pairing(row, IDENTITY_J) == 0 for row in standard), "identity in skew kernel")
    _, determinant = elimination(restricted)
    # Build in interleaved scalar and trace-form pairs. Simultaneous
    # row/column permutation into (a,X,Y,b) preserves the determinant.
    weights = (1,) + TRACE_WEIGHTS
    dimension = 2 * len(weights)
    omega = [[0] * dimension for _ in range(dimension)]
    for i, weight in enumerate(weights):
        omega[2 * i][2 * i + 1] = weight
        omega[2 * i + 1][2 * i] = -weight
    omega_det = prod(-omega[i][i + 1] * omega[i + 1][i] for i in range(0, dimension, 2))
    return {"corank_matrix": standard, "corank_rank": rank, "corank_restricted_det": determinant.numerator,
            "omega_dimension": dimension, "omega_det": omega_det}


def recompute_v3():
    return {"coxeter": rederive_coxeter(), "g2_albert": rederive_forms(), "skew": rederive_alternating()}


class VerificationFailure(Exception):
    """A well-formed check detected a disagreement."""


def demand(test, explanation):
    if not test:
        raise VerificationFailure(explanation)


def validate_vectors(sealed):
    parts = sealed["independently_computed"]
    first, second, third = map(parts.__getitem__, ("1", "2", "3"))
    rank = second["rank_two"]
    examples = rank["examples"]
    c = second["curve"]
    xyz, g2, st = (third[tag] for tag in ("coxeter", "g2_albert", "skew"))
    table = g2["tables"]["albert"]
    # Lexicographic position of (3,3,3) after triples beginning below 3.
    c_entry = sum(comb(8 - i, 2) for i in range(3))
    observed = [
        [first["cs_bound"], first["order"] - first["cs_bound"]],
        [first["passing_trace3"], first["passing_t_minus"]],
        [first["refuted_trace3"], first["refuted_trace3"] % first["law_modulus"]],
        [first["gram3_det_values"], first["angle_denominator"] ** 3],
        [first["gram4_det_values"], [first["gram4_det_counts"][str(x)] for x in first["gram4_det_values"]],
         first["angle_denominator"] ** 4],
        rank["sweep"],
        [examples[x]["determinants"][0] for x in ("headline", "max_entry", "absolute_det")],
        [c["c4"], c["c6"], c["delta"], c["j"]],
        [xyz["units"], xyz["unit_products"], xyz["rays"], xyz["ray_rank"]],
        [xyz["orbit_sizes"], xyz["incidence_per_vertex"]],
        [xyz["incidence_per_unit"], sum(a * b for a, b in zip(xyz["orbit_sizes"], xyz["incidence_per_vertex"]))],
        [xyz["facet_pair_counts"], sum(xyz["facet_pair_counts"])],
        [len(xyz["normals"]), xyz["normal_det"], xyz["normal_det_factors"]],
        [g2["psi_slopes"], g2["q8_slopes"], g2["framed_slopes"]],
        [table["size"], table["degree"], table["moved_counts"]],
        [int(table["constant"][c_entry]), int(g2["tables"]["unconjugated"]["constant"][c_entry])],
        table["hessian_ranks"], [st["corank_rank"], st["corank_restricted_det"]],
        [st["omega_dimension"], st["omega_det"]],
    ]
    for flag in second["flags"].values():
        for key in ("pascal", "shift3", "shift3_form"):
            background = flag["backgrounds"][key]
            observed.append([background["window"], background["both"]])
        observed.append(flag["identity_obstructions"])
    return observed


def strict_json(pairs):
    output = dict(pairs)
    demand(len(output) == len(pairs), "duplicate JSON key")
    return output


def reject_constant(name):
    raise VerificationFailure("nonfinite JSON constant " + name)


def canonical(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"))


def verify_document_table(root, sealed):
    actual = validate_vectors(sealed)
    text = (root.joinpath("MANUSCRIPT.md")).read_text(encoding="ascii").splitlines()
    start, end = "<!-- RESULTS-START -->", "<!-- RESULTS-END -->"
    demand(text.count(start) == text.count(end) == 1, "missing or repeated results marker")
    rows = [x for x in text[text.index(start) + 1:text.index(end)] if x.startswith("|")][2:]
    parsed = {}
    for row in rows:
        label, cell = (x.strip() for x in row.strip("|").split("|"))
        demand(label not in parsed and cell.startswith("`") and cell.endswith("`"), "result row markup")
        parsed[label] = json.loads(cell[1:-1], object_pairs_hook=strict_json, parse_constant=reject_constant, parse_float=reject_constant)
    demand(canonical(list(parsed.values())) == canonical(actual), "manuscript arithmetic")
    demand(canonical(parsed) == canonical(sealed["headline_results"]), "headline certificate fields")


def verify_bundle(root, cert, vector):
    demand(type(cert) is dict and set(cert) == {"scheme", "independently_computed",
                                                "headline_results", "document_digests"},
           "certificate object shape")
    demand(cert["scheme"] == "hg-r4-certificates-v2" and type(cert["independently_computed"]) is dict
           and set(cert["independently_computed"]) == {"1", "2", "3"}
           and type(cert["headline_results"]) is dict and type(cert["document_digests"]) is dict,
           "certificate schema")
    computations = {"1": recompute_v1, "2": recompute_v2, "3": recompute_v3}
    for key in ([vector] if vector else computations):
        recomputed = computations[key]()
        demand(canonical(recomputed) == canonical(cert["independently_computed"][key]),
               "arithmetic mismatch in vector " + key)
    if not vector:
        names = ("README.md", "MANUSCRIPT.md", "STUDY_REPORT.md")
        digest = {}
        for name in names:
            with (root.joinpath(name)).open("rb") as handle:
                digest[name] = hashlib.file_digest(handle, "sha256").hexdigest()
        demand(digest == cert["document_digests"], "document digest mismatch")
        verify_document_table(root, cert)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--root", type=Path, default=Path("."))
    cli.add_argument("--cert", type=Path)
    cli.add_argument("--vector", choices=("1", "2", "3"))
    options = cli.parse_args()
    try:
        source = options.cert if options.cert else options.root.joinpath("hg_r4_certificates.json")
        with source.open(encoding="ascii") as stream:
            try:
                obj = json.load(stream, object_pairs_hook=strict_json, parse_constant=reject_constant, parse_float=reject_constant)
            except json.JSONDecodeError as exc:
                raise VerificationFailure("certificate JSON syntax") from exc
        verify_bundle(options.root, obj, options.vector)
    except VerificationFailure as exc:
        print("MATH REFUSE " + json.dumps(str(exc)))
        return 1
    print("independent checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
