#!/usr/bin/env python3
"""Oracle for distance-two quantum codes and A(18, 6) <= 680.

D=4 bounds the fourth-moment norm in the quantum refinements. The oracle
and primary read the same certificate format with separate implementations.
The oracle generates Krawtchouk coefficients by recurrence, tests quantum
Gram blocks by determinants, and tests classical PSD blocks using Newton
identities and characteristic coefficients. It contracts the classical
certificates using compressed signed-pair coefficients and balanced distance
caps. Indexed rational Givens rotations supply the subspace reduction tests.

Default and --check mode are strictly read-only. --write additionally emits
ORACLE_VERIFICATION.json. Exact int and Fraction arithmetic only: no floats,
no asserts, no third-party imports. Intentional failures raise CertificateRejected.
"""
import argparse
import hashlib
import json
import sys
from collections import Counter
from fractions import Fraction as Fr
from functools import lru_cache
from math import gcd
from pathlib import Path

BASE = Path(__file__).resolve().parent
DATA = BASE.joinpath("certificates")
TAG = "QD4-RECORDS-v1"
RECEIPT = "ORACLE_VERIFICATION.json"

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(200000)

# n -> (original excluded K, first excluded K, ceiling, scaled gap floor)
CLAIMS = {
    19: (121738, 121736, 121735, 10468718),
    21: (490512, 490505, 490504, 1849697),
    23: (1973834, 1973811, 1973810, 611144),
    25: (7934975, 7934894, 7934893, 42876),
}
UPPERS = {"classical_h2_18_6": 682, "classical_h2_17_6_odd": 340}
FIBER = 680
PARITY = 341


class CertificateRejected(Exception):
    """An explicit rejection by the oracle."""


def require(ok, msg):
    if not ok:
        raise CertificateRejected(msg)


# ------------------------------------------------------------- own parser

def _no_dupes(pairs):
    seen = {}
    for k, v in pairs:
        require(k not in seen, "duplicate key")
        seen[k] = v
    return seen


def _no_float(token):
    raise CertificateRejected("float in JSON")


def read_doc(fname):
    raw = BASE.joinpath("certificates").joinpath(fname).read_bytes()
    require(len(raw) <= 8_000_000, "oversize file")
    try:
        doc = json.loads(raw.decode("utf-8"), object_pairs_hook=_no_dupes,
                         parse_float=_no_float, parse_constant=_no_float)
    except json.JSONDecodeError as exc:
        raise CertificateRejected("bad JSON: " + str(exc))
    except UnicodeDecodeError:
        raise CertificateRejected("bad encoding")
    return doc


def as_int(x, msg):
    require(type(x) is int, msg)
    return x


def as_str(x, msg):
    require(type(x) is str, msg)
    return x


def as_dict(x, keys, msg):
    require(type(x) is dict and set(x) == set(keys), msg)
    return x


def as_list(x, msg, n=None):
    require(type(x) is list, msg)
    if n is not None:
        require(len(x) == n, msg)
    return x


def frac_pair(x, msg):
    as_list(x, msg, 2)
    a, b = as_int(x[0], msg), as_int(x[1], msg)
    require(b > 0 and gcd(-a if a < 0 else a, b) == 1, msg)
    return Fr(a, b)


def frac_text(x, msg):
    as_str(x, msg)
    require(len(x) <= 2000, msg)
    top, separator, bottom = x.partition("/")
    digits = top.removeprefix("-")
    require(digits.isascii() and digits.isdecimal(), msg)
    if separator:
        require(bottom.isascii() and bottom.isdecimal() and int(bottom) > 0, msg)
    v = Fr(int(top), int(bottom) if separator else 1)
    require(str(v) == x, msg)
    return v


def load_raw():
    raw = {"quantum_detect": {}, "quantum_refinements": None}
    for n in sorted(CLAIMS):
        raw["quantum_detect"][n] = read_doc(f"quantum_detect_n{n}.json")
    raw["quantum_refinements"] = read_doc("quantum_d4_refinements.json")
    for name in UPPERS:
        raw[name] = read_doc(f"{name}.json")
    return raw


def binom(n, r):
    steps = min(r, n - r)
    if steps < 0:
        return 0
    result = 1
    for k in range(1, steps + 1):
        result = result * (n - k + 1) // k
    return result


# ------------------------------------- Krawtchouk via generating recurrence

@lru_cache(maxsize=None)
def kraw_column(n, alpha, i):
    """All K_j(i) for j = 0..n at fixed i, alphabet size alpha.

    Generating function (1+(alpha-1)z)^(n-i) (1-z)^i; coefficients follow
    from its logarithmic derivative. Every division must be exact.
    """
    A = alpha - 1
    row = [1, A * (n - i) - i]
    for j in range(1, n):
        v = (A * (n - i) - i - (A - 1) * j) * row[j] - A * (n - j + 1) * row[j - 1]
        require(v % (j + 1) == 0, "Krawtchouk integrality")
        row.append(v // (j + 1))
    require(len(row) == n + 1, "Krawtchouk length")
    return tuple(row)


def kraw(n, alpha, j, i):
    return kraw_column(n, alpha, i)[j]


def mac_matrix(n):
    """Pauli Krawtchouk matrix, alphabet 4, built column by column."""
    return [[kraw(n, 4, j, i) for i in range(n + 1)] for j in range(n + 1)]


def check_mac_williams(n):
    m = mac_matrix(n)
    for i in range(n + 1):
        for j in range(n + 1):
            require(sum(m[i][k] * m[k][j] for k in range(n + 1))
                    == int(i == j) * 4 ** n, "MacWilliams involution")


# ------------------------------------------------------- own PSD machinery

def psd2(gram):
    """2x2 PSD by the determinant criterion."""
    require(len(gram) == 2 and all(len(r) == 2 for r in gram), "2x2 shape")
    (a, b), (c, d) = gram
    require(b == c, "2x2 symmetry")
    require(a >= 0 and d >= 0 and a * d >= b * b, "2x2 not PSD")


@lru_cache(maxsize=128)
def spectral_psd(matrix):
    """Use Newton identities on det(I+tA). Symmetry gives real eigenvalues."""
    size = len(matrix)
    require(all(matrix[i][j] == matrix[j][i] for i in range(size) for j in range(i)),
            "nonsymmetric classical matrix")
    if not any(map(any, matrix)):
        return 0
    power = matrix
    traces = []
    elementary = [1]
    for k in range(1, size + 1):
        traces.append(sum(power[i][i] for i in range(size)))
        numer = sum((-1) ** (j - 1) * elementary[k - j] * traces[j - 1]
                    for j in range(1, k + 1))
        value, residue = divmod(numer, k)
        require(residue == 0 and value >= 0, "negative spectral coefficient")
        elementary.append(value)
        if k < size:
            power = tuple(tuple(sum(x * y for x, y in zip(row, col))
                                for col in zip(*matrix)) for row in power)
    return max(k for k, value in enumerate(elementary) if value)


def locality_majorants(n, D):
    """Certify affine upper bounds using nonnegative constraints on edge masses."""
    # Coordinates of affine forms are (constant, s2, z).
    uniform = (-Fr(4, n), 1, 0)
    positive_incidence = (0, 1, -2)
    bounds = []
    for form, weights in [((8, -6, Fr(25, 4)), (Fr(23, 8), Fr(25, 8))),
                          ((6, -6, 6), (3, 3))]:
        u, v = weights
        envelope = [a + u * x + v * y for a, x, y in zip(form, uniform, positive_incidence)]
        require(envelope[1:] == [0, 0], "edge mass majorant has a residual")
        bounds.append(envelope[0])
    # Without dropping incidence, path + repeated-edge + Young + disjoint
    # contributes (16, -12, 21), including the identity component.
    total = tuple(sum(coefficients) for coefficients in zip(
        (1, 0, 0), (8, -6, 4), (0, 0, Fr(4, 3)),
        (1, 0, Fr(29, 3)), (6, -6, 6)))
    require(tuple(a + 12 * b for a, b in zip(total, positive_incidence))
            == (16, 0, -3) and 0 <= 16 <= D ** 2, "edge-square envelope")
    return bounds


def reduced_shadow_row(n, h, dual):
    """Eliminate the projector's trace and first moment from the local shadow row."""
    width = n - 1
    local = [((-1) ** j) * kraw(width, 4, 1, j) for j in range(n)]
    require(5 * h <= 6 and h >= 1, "reduced projector density")
    center = local[width]
    require(center == -width, "local shadow center")
    edge, energy = dual["edge"], dual["energy"]
    require(edge > 0 and energy > 0, "positive local square weights")

    # Coefficient of a_j counts sites where the Pauli has identity.
    incidence = {j: (n - j) * value for j, value in enumerate(local)}
    incidence[n] = 0
    # Following the parity of the trailing shells fixes the free shadow price.
    slope = Fr(incidence[width] - incidence[2], width - 2)
    spin = Fr(incidence[width] - incidence[n] + slope, 2) * -1
    offset = incidence[n] - n * slope - spin
    require(spin == dual["spin"] and spin > 0, "shadow price match")
    costs = Counter()
    blocks = []
    for weight, value in enumerate(local[1:], 1):
        cross = value - center
        price = dual[f"price{weight}"]
        if weight & 1:
            diagonal = (price, energy - cross)
            costs[weight] += (n - weight) * price
        else:
            diagonal = (edge, price)
            costs[weight + 1] += (weight + 1) * price
            require(energy - cross >= 0, "even longitudinal energy")
        blocks.append([[diagonal[0], cross], [cross, diagonal[1]]])

    # q is the squared Bloch length. Collect the coefficients of
    # (lambda_0(h-1)^2 + center(h-1))(1-q)^2 - center(h-1+hq).
    centered_mass = (local[0] * (h - 1) + center) * (h - 1)
    bias_cost = -2 * centered_mass - center * h
    simple_bias = -center * (3 * h - 2)
    require(centered_mass <= 0 and bias_cost <= simple_bias,
            "dropped local bias coefficients")
    require(max(h - 1 + h, h + (h - 1)) == 2 * h - 1,
            "local squared energies at maximal bias")
    costs[1] += simple_bias + (edge + energy) * (2 * h - 1)

    # Eliminate sum a_j = 4h and sum j a_j = 3nh - h a_1.
    row = [incidence[j] + spin * (-1) ** j - (offset + slope * j)
           for j in range(n + 1)]
    row[1] += -slope * h
    fixed = n * local[0] * ((h - 1) ** 2 - 1) + 4 * h * offset + 3 * n * h * slope + row[0]
    residual = [-(row[j] + costs[j]) for j in range(1, n + 1)]
    require(all(x >= 0 for x in residual) and not any(residual[j - 1] for j in (2, width, n)),
            "summed shadow inequality")
    return fixed, dict(enumerate(residual, 1)), blocks


def rational_root_floor(square, denominator):
    """Locate the rational lower root by comparing exact squared integers."""
    target = square * denominator ** 2
    low, high = 0, 1
    while high ** 2 <= target:
        high *= 2
    while high - low > 1:
        pivot = (low + high) // 2
        if pivot ** 2 <= target:
            low = pivot
        else:
            high = pivot
    return Fr(low, denominator)


def outer_square(scale, a, b):
    """Gram of scale times the square of a times the first input plus b times the second."""
    return [[scale * x * y for y in (a, b)] for x in (a, b)]


def oracle_gap(n, K, prices, D, refine):
    h = Fr(2 ** n, 4 * K)
    budget, rates, blocks = reduced_shadow_row(n, h, prices)
    g = prices["spin"]
    # Sum reduced identity coefficients, subtract the parity projection
    # and the detected one-site Pauli term. On the code the scalar is nh-2h.
    degree = {j: n - j for j in range(n + 1)}
    for j in range(0, n + 1, 2):
        degree[j] -= 1
    degree[1] -= h
    t = (n - 2) * h - degree.pop(0)
    c = degree.pop(2)
    require(budget > 0 and t > 0 and c > 0 and 2 * g >= 8,
            "operator balance signs")
    require(8 * degree[4] == rates[4] > 0, "weight-four expenditure")
    load = {parity: [j for j in degree if j % 2 == parity] for parity in (0, 1)}
    sigma = prices["odd"]
    if refine:
        require(rates[1] > 0, "odd adjustment denominator")
        sigma = max(sigma, degree[1] ** 2 / rates[1])
    for weight_class, rate in zip(load.values(), (prices["even"], sigma)):
        require(all(0 <= degree[j] <= rates[j] / 8
                    and degree[j] ** 2 <= rate * rates[j] for j in weight_class),
                "parity residual domination")

    minimum = (t - budget / 8) / c
    u = rational_root_floor(minimum, 10 ** 12) if refine else prices["root"]
    if u <= 0 or u ** 2 > minimum:
        return None, None, blocks
    var3, var4 = locality_majorants(n, D)
    v, w = prices["cubic"], prices["quartic"]
    p, r, ell, L = (prices[k] for k in ("p", "r", "lambda", "tangent"))
    require(min(v, w, r, ell) > 0 and p >= r, "nonnegative square scales")

    def tangent_lower(spend):
        cubic_argument = var3 * (t - Fr(spend, 8)) / c
        quartic_argument = var4 * spend / rates[4]
        return 1 - (cubic_argument / v + v + quartic_argument / w + w) / 2

    loss = tangent_lower(0) - tangent_lower(1)
    require(loss >= 0 and c * tangent_lower(budget) > t, "positive pairing factor")

    # Right minus left of the paired operator inequality. Coordinates
    # are (1, y, B_even, B_odd, S, sqrt(S)). Collect the squares separately.
    terms = [
        (2 * u * t, -2 * u * c, 0, 0, 0, 0),
        (0, 4 * r * h, 0, 0, 0, 0),
        (0, 2 * (p - r) * h, 0, 0, 0, 2 * (p - r) * h * D),
        (p * (L ** 2 - minimum), -2 * p * L, 0, 0, 0, 0),
        (0, h / (ell * g), prices["even"] / p, sigma / r, ell * g, 0),
    ]
    constant, y, even, odd, s, s_root = map(sum, zip(*terms))
    require(y < 0, "moment substitution sign")
    constant += y * tangent_lower(0)
    even -= y * loss
    mu = max(even, odd) if refine else prices["budget"]
    require(mu >= max(even, odd) and mu * g > s, "affine budget domination")
    square_weight = mu * g - s
    root_shift = -s_root / (2 * square_weight)
    for scale in (p, r, ell * g):
        blocks.append(outer_square(scale, 1, -1 / scale))
    for scale in (v, w):
        blocks.append(outer_square(1 / (2 * scale), 1, -scale))
    blocks.append(outer_square(p, 1, -L))
    blocks.append(outer_square(square_weight, 1, root_shift))
    # Subtract the nonnegative completion from mu times the shadow budget.
    upper = constant + mu * budget + square_weight * root_shift ** 2
    return -upper, (sigma, u, mu), blocks


DUAL_FIELDS = {
    "shell": ("energy", "edge", "spin"),
    "residual": ("odd", "even", "budget"),
    "tangents": ("cubic", "quartic", "root", "tangent"),
    "young": ("lambda", "p", "r"),
}


def dual_fields(n):
    fields = {field for group in DUAL_FIELDS.values() for field in group}
    fields.update(f"price{i}" for i in range(1, n))
    return fields


def parse_detect(doc, n, K_orig):
    as_dict(doc, ["U", "blocks", "dual", "gap", "method", "schema", "theorem"],
            "detect fields")
    require(doc["schema"] == TAG, "schema")
    require(doc["method"] == "moment", "method")
    th = as_dict(doc["theorem"], ["K", "d", "n", "q", "scope"], "theorem")
    require(as_int(th["n"], "n") == n and as_int(th["K"], "K") == K_orig
            and as_int(th["d"], "d") == 2 and as_int(th["q"], "q") == 2
            and th["scope"] == "general", "theorem header")
    require(frac_pair(doc["U"], "U") == K_orig - 1, "U conclusion")
    dual = as_dict(doc["dual"], dual_fields(n), "dual keys")
    z0 = {k: frac_pair(v, "dual value") for k, v in dual.items()}
    require(all(v >= 0 for v in z0.values()), "negative multiplier")
    return z0


def verify_quantum(raw):
    detect = raw["quantum_detect"]
    require(type(detect) is dict and set(detect) == set(CLAIMS), "detect set")
    rows = as_list(raw["quantum_refinements"], "refinements")
    require(len(rows) == len(CLAIMS), "refinement count")
    by_n = {}
    for row in rows:
        as_dict(row, ["K", "dual", "gap", "n", "scaled_floor"], "row fields")
        n = as_int(row["n"], "row n")
        require(n in CLAIMS and n not in by_n, "row n")
        by_n[n] = row
    require(set(by_n) == set(CLAIMS), "row coverage")
    out = {}
    for n in sorted(CLAIMS):
        K_orig, K_excl, ceiling, floor = CLAIMS[n]
        z0 = parse_detect(detect[n], n, K_orig)
        check_mac_williams(n)
        # Original D=5 certificate through the own construction route.
        gap5, _, blocks5 = oracle_gap(n, K_orig, z0, 5, False)
        require(gap5 is not None and gap5 > 0, "D5 gap positive")
        doc = detect[n]
        require(gap5 == frac_pair(doc["gap"], "gap"), "D5 computed gap differs from record")
        grams = as_list(doc["blocks"], "blocks")
        require(len(grams) == len(blocks5), "block count")
        for idx, (rec, own) in enumerate(zip(grams, blocks5)):
            as_dict(rec, ["gram", "index"], "block fields")
            require(as_int(rec["index"], "index") == idx, "block index")
            size = len(own)
            mat = [[frac_pair(c, "gram entry") for c in as_list(row, "row", size)]
                   for row in as_list(rec["gram"], "gram", size)]
            psd2(mat)
            require(mat == own, "gram reconstruction")
        row = by_n[n]
        require(as_int(row["K"], "row K") == K_excl, "row K")
        rdual = as_dict(row["dual"], dual_fields(n), "row dual keys")
        rdual = {k: frac_text(v, "row dual") for k, v in rdual.items()}
        require(all(x >= 0 for x in rdual.values()), "negative refinement coefficient")
        fixed_stop = 7934894 if n == 25 else ceiling
        fixed_gaps = {rank: oracle_gap(n, rank, z0, 4, True)[0]
                      for rank in range(fixed_stop, K_orig + 1)}
        require(all(fixed_gaps[rank] is not None and fixed_gaps[rank] > 0
                    for rank in range(fixed_stop + 1, K_orig + 1)), "fixed family window")
        fixed_gap = fixed_gaps[fixed_stop]
        require(fixed_gap is not None, "fixed tangent endpoint gap unavailable")
        require(fixed_gap <= 0, "fixed tangent endpoint gap positive")
        fixed_floor = fixed_gap * 10 ** 9 // 1
        require(n != 25 or fixed_floor == -102429, "length 25 fixed gap floor")

        inherited = dict(z0, tangent=rdual["tangent"])
        gap4, mult, blocks4 = oracle_gap(n, K_excl, inherited, 4, True)
        require(gap4 is not None and gap4 > 0, "refined exclusion")
        sigma, u, mu = mult
        require(dict(inherited, odd=sigma, root=u, budget=mu) == rdual,
                "full refined dual match")
        require(oracle_gap(n, K_excl, rdual, 4, False)[0] == gap4,
                "explicit refinement replay")
        for block in blocks4:
            psd2(block)
        endpoint, _, _ = oracle_gap(n, ceiling, inherited, 4, True)
        require(endpoint is not None, "recorded tangent endpoint gap unavailable")
        require(endpoint <= 0, "recorded tangent endpoint gap positive")
        require(gap4 == frac_text(row["gap"], "row gap"), "D4 gap match")
        scaled = (10 ** 9 * gap4.numerator) // gap4.denominator
        require(scaled == as_int(row["scaled_floor"], "floor") == floor, "floor")
        out[n] = {"K_orig": K_orig, "K_excl": K_excl, "ceiling": ceiling,
                  "scaled_floor": scaled, "blocks": len(grams),
                  "fixed_walk_steps": K_orig - fixed_stop - 1, "fixed_endpoint_floor": fixed_floor,
                  "refinement_endpoint_floor": endpoint * 10 ** 9 // 1,
                  "refinement_blocks": len(blocks4), "d5_gap": str(gap5), "d4_gap": str(gap4)}
    return out


# ------------------------------- reduction lemma via rational Givens folds

def matmul(left, right):
    columns = tuple(zip(*right))
    return [[sum(a * b for a, b in zip(row, col)) for col in columns] for row in left]


def projector(columns, dimension):
    return [[sum(col[i] * col[j] for col in columns) for j in range(dimension)]
            for i in range(dimension)]


def verify_reduction():
    """Nested detecting subspaces stay detecting.

    Rational Givens rotations (Pythagorean triples) give an exact orthogonal
    R with R R^T = I, so P = R D R^T and Q = R D' R^T with nested diagonal
    D' <= D satisfy Q P = Q = P Q without any matrix inverse. Then
    Q E Q = Q (P E P) Q for every E, and P E P = c P forces Q E Q = c Q.
    """
    triples = ((3, 4, 5), (5, 12, 13), (8, 15, 17), (7, 24, 25), (20, 21, 29))
    cases = 0
    for m in range(2, 7):
        identity = [[int(i == j) for j in range(m)] for i in range(m)]
        basis = [row[:] for row in identity]
        for step, (a, b, hypotenuse) in enumerate(triples):
            i, j = step % m, (step + 1) % m
            cs, sn = Fr(a, hypotenuse), Fr(b, hypotenuse)
            pairs = tuple(zip(basis[i], basis[j]))
            basis[i] = [cs * x - sn * y for x, y in pairs]
            basis[j] = [sn * x + cs * y for x, y in pairs]
        columns = tuple(zip(*basis))
        require(projector(columns, m) == identity, "orthogonality")

        error = [[Fr((i + 1) * (j + 1) - m, i + j + 1) for j in range(m)]
                 for i in range(m)]
        projectors = [projector(columns[:rank], m) for rank in range(1, m + 1)]
        for rank, code in enumerate(projectors, start=1):
            code_error = matmul(code, matmul(error, code))
            scalar = Fr(m + rank, 3)
            complement = projector(columns[rank:], m)
            scalar_error = [[scalar * unit + entry for unit, entry in zip(diag, row)]
                            for diag, row in zip(identity, complement)]
            for subcode in projectors[:rank]:
                require(matmul(code, subcode) == matmul(subcode, code) == subcode,
                        "nesting")
                require(matmul(subcode, matmul(error, subcode))
                        == matmul(subcode, matmul(code_error, subcode)),
                        "restriction identity")
                for projection in (code, subcode):
                    compressed = matmul(projection, matmul(scalar_error, projection))
                    require(compressed == [[scalar * x for x in row] for row in projection],
                            "scalar restriction")
                cases += 1
    require(cases >= 50, "case count")
    return cases


# --------------------- classical: compressed signed-pair accumulation route

@lru_cache(maxsize=None)
def balanced_cap(d, groups):
    """Largest balanced integer size with all pairwise distances >= d."""
    lim = 1
    for m, r in groups:
        lim *= binom(m, r)
    for idx, (m, r) in enumerate(groups):
        for a in {r, m - r} - {0}:
            if a == m:
                continue
            rest = groups[:idx] + groups[idx + 1:] + ((m - 1, a - 1),)
            lim = min(lim, m * balanced_cap(d, rest) // a)
    while lim > 1:
        dist = 0
        for m, r in groups:
            if m:
                a, b = divmod(lim * r, m)
                dist += 2 * ((m - b) * a * (lim - a) + b * (a + 1) * (lim - a - 1))
        if dist >= d * lim * (lim - 1):
            return lim
        lim -= 1
    return 1


@lru_cache(maxsize=None)
def binary_profiles(length):
    """Expand (1+x+y+xyz)^length by assigning each next coordinate."""
    if length == 0:
        return {(0, 0, 0): 1}
    result = Counter()
    for (i, j, overlap), count in binary_profiles(length - 1).items():
        result[i, j, overlap] += count
        result[i + 1, j, overlap] += count
        result[i, j + 1, overlap] += count
        result[i + 1, j + 1, overlap + 1] += count
    return result


@lru_cache(maxsize=None)
def signed_block(n, k):
    """Multiply the coordinate profile polynomial by (z-1)^k."""
    table = Counter()
    for (i, j, overlap), count in binary_profiles(n - 2 * k).items():
        for z_power in range(k + 1):
            table[i + k, j + k, overlap + z_power] += (
                (-1) ** (k - z_power) * binom(k, z_power) * count)
    return tuple((i, j, t, value) for (i, j, t), value in table.items() if value)


CLASSICAL_CASES = {
    "classical_h2_17_6_odd": (17, "odd", "H2-17-6-odd"),
    "classical_h2_18_6": (18, "base", "H2-18-6"),
}


def compressed_classical(doc, name, expected_upper):
    as_dict(doc, ["statement", "lp_primal", "lp_dual", "den", "linear", "cuts",
                  "matrices", "slacks", "words"], "classical record fields")
    meta = as_dict(doc["statement"], ["id", "params", "level", "lp", "bound",
                                      "upper", "tag", "witness"], "classical statement")
    n, level, identifier = CLASSICAL_CASES[name]
    d = 6
    require(tuple(as_int(x, "parameter type") for x in as_list(meta["params"], "tuple", 4))
            == (2, n, d, 0) and meta["id"] == identifier and meta["level"] == level,
            "classical filename and theorem disagree")
    require(meta["tag"] == "N0" and meta["witness"] == "" and doc["words"] == [],
            "classical tag or empty witness policy")
    bound = frac_text(meta["bound"], "stated objective")
    lp = frac_text(meta["lp"], "stated LP objective")
    upper = as_int(meta["upper"], "stated upper bound")
    require(1 <= bound <= lp and upper == bound // 1 == expected_upper,
            "classical objective or integer bound")
    den = as_int(doc["den"], "dual denominator")
    require(den > 0, "nonpositive dual denominator")
    distances = {0, *range(d, n + 1)}

    def pair(i):
        return (0, i, i)

    # Independently enumerate the full orbit support, including zero-coefficient
    # orbits, from the four coordinate states for a pair of binary words.
    orbits = {}
    for (i, j, t), multiplicity in binary_profiles(n).items():
        k = i + j - 2 * t
        if {i, j, k} <= distances:
            key = tuple(sorted((i, j, k)))
            require(orbits.setdefault(key, multiplicity) == multiplicity,
                    "asymmetric orbit multiplicity")
    zero = pair(0)
    free = set(orbits) - {zero}
    weights = {pair(i): orbits[pair(i)] for i in distances}

    layouts = {f"{sign}.0.{k}": (sign, k) for k in range(n // 2 + 1)
               for sign in ("P", "N")}
    matrices = as_dict(doc["matrices"], layouts, "complete signed block inventory")
    co = dict.fromkeys(orbits, 0)
    rank = 0
    for label, (sign, k) in layouts.items():
        width = n + 1 - 2 * k
        Y = tuple(tuple(as_int(cell, "dual matrix integer") for cell in
                        as_list(row, "dual row shape", width))
                  for row in as_list(matrices[label], "dual block shape", width))
        rank += spectral_psd(Y)
        for i, j, t, coefficient in signed_block(n, k):
            r = i + j - 2 * t
            if r not in distances:
                continue
            value = coefficient * Y[i - k][j - k]
            if sign == "N":
                co[pair(r)] += value
            if i in distances and j in distances:
                key = tuple(sorted((i, j, r)))
                co[key] += value if sign == "P" else -value

    # Parse cut names by membership in the generated rows, even for zero weights.
    cut_profiles = {}
    for sides in free:
        if sides[0]:
            for i in set(sides):
                remaining = list(sides)
                remaining.remove(i)
                j, r = remaining
                overlap = (i + j - r) // 2
                cut_profiles["T.{}.{}.{}.0.{}".format(*sides, i)] = (i, j, overlap)
    if level == "odd":
        require(upper + 1 == PARITY and PARITY % 2 and bound < PARITY,
                "fixed odd-cardinality target")
        cut_profiles.update({f"S.{i}": (i,) for i in distances - {0}})
        cut_profiles.update({f"O.{j}": (j,) for j in range(1, n + 1)})
    cuts = doc["cuts"]
    require(type(cuts) is dict and set(cuts) <= cut_profiles.keys(), "unlisted cut index")
    spectral = [as_int(x, "spectral multiplier integer")
                for x in as_list(doc["linear"], "spectral multiplier count", n)]
    require(min(spectral) >= 0, "negative spectral multiplier")
    for label, cell in cuts.items():
        value = as_int(cell, "cut multiplier integer")
        require(value >= 0, "negative cut multiplier")
        profile = cut_profiles[label]
        if label.startswith("T."):
            i, j, overlap = profile
            r = i + j - 2 * overlap
            degree = orbits[tuple(sorted((i, j, r)))] // weights[pair(i)]
            limit = (balanced_cap(d, ((i, overlap), (n - i, j - overlap)))
                     if level == "odd" else degree)
            factor = gcd(limit, degree)
            co[tuple(sorted((i, j, r)))] -= value * (degree // factor)
            co[pair(i)] += value * (limit // factor)
        elif label.startswith("S."):
            (i,) = profile
            co[zero] += value * balanced_cap(d, ((n, i),))
            co[pair(i)] -= value * weights[pair(i)]
        else:
            (k,) = profile
            spectral[k - 1] += PARITY * value
            co[zero] -= value

    # Rows of the generating-function transform, evaluated at allowed distances.
    columns = {i: [kraw(n, 2, i, k) for k in range(1, n + 1)] for i in distances}
    for i, eigen in columns.items():
        co[pair(i)] += sum(a * b for a, b in zip(spectral, eigen))

    labels = {f"{a}.{b}.{c}.0": (a, b, c) for a, b, c in free}
    slacks = as_dict(doc["slacks"], labels, "full canonical orbit slack inventory")
    for label, key in labels.items():
        numerator = -co[key] - den * weights.get(key, 0)
        exact = Fr(numerator, den * weights.get(key, 1))
        require(exact >= 0 and exact == frac_text(slacks[label], "serialized slack"),
                "classical contracted slack")
    require(den + co[zero] == den * bound, "classical dual constant")

    # Delsarte primal and dual are normalized at distance zero.
    allowed = sorted(distances - {0})
    z = [frac_text(x, "LP primal variable") for x in
         as_list(doc["lp_primal"], "LP primal size", len(allowed))]
    dual = [frac_text(x, "LP dual variable") for x in
            as_list(doc["lp_dual"], "LP dual size", n)]
    require(min(z + dual) >= 0, "LP variable sign")
    for row in zip(columns[0], *(columns[i] for i in allowed)):
        require(row[0] + sum(a * b for a, b in zip(row[1:], z)) >= 0,
                "LP primal row")
    for i in allowed:
        require(sum(a * b for a, b in zip(dual, columns[i])) <= -weights[pair(i)],
                "LP dual column")
    primal_objective = 1 + sum(weights[pair(i)] * a for i, a in zip(allowed, z))
    require(primal_objective == 1 + sum(dual) == lp, "LP objective equality")
    return {"bound": str(bound), "upper": upper, "level": level, "rank": rank,
            "slacks": len(slacks), "matrices": len(matrices), "lp": str(lp)}


def verify_classical(raw):
    out = {}
    for name, expected in UPPERS.items():
        require(name in raw, "classical set")
        out[name] = compressed_classical(raw[name], name, expected)
    odd = out["classical_h2_17_6_odd"]
    direct = out["classical_h2_18_6"]
    require(odd["level"] == "odd" and odd["upper"] == 340, "odd cert")
    require(direct["upper"] == 682 and Fr(direct["bound"]) == Fr(2048, 3),
            "direct cert")
    # At size FIBER+1, one of the two fibers already contains PARITY words.
    # Every larger code contains a subset of this size.
    first_excluded = FIBER + 1
    min_largest_fiber = first_excluded - first_excluded // 2
    require(odd["upper"] < PARITY <= min_largest_fiber, "fiber exclusion threshold")
    fiber = 2 * (PARITY - 1)
    require(fiber == FIBER and fiber <= direct["upper"], "fiber bound")
    out["fiber_bound"] = fiber
    out["reduction_cases"] = verify_reduction()
    return out


# ------------------------------------------------------------------ driver

def verify_bundle(raw):
    require(type(raw) is dict, "bundle type")
    require(set(raw) == {"quantum_detect", "quantum_refinements"} | set(UPPERS),
            "bundle inventory")
    return {"quantum": verify_quantum(raw), "classical": verify_classical(raw)}


def render(results):
    lines = ["independent oracle: quantum D=4 ceilings and A(18,6) <= 680"]
    for n in sorted(results["quantum"]):
        q = results["quantum"][n]
        lines.append(
            f"o n={n} K_orig={q['K_orig']} grams={q['blocks']} "
            f"K_excl={q['K_excl']} floor={q['scaled_floor']} "
            f"ceiling={q['ceiling']} walk={q['fixed_walk_steps']} recorded-endpoint-gap<=0")
    for name in sorted(UPPERS):
        c = results["classical"][name]
        lines.append(
            f"o {name} upper={c['upper']} matrices={c['matrices']} "
            f"slacks={c['slacks']} level={c['level']} spectral=ok")
    lines.append(f"o fiber A(18,6)<={results['classical']['fiber_bound']} "
                 f"parity={PARITY} excluded>={FIBER + 1}")
    lines.append(f"o reduction cases={results['classical']['reduction_cases']}")
    ceilings = " ".join(str(results["quantum"][n]["ceiling"])
                        for n in sorted(results["quantum"]))
    lines.append(f"PASS oracle ceilings {ceilings} A(18,6)<={FIBER}")
    return "\n".join(lines) + "\n"


def main(argv):
    parser = argparse.ArgumentParser()
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--check", action="store_true")
    modes.add_argument("--write", action="store_true")
    modes.add_argument("--emit-receipt", action="store_true", help=argparse.SUPPRESS)
    mode = parser.parse_args(argv[1:])
    results = verify_bundle(load_raw())
    text = render(results)
    receipt = {
        "schema": TAG,
        "kind": "oracle_verification",
        "claims": {
            "quantum_ceilings": {str(n): results["quantum"][n]["ceiling"]
                                 for n in sorted(results["quantum"])},
            "quantum_first_excluded": {str(n): results["quantum"][n]["K_excl"]
                                       for n in sorted(results["quantum"])},
            "quantum_scaled_floors": {str(n): results["quantum"][n]["scaled_floor"]
                                      for n in sorted(results["quantum"])},
            "classical_A17_6": UPPERS["classical_h2_17_6_odd"],
            "classical_A18_6_direct": UPPERS["classical_h2_18_6"],
            "classical_A18_6_fiber": FIBER,
        },
        "results": results,
        "stdout_sha256": hashlib.sha256(text.encode("utf-8")).hexdigest(),
    }
    payload = (json.dumps(receipt, sort_keys=True, indent=2) + "\n").encode("ascii")
    path = BASE.joinpath(RECEIPT)
    if mode.write:
        path.write_bytes(payload)
    elif mode.emit_receipt:
        sys.stdout.buffer.write(text.encode("ascii") + b"\n" + payload)
        return
    else:
        require(path.read_bytes() == payload, "stored receipt differs from verified results")
    sys.stdout.write(text)


if __name__ == "__main__":
    try:
        main(sys.argv)
    except (CertificateRejected, OSError) as exc:
        sys.stderr.write(f"FAIL oracle: {exc}\n")
        sys.exit(1)
