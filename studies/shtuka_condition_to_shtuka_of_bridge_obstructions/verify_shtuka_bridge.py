"""Exact verification of the leg-path and height-flag bridge obstructions.

All arithmetic uses Python integers. There are no floats and no bare
assert statements: every check raises MathReject, a RuntimeError
subclass, so running under -O changes nothing.
"""

import argparse
import hashlib
import itertools
import json
import os
from pathlib import Path
import stat
import sys

FILES = (
    "README.md",
    "MANUSCRIPT.md",
    "verify_shtuka_bridge.py",
    "independent_oracle.py",
    "mutate_shtuka_bridge.py",
    "verify_bundle.py",
    "CERTIFICATES.json",
    "BUNDLE_RECEIPT.json",
    "SHA256SUMS.txt",
)


class MathReject(RuntimeError):
    pass


class CertReject(RuntimeError):
    pass


class GuardReject(RuntimeError):
    pass


def require(condition, reason):
    if not condition:
        raise MathReject(reason)


def inspect_path(value, directory):
    path = Path(value)
    if not path.is_absolute():
        path = Path.cwd().joinpath(path)
    current = Path(path.anchor)
    if not stat.S_ISDIR(os.lstat(current).st_mode):
        raise GuardReject("invalid anchor")
    for position, component in enumerate(path.parts[1:], 2):
        current = current.joinpath(component)
        mode = os.lstat(current).st_mode
        want_dir = position < len(path.parts) or directory
        if not (stat.S_ISDIR(mode) if want_dir else stat.S_ISREG(mode)):
            raise GuardReject("invalid path component")
    return path


def checked_root(root):
    inspect_path(__file__, False)
    root = inspect_path(root, True)
    if set(os.listdir(root)) != set(FILES):
        raise GuardReject("file inventory")
    for name in FILES:
        inspect_path(root.joinpath(name), False)
    return root


def encode(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":")) + "\n").encode("ascii")


def sha(value):
    return hashlib.sha256(encode(value)).hexdigest()


def reject_float(token):
    raise CertReject("noninteger JSON token")


def verify_certificate(path, expected):
    raw = path.read_bytes()
    try:
        parsed = json.loads(raw.decode("utf-8", errors="strict"),
                            parse_float=reject_float, parse_constant=reject_float)
        mismatch = parsed != expected or raw != encode(expected)
    except (ValueError, RecursionError) as error:
        raise CertReject("invalid certificate encoding") from error
    if mismatch:
        raise CertReject("certificate differs from recomputed evidence")


# ------------------------------------------------------------------ legs

def permutations_of(leg):
    return set(itertools.permutations(leg))


def add_state(state, perm):
    return tuple(a + b for a, b in zip(state, perm))


def nonnegative(state):
    return all(c >= 0 for c in state)


def forward_history(legs):
    zero = (0,) * len(legs[0])
    states = {zero}
    history = [set(states)]
    for leg in legs:
        nxt = set()
        for state in states:
            for perm in permutations_of(leg):
                candidate = add_state(state, perm)
                if nonnegative(candidate):
                    nxt.add(candidate)
        states = nxt
        history.append(set(states))
    return history


def valid_paths(legs):
    zero = (0,) * len(legs[0])
    results = []

    def extend(index, state, chosen):
        if index == len(legs):
            if state == zero:
                results.append(tuple(chosen))
            return
        for perm in permutations_of(legs[index]):
            candidate = add_state(state, perm)
            if nonnegative(candidate):
                extend(index + 1, candidate, chosen + [perm])

    extend(0, zero, [])
    return results


def scalar_profile(legs):
    deltas = [sum(leg) for leg in legs]
    partials = []
    total = 0
    for delta in deltas:
        total += delta
        partials.append(total)
    return deltas, partials


def vector_balanced(legs):
    zero = (0,) * len(legs[0])
    sums = {zero}
    for leg in legs:
        sums = {add_state(s, p) for s in sums for p in permutations_of(leg)}
    return zero in sums


LEG_SEQUENCES = {
    "control": ((0, 1), (-1, 1), (-1, 1), (-1, 0)),
    "balanced_zero_total": ((0, 2), (-1, -1), (1, -1)),
    "profile_collision": ((1, 0), (2, -2), (-1, 1), (-1, 0)),
    "zero_total_legs": ((-1, 1), (-1, 1)),
    "single_nonzero": ((1, 0),),
    "zero_legs": ((0, 0), (0, 0)),
}


def legs_section():
    evidence = {}
    histories = {}
    agreements = []
    for name, legs in LEG_SEQUENCES.items():
        deltas, partials = scalar_profile(legs)
        paths = valid_paths(legs)
        history = forward_history(legs)
        histories[name] = history
        realizable = len(paths) > 0
        zero = (0,) * len(legs[0])
        agreements.append((name, realizable == (zero in history[-1])))
        evidence[name] = [deltas, partials, vector_balanced(legs), realizable,
                          sha(sorted(paths))]

    control = evidence["control"]
    require(control[0] == [1, 0, 0, -1], "control delta profile")
    require(control[1] == [1, 1, 1, 0], "control partial sums")
    require(sum(control[0]) == 0, "control total balance")
    require(all(h >= 0 for h in control[1]), "control conservation laws")
    require(control[2] is True, "control vector balance")
    require(control[3] is True, "balanced control realizable")

    seq_a = evidence["balanced_zero_total"]
    legs_a = LEG_SEQUENCES["balanced_zero_total"]
    require(seq_a[0] == [2, -2, 0], "sequence A delta profile")
    require(seq_a[1] == [2, 0, 0], "sequence A partial sums")
    require(sum(seq_a[0]) == 0, "sequence A total balance")
    require(all(h >= 0 for h in seq_a[1]), "sequence A conservation laws")
    unpermuted = tuple(sum(coords) for coords in zip(*legs_a))
    require(unpermuted == (0, 0), "sequence A unpermuted total zero")
    require(seq_a[2] is True, "sequence A vector balance")
    require(seq_a[3] is False, "balanced sequence A impossible")
    hist_a = histories["balanced_zero_total"]
    require(hist_a[1] == {(0, 2), (2, 0)}, "sequence A states after leg one")
    require(all(min(s) == 0 for s in hist_a[1]), "sequence A zero coordinate")
    require(hist_a[2] == set(), "sequence A leg two kills every state")

    seq_b = evidence["profile_collision"]
    legs_b = LEG_SEQUENCES["profile_collision"]
    require(seq_b[0] == control[0], "sequence B shares control delta profile")
    require(seq_b[1] == control[1], "sequence B shares control partial sums")
    require(sum(seq_b[0]) == 0, "sequence B total balance")
    require(seq_b[2] is True, "sequence B vector balance")
    require(seq_b[3] is False, "balanced sequence B impossible")
    hist_b = histories["profile_collision"]
    require(hist_b[1] == {(1, 0), (0, 1)}, "sequence B states after leg one")
    require(all(c <= 1 for s in hist_b[1] for c in s), "sequence B coordinate bound")
    require(min(legs_b[1]) == -2, "sequence B leg two depth")
    require(hist_b[2] == set(), "sequence B leg two kills every state")
    require(control[3] != seq_b[3], "scalar profile does not decide realizability")

    seq_c = evidence["zero_total_legs"]
    require(seq_c[0] == [0, 0], "sequence C delta profile")
    require(seq_c[1] == [0, 0], "sequence C partial sums")
    require(seq_c[2] is True, "sequence C vector balance")
    require(seq_c[3] is False, "balanced sequence C impossible")
    require(histories["zero_total_legs"][1] == set(), "sequence C first leg negative")

    seq_d = evidence["single_nonzero"]
    require(seq_d[3] is False, "single nonzero leg impossible")
    require(sum(seq_d[0]) != 0, "single nonzero leg unbalanced")

    seq_e = evidence["zero_legs"]
    require(seq_e[3] is True, "zero legs realizable")
    require(seq_e[2] is True, "zero legs vector balance")

    for name, ok in agreements:
        require(ok, name + " enumeration agreement")

    evidence["claims"] = {
        "control_balanced_realizable": True,
        "a_unpermuted_total_zero": True,
        "a_balanced_impossible": True,
        "b_same_scalar_profile_as_control": True,
        "b_balanced_impossible": True,
        "c_balanced_impossible": True,
        "scalar_laws_insufficient": True,
    }
    return evidence


# ---------------------------------------------------------------- cubic

PRIMES = (2, 3, 5, 7, 11)


def square_residues(p):
    return {x * x % p for x in range(p)}


def cubic_section():
    a, b, c = -4, -1, -3
    disc = a * a * b * b - 4 * b ** 3 - 4 * a ** 3 * c - 27 * c * c + 18 * a * b * c
    require(disc == -1207, "cubic discriminant")
    require(all(disc % p != 0 for p in PRIMES), "discriminant coprime to primes")
    roots = [sum(1 for x in range(p) if (x ** 3 + a * x * x + b * x + c) % p == 0)
             for p in PRIMES]
    require(roots == [0, 1, 1, 3, 0], "cubic root counts")
    legendre = [(-311) % p in square_residues(p) for p in (3, 5, 7, 11)]
    require(legendre == [True, True, True, False], "legendre symbols of -311")
    require(-311 % 8 == 1, "minus 311 mod 8")
    require(all(-311 % p != 0 for p in PRIMES), "minus 311 coprime to primes")
    require((-2) % 3 in square_residues(3), "minus 2 splits at 3")
    require((-2) % 5 not in square_residues(5), "minus 2 inert at 5")
    product = 1207 * 311
    require(product == 375377, "subfield product")
    require(612 * 612 < product < 613 * 613, "subfield product nonsquare")
    return {
        "discriminant": disc,
        "root_counts": roots,
        "legendre_minus311": legendre,
        "minus311_mod8": -311 % 8,
        "subfield_product": product,
        "subfield_nonsquare": True,
        "minus2_signs": [True, False],
    }


# ---------------------------------------------------------- group matrices

def mat2(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return (a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h)


def det_cofactor(rows):
    n = len(rows)
    if n == 0:
        return 1
    if n == 1:
        return rows[0][0]
    total = 0
    for i, value in enumerate(rows[0]):
        if value:
            minor = [row[:i] + row[i + 1:] for row in rows[1:]]
            total += (-1) ** i * value * det_cofactor(minor)
    return total


def prime_factors(q):
    factors = []
    rest = q
    d = 2
    while d * d <= rest:
        if rest % d == 0:
            factors.append(d)
            while rest % d == 0:
                rest //= d
        d += 1
    if rest > 1:
        factors.append(rest)
    return factors


def det_mod(rows, p):
    matrix = [[v % p for v in row] for row in rows]
    n = len(matrix)
    result = 1
    for col in range(n):
        sel = None
        for r in range(col, n):
            if matrix[r][col] % p != 0:
                sel = r
                break
        if sel is None:
            return 0
        if sel != col:
            matrix[col], matrix[sel] = matrix[sel], matrix[col]
            result = -result
        pivot = matrix[col][col] % p
        result = result * pivot % p
        inv = pow(pivot, -1, p)
        for r in range(col + 1, n):
            factor = matrix[r][col] * inv % p
            if factor:
                matrix[r] = [(a - factor * b) % p for a, b in zip(matrix[r], matrix[col])]
    return result % p


def rref_mod(rows, q):
    matrix = [[v % q for v in row] for row in rows]
    if not matrix:
        return [], []
    ncols = len(matrix[0])
    pivot_row = 0
    pivots = []
    for col in range(ncols):
        sel = None
        for r in range(pivot_row, len(matrix)):
            if matrix[r][col] % q != 0:
                sel = r
                break
        if sel is None:
            continue
        matrix[pivot_row], matrix[sel] = matrix[sel], matrix[pivot_row]
        inv = pow(matrix[pivot_row][col] % q, -1, q)
        matrix[pivot_row] = [(v * inv) % q for v in matrix[pivot_row]]
        for r in range(len(matrix)):
            if r != pivot_row and matrix[r][col] % q != 0:
                factor = matrix[r][col] % q
                matrix[r] = [(a - factor * b) % q
                             for a, b in zip(matrix[r], matrix[pivot_row])]
        pivots.append(col)
        pivot_row += 1
        if pivot_row == len(matrix):
            break
    return [tuple(row) for row in matrix[:pivot_row]], pivots


def in_span_mod(vector, rows, q):
    rref, pivots = rref_mod(rows, q)
    rest = [v % q for v in vector]
    for row, col in zip(rref, pivots):
        factor = rest[col] % q
        if factor:
            rest = [(a - factor * b) % q for a, b in zip(rest, row)]
    return all(v % q == 0 for v in rest)


I4 = (1, 0, 0, 1)
R_MAT = (0, -1, 1, -1)
S_MAT = (0, 1, 1, 0)
Z4 = (0, 0, 0, 0)


def base_vectors(d):
    return [tuple(1 if i == j else 0 for j in range(d)) for i in range(d)]


def add4(x, y):
    return tuple(a + b for a, b in zip(x, y))


def crossed(x, y):
    a, b = x[:4], x[4:]
    c, d = y[:4], y[4:]
    return add4(mat2(a, c), mat2(b, d)) + add4(mat2(a, d), mat2(b, c))


def quad_mul(x, y):
    a, b = x
    c, d = y
    return (a * c, a * d + b * c + b * d)


def group_mul(x, y):
    a, b = x
    c, d = y
    return (a * c + b * d, a * d + b * c)


def group_section():
    t = mat2(R_MAT, S_MAT)
    require(mat2(mat2(R_MAT, R_MAT), R_MAT) == I4, "r has order three")
    require(mat2(S_MAT, S_MAT) == I4, "s has order two")
    require(mat2(t, t) == I4, "rs has order two")
    require(t != mat2(S_MAT, R_MAT), "noncommuting witnesses")
    require(mat2(S_MAT, mat2(R_MAT, S_MAT)) == mat2(R_MAT, R_MAT), "srs equals r2")
    require(mat2(R_MAT, R_MAT)[0] % 13 != 0, "r2 top left nonzero mod 13")
    witnesses = [R_MAT, S_MAT, t, I4]
    det4 = det_cofactor(witnesses)
    require(abs(det4) == 3, "four by four determinant")
    rows8 = [x + Z4 for x in witnesses] + [Z4 + mat2(x, R_MAT) for x in witnesses]
    det8 = det_cofactor(rows8)
    require(abs(det8) == 9, "eight by eight determinant")
    unit_excluded = all(tuple(c * v % 13 for v in R_MAT) != I4 for c in range(13))
    require(unit_excluded, "unit excluded from r span")
    return {
        "det4_abs": abs(det4),
        "det8_abs": abs(det8),
        "noncommuting": True,
        "srs_equals_r2": True,
        "r2_top_mod13": mat2(R_MAT, R_MAT)[0] % 13,
        "unit_excluded_from_r_span": unit_excluded,
    }


# ------------------------------------------------------------------ flags

def flag_check(q, basis, mul, trace, unit, label):
    require(len(basis) % 2 == 0, label + " even basis length")
    half = len(basis) // 2
    short = basis[:half]
    gram = [[trace(mul(x, y)) % q for y in basis] for x in basis]
    symmetric = all(gram[i][j] == gram[j][i]
                    for i in range(len(basis)) for j in range(len(basis)))
    require(symmetric, label + " gram symmetry")
    factors = prime_factors(q)
    perfect = all(det_mod(gram, p) != 0 for p in factors)
    require(perfect, label + " perfect pairing")
    basis_unit = all(det_mod(basis, p) != 0 for p in factors)
    require(basis_unit, label + " basis determinant unit")
    unit_in_short = in_span_mod(unit, short, q)
    require(unit_in_short, label + " unit in short part")
    isotropy = all(trace(mul(x, y)) % q == 0 for x in short for y in short)
    require(isotropy, label + " short isotropy")
    triple = all(trace(mul(mul(x, y), z)) % q == 0
                 for x in short for y in short for z in short)
    require(triple, label + " short triple products")
    closed = all(in_span_mod(mul(x, y), short, q) for x in short for y in short)
    require(closed, label + " short part closed under multiplication")
    rref, pivots = rref_mod(short, q)
    return {
        "label": label,
        "q": q,
        "dim": len(basis),
        "gram_sha": sha(gram),
        "gram_symmetric": symmetric,
        "perfect_pairing": perfect,
        "basis_unit": basis_unit,
        "unit_in_short": unit_in_short,
        "short_isotropy": isotropy,
        "short_triple": triple,
        "short_closed": closed,
        "short_dim": len(rref),
        "short_rref_sha": sha(rref),
    }


def flags_section():
    trace8 = lambda x: x[4] + x[7]
    unit8 = (1, 0, 0, 1, 0, 0, 0, 0)
    trace2 = lambda x: x[1]
    unit2 = (1, 0)
    trace_m2 = lambda x: x[0] + x[3]
    e12 = (0, 1, 0, 0)
    e21 = (0, 0, 1, 0)
    e22 = (0, 0, 0, 1)
    rows = [
        flag_check(13, base_vectors(8), crossed, trace8, unit8, "matrix algebra"),
        flag_check(2, base_vectors(2), group_mul, trace2, unit2, "group algebra"),
        flag_check(25, base_vectors(2), quad_mul, trace2, unit2, "dual numbers"),
        flag_check(2, [I4, e12, e21, e22], mat2, trace_m2, I4, "matrix ring"),
    ]
    require([r["short_dim"] for r in rows] == [4, 1, 1, 2], "short part dimensions")
    return rows


# ------------------------------------------------------------- frobenius

def frobenius_section():
    t = mat2(R_MAT, S_MAT)
    r2 = mat2(R_MAT, R_MAT)
    elements = [
        ("p2", R_MAT + Z4, r2 + Z4),
        ("p3", S_MAT + Z4, S_MAT + Z4),
        ("p5", t + Z4, t + Z4),
        ("p7", I4 + Z4, I4 + Z4),
        ("p11", Z4 + R_MAT, Z4 + r2),
    ]
    basis = base_vectors(8)
    rows = []
    for label, element, inverse in elements:
        action = []
        for x in basis:
            y = crossed(crossed(element, x), inverse)
            require((y[4:] == Z4) == (x[4:] == Z4), label + " preserves decomposition")
            require(crossed(crossed(inverse, y), element) == x, label + " conjugation roundtrip")
            action.append([x, y])
        rows.append([label, True, True, sha(sorted(action))])
    return rows


# -------------------------------------------------------------- subspaces

def f2c2_mul(x, y):
    a, b = x & 1, x >> 1
    c, d = y & 1, y >> 1
    return ((a * c + b * d) & 1) | (((a * d + b * c) & 1) << 1)


def f2c2_trace(x):
    return x >> 1


def f2c2_aug_trace(x):
    return (x & 1) ^ (x >> 1)


def height_functional(b, trace, mul):
    return (trace(b), trace(mul(b, 2)))


def rank_mod(rows, q):
    rref, pivots = rref_mod(rows, q)
    return len(rref)


SUBSPACES = [frozenset(s) for s in ({0}, {0, 1}, {0, 2}, {0, 3}, {0, 1, 2, 3})]
UNIT_ELEMENT = 1


def candidates(low, short, trace):
    out = []
    for space in SUBSPACES:
        if low:
            functionals = [height_functional(b, trace, f2c2_mul) for b in space]
            if rank_mod(functionals, 2) > 1:
                continue
        if short and UNIT_ELEMENT not in space:
            continue
        out.append(sorted(space))
    return sorted(out)


def subspaces_section():
    both = candidates(True, True, f2c2_trace)
    drop_low = candidates(False, True, f2c2_trace)
    drop_short = candidates(True, False, f2c2_trace)
    augmentation = candidates(True, True, f2c2_aug_trace)
    require(both == [[0, 1]], "both tests select the unit line")
    require(drop_low == [[0, 1], [0, 1, 2, 3]], "drop low height candidates")
    require(drop_short == [[0], [0, 1], [0, 2], [0, 3]], "drop shortness candidates")
    require(augmentation == [[0, 1], [0, 1, 2, 3]], "augmentation trace candidates")
    return {
        "both": both,
        "drop_low": drop_low,
        "drop_short": drop_short,
        "augmentation": augmentation,
    }


# ---------------------------------------------------------------- duality

E12 = (0, 1, 0, 0)
E21 = (0, 0, 1, 0)
E22 = (0, 0, 0, 1)
M2_BASIS = [I4, E12, E21, E22]
M2_SHORT = [I4, E12]
M2_DEGREES = [0, 0, 1, 1]


def m2_trace(x):
    return x[0] + x[3]


def duality_section():
    points = list(itertools.product(range(2), repeat=4))
    wperp = sorted(x for x in points
                   if all(m2_trace(mat2(w, x)) % 2 == 0 for w in M2_SHORT))
    require(len(wperp) == 4, "dual space has four elements")
    sizes = []
    middle = None
    for shift in (-1, 0, 1):
        selected = []
        for x in points:
            ok = True
            for y, deg in zip(M2_BASIS, M2_DEGREES):
                if shift + deg < 1 and m2_trace(mat2(y, x)) % 2 == 1:
                    ok = False
                    break
            if ok:
                selected.append(x)
        sizes.append(len(selected))
        if shift == 0:
            middle = sorted(selected)
    require(sizes == [1, 4, 16], "solution space sizes")
    require(middle == wperp, "middle solution space is the dual")
    characterization = all(
        (m2_trace(mat2(I4, x)) % 2 == 0 and m2_trace(mat2(E12, x)) % 2 == 0)
        == (x[0] == x[3] and x[2] == 0)
        for x in points)
    require(characterization, "dual characterization")
    return {
        "sizes": sizes,
        "wperp_sha": sha(wperp),
        "characterization": characterization,
    }


# --------------------------------------------------------------- formulas

def formula_products(x, y):
    a, b = x[0], x[1]
    e, f = y[0], y[1]
    if len(x) == 2:
        p = a * e
        q = b * f
        z = (a + b) * (e + f)
        yield "quad", (p, z - p)
        yield "group", (p + q, z - p - q)
    else:
        c, d = x[2], x[3]
        g, h = y[2], y[3]
        A = (a + d) * (e + h)
        B = (c + d) * e
        C = a * (f - h)
        D = d * (g - e)
        L = (a + b) * h
        M = (c - a) * (e + f)
        N = (b - d) * (g + h)
        yield "mat", (A + D - L + N, C + L, B + D, A - B + C + M)


def formulas_section():
    small = (-1, 0, 1)
    pairs2 = list(itertools.product(itertools.product(small, repeat=2), repeat=2))
    out2 = {"quad": [], "group": []}
    for x, y in pairs2:
        results = dict(formula_products(x, y))
        require(results["quad"] == quad_mul(x, y), "quad formula")
        require(results["group"] == group_mul(x, y), "group formula")
        out2["quad"].append([x, y, results["quad"]])
        out2["group"].append([x, y, results["group"]])
    pairs4 = list(itertools.product(itertools.product(small, repeat=4), repeat=2))
    out4 = []
    for x, y in pairs4:
        result = dict(formula_products(x, y))["mat"]
        require(result == mat2(x, y), "strassen formula")
        out4.append([x, y, result])
    require(7 * 2 % 13 == 1, "inverse of two mod 13")
    pairs8 = list(itertools.product(base_vectors(8), repeat=2))
    out8 = []
    for x, y in pairs8:
        evaluated = {}
        for t in (1, -1):
            xt = add4(x[:4], tuple(t * v for v in x[4:]))
            yt = add4(y[:4], tuple(t * v for v in y[4:]))
            evaluated[t] = dict(formula_products(xt, yt))["mat"]
        out = tuple(7 * (p + t * m) % 13
                    for t in (1, -1) for p, m in zip(evaluated[1], evaluated[-1]))
        require(out == tuple(v % 13 for v in crossed(x, y)), "crt interpolation")
        out8.append([x, y, out])
    return {
        "dim2": {name: [len(pairs2), sha(sorted(rows))] for name, rows in out2.items()},
        "dim4": ["mat", len(pairs4), sha(sorted(out4))],
        "crt": [len(pairs8), sha(sorted(out8))],
    }


# ---------------------------------------------------------------- tensor

WEIGHTS = (0, 0, 0, 0, 1, 1, 1, 1)


def tensor_weights(t):
    if t == 1:
        return list(WEIGHTS)
    subs = tensor_weights(t - 1)
    return [a + b for a in subs for b in WEIGHTS]


def quad_form(z):
    total = 0
    for w, v in zip(WEIGHTS, z):
        total += (4 ** w) * v * v
    return total


def tensor_section():
    counts = {}
    bounds_ok = True
    for t in (1, 2, 3):
        weights = tensor_weights(t)
        row = []
        for k in (0, 1, 2, 3):
            row.append(sum(1 for w in weights if w <= k))
            for w in weights:
                if w > k and not 4 ** w > 4 ** k:
                    bounds_ok = False
                if w <= k and not 4 ** w <= 4 ** k:
                    bounds_ok = False
        counts[str(t)] = row
    require(counts["1"] == [4, 8, 8, 8], "tensor counts power one")
    require(counts["2"] == [16, 48, 64, 64], "tensor counts power two")
    require(counts["3"] == [64, 256, 448, 512], "tensor counts power three")
    require(bounds_ok, "tensor coordinate bounds")

    box = list(itertools.product((-1, 0, 1), repeat=8))
    spans = []
    for k in (-1, 0, 1, 2):
        if k < 0:
            collected = {tuple(v % 13 for v in z) for z in box if 4 * quad_form(z) <= 1}
        else:
            limit = 4 ** k
            collected = {tuple(v % 13 for v in z) for z in box if quad_form(z) <= limit}
        rref, pivots = rref_mod([list(v) for v in collected], 13)
        dim = len(rref)
        if k < 0:
            equals = collected == {(0,) * 8}
            expected = 0
        elif k == 0:
            equals = all(v[4:] == (0, 0, 0, 0) for v in collected)
            expected = 4
        else:
            equals = True
            expected = 8
        require(dim == expected, "span dimension at level " + str(k))
        require(equals, "span equals expected filtration at level " + str(k))
        spans.append([k, len(collected), dim, equals, sha(sorted(collected))])

    index_rows = [tuple(1 if i == j else 0 for j in range(8)) for i in range(4)]
    index_rows += [tuple(13 if i == j else 0 for j in range(8)) for i in range(4, 8)]
    index_det = det_cofactor(index_rows)
    require(index_det == 13 ** 4, "inverse image index")
    return {
        "counts": counts,
        "bounds_hold": bounds_ok,
        "spans": spans,
        "inverse_image_index": index_det,
    }


# ------------------------------------------------------------------- rank

RANK_ROWS = [(1, 2, 2, 2), (1, 3, 2, 1), (2, 7, 4, 1), (4, 14, 8, 2)]


def rank_section():
    rows = []
    for h, R, d, t in RANK_ROWS:
        lower = 2 * h <= R
        upper = R <= 4 * h * h - 2 * h + 1
        alder = 2 * d - t <= R
        require(lower and upper and alder, "rank height bounds at h=" + str(h))
        rows.append([h, R, d, t, lower, upper, alder])
    minimal = []
    for h, R in ((1, 2), (1, 3), (2, 7)):
        previous = 4 * (h - 1) ** 2 - 2 * (h - 1) + 1
        ok = previous < R
        require(ok, "height minimality at h=" + str(h))
        minimal.append([h, R, ok])
    return {"rows": rows, "minimal": minimal}


def schedule_section():
    rows = []
    for R in (2, 3, 7, 14):
        for n in (1, 2, 3, 4):
            m = 2 * ((R + n - 1) // n)
            dp = {0: 0}
            trajectory = []
            ok = True
            for i in range(1, m + 1):
                nxt = {}
                for a, v in dp.items():
                    for b in range(1 << n):
                        if a != b:
                            gain = (b & ~a).bit_count()
                            if v + gain > nxt.get(b, -1):
                                nxt[b] = v + gain
                dp = nxt
                at_zero = dp.get(0)
                trajectory.append(at_zero)
                reached = at_zero is not None and at_zero >= R
                if reached != (i == m):
                    ok = False
                if at_zero is not None and at_zero > n * (i // 2):
                    ok = False
            require(ok, "schedule minimality at R=" + str(R) + " n=" + str(n))
            require(trajectory[-1] is not None and trajectory[-1] >= R,
                    "schedule attains bound at R=" + str(R) + " n=" + str(n))
            rows.append([R, n, m, sha(trajectory)])
    return {"rows": rows}


# ------------------------------------------------------------------- main

def run_math():
    return {
        "legs": legs_section(),
        "cubic": cubic_section(),
        "group": group_section(),
        "flags": flags_section(),
        "frobenius": frobenius_section(),
        "subspaces": subspaces_section(),
        "duality": duality_section(),
        "formulas": formulas_section(),
        "tensor": tensor_section(),
        "rank": rank_section(),
        "schedule": schedule_section(),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", default=".")
    parser.add_argument("--math-only", action="store_true")
    parser.add_argument("--trace-stage", action="store_true")
    args = parser.parse_args()
    try:
        root = checked_root(args.root)
    except (OSError, GuardReject) as error:
        print("GUARD-REJECT " + str(error), file=sys.stderr)
        return 12
    if args.trace_stage:
        print("STAGE math", flush=True)
    try:
        result = run_math()
    except MathReject as error:
        print("MATH-REJECT " + str(error), file=sys.stderr)
        return 10
    if not args.math_only:
        if args.trace_stage:
            print("STAGE certificate", flush=True)
        try:
            verify_certificate(root.joinpath("CERTIFICATES.json"), result)
        except CertReject as error:
            print("CERT-REJECT " + str(error), file=sys.stderr)
            return 11
    sys.stdout.buffer.write(encode(result))
    return 0


if __name__ == "__main__":
    sys.exit(main())
