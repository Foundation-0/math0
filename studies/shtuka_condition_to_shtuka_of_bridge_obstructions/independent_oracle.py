"""Independent recomputation of the bridge obstructions.

Shares no code with the primary verifier. Path feasibility is decided by
backward search from the goal state, determinants by the Leibniz
permutation expansion, the cubic discriminant by a Sylvester resultant,
algebra elements by polynomial reduction, and solution spaces by
nullspace ranks. All arithmetic is exact integer arithmetic; every
check raises BadMath, a RuntimeError subclass, so -O changes nothing.
"""

import argparse
import hashlib
import itertools
import json
import math
import os
from pathlib import Path
import stat
import sys

INVENTORY = frozenset((
    "README.md", "MANUSCRIPT.md", "verify_shtuka_bridge.py",
    "independent_oracle.py", "mutate_shtuka_bridge.py", "verify_bundle.py",
    "CERTIFICATES.json", "BUNDLE_RECEIPT.json", "SHA256SUMS.txt",
))


class BadMath(RuntimeError):
    pass


class BadCertificate(RuntimeError):
    pass


class UnsafePath(RuntimeError):
    pass


def demand(condition, message):
    if not condition:
        raise BadMath(message)


def path_type(value, final_directory):
    absolute = Path(value)
    if not absolute.is_absolute():
        absolute = Path.cwd().joinpath(absolute)
    parts = absolute.parts
    for end in range(1, len(parts) + 1):
        prefix = Path(*parts[:end])
        flags = os.lstat(prefix).st_mode
        checker = stat.S_ISDIR if final_directory or end < len(parts) else stat.S_ISREG
        if not checker(flags):
            raise UnsafePath("unexpected filesystem object")
    return absolute


def open_root(root):
    path_type(__file__, False)
    base = path_type(root, True)
    if set(os.listdir(base)) != INVENTORY:
        raise UnsafePath("unexpected file inventory")
    for entry in INVENTORY:
        path_type(base.joinpath(entry), False)
    return base


def serialize(data):
    return (json.dumps(data, separators=(",", ":"), sort_keys=True) + "\n").encode("ascii")


def digest(data):
    return hashlib.sha256(serialize(data)).hexdigest()


def reject_token(token):
    raise BadCertificate("unexpected numeric token")


def read_certificate(file, evidence):
    incoming = file.read_bytes()
    try:
        decoded = incoming.decode("utf-8", errors="strict")
        document = json.loads(decoded, parse_float=reject_token,
                             parse_constant=reject_token)
        mismatch = incoming != serialize(evidence) or document != evidence
    except (ValueError, RecursionError) as problem:
        raise BadCertificate("could not decode certificate") from problem
    if mismatch:
        raise BadCertificate("certificate fails independent reconstruction")


# ------------------------------------------------------- exact helpers

def leibniz_det(rows):
    n = len(rows)
    if n == 0:
        return 1
    total = 0
    for perm in itertools.permutations(range(n)):
        inversions = 0
        for i in range(n):
            for j in range(i + 1, n):
                if perm[i] > perm[j]:
                    inversions += 1
        product = 1
        for i in range(n):
            value = rows[i][perm[i]]
            if value == 0:
                product = 0
                break
            product *= value
        total += -product if inversions % 2 else product
    return total


def gauss_jordan_det_mod(rows, p):
    matrix = [[v % p for v in row] for row in rows]
    n = len(matrix)
    result = 1
    for col in range(n):
        pivot = None
        for r in range(col, n):
            if matrix[r][col] % p:
                pivot = r
                break
        if pivot is None:
            return 0
        if pivot != col:
            matrix[col], matrix[pivot] = matrix[pivot], matrix[col]
            result = (-result) % p
        result = result * (matrix[col][col] % p) % p
        inv = pow(matrix[col][col] % p, -1, p)
        for r in range(n):
            if r != col and matrix[r][col] % p:
                factor = matrix[r][col] * inv % p
                matrix[r] = [(a - factor * b) % p
                             for a, b in zip(matrix[r], matrix[col])]
    return result % p


def echelon_basis(rows, q):
    """Incremental reduced basis; returns (rows, pivot columns)."""
    basis = []
    for raw in rows:
        row = [v % q for v in raw]
        for col, brow in basis:
            factor = row[col] % q
            if factor:
                row = [(a - factor * b) % q for a, b in zip(row, brow)]
        pivot = None
        for c in range(len(row)):
            if row[c] % q:
                pivot = c
                break
        if pivot is None:
            continue
        inv = pow(row[pivot] % q, -1, q)
        row = [(v * inv) % q for v in row]
        for i, (col, brow) in enumerate(basis):
            factor = brow[pivot] % q
            if factor:
                basis[i] = (col, [(a - factor * b) % q for a, b in zip(brow, row)])
        basis.append((pivot, row))
    basis.sort(key=lambda item: item[0])
    return [tuple(row) for _, row in basis], [col for col, _ in basis]


def span_rank(rows, q):
    reduced, _ = echelon_basis(rows, q)
    return len(reduced)


def member_of_span(vector, rows, q):
    return span_rank(rows, q) == span_rank(list(rows) + [list(vector)], q)


def factor_list(q):
    out = []
    rest = q
    d = 2
    while rest > 1:
        if rest % d == 0:
            out.append(d)
            while rest % d == 0:
                rest //= d
        d += 1
    return out


# ------------------------------------------------------------- leg paths

def all_orderings(leg):
    found = set()

    def build(prefix, rest):
        if not rest:
            found.add(tuple(prefix))
            return
        for i in range(len(rest)):
            build(prefix + [rest[i]], rest[:i] + rest[i + 1:])

    build([], list(leg))
    return found


def step(state, perm):
    return tuple(s + p for s, p in zip(state, perm))


def unstep(state, perm):
    return tuple(s - p for s, p in zip(state, perm))


def admissible(state):
    return min(state) >= 0


def backward_paths(legs):
    """Complete valid paths, enumerated from the goal backwards."""
    zero = (0,) * len(legs[0])
    found = []

    def undo(index, state, chosen):
        if index < 0:
            if state == zero:
                found.append(tuple(reversed(chosen)))
            return
        for perm in all_orderings(legs[index]):
            previous = unstep(state, perm)
            if admissible(previous):
                undo(index - 1, previous, chosen + [perm])

    undo(len(legs) - 1, zero, [])
    return found


def reachable_layers(legs):
    """Forward reachable state sets, built with explicit frontier lists."""
    zero = (0,) * len(legs[0])
    frontier = [zero]
    layers = [set(frontier)]
    for leg in legs:
        seen = {}
        for state in frontier:
            for perm in all_orderings(leg):
                candidate = step(state, perm)
                if admissible(candidate) and candidate not in seen:
                    seen[candidate] = True
        frontier = sorted(seen)
        layers.append(set(frontier))
    return layers


def profile_of(legs):
    deltas = [sum(leg) for leg in legs]
    return deltas, list(itertools.accumulate(deltas))


def balance_achievable(legs):
    zero = (0,) * len(legs[0])
    sums = {zero: True}
    for leg in legs:
        nxt = {}
        for state in sums:
            for perm in all_orderings(leg):
                nxt[step(state, perm)] = True
        sums = nxt
    return zero in sums


SEQUENCES = {
    "control": ((0, 1), (-1, 1), (-1, 1), (-1, 0)),
    "balanced_zero_total": ((0, 2), (-1, -1), (1, -1)),
    "profile_collision": ((1, 0), (2, -2), (-1, 1), (-1, 0)),
    "zero_total_legs": ((-1, 1), (-1, 1)),
    "single_nonzero": ((1, 0),),
    "zero_legs": ((0, 0), (0, 0)),
}


def legs_evidence():
    evidence = {}
    layers = {}
    agreements = []
    for name, legs in SEQUENCES.items():
        deltas, partials = profile_of(legs)
        paths = backward_paths(legs)
        layers[name] = reachable_layers(legs)
        zero = (0,) * len(legs[0])
        realizable = len(paths) > 0
        agreements.append((name, realizable == (zero in layers[name][-1])))
        evidence[name] = [deltas, partials, balance_achievable(legs), realizable,
                          digest(sorted(paths))]

    control = evidence["control"]
    demand(control[0] == [1, 0, 0, -1], "control delta profile")
    demand(control[1] == [1, 1, 1, 0], "control partial sums")
    demand(sum(control[0]) == 0, "control total balance")
    demand(all(h >= 0 for h in control[1]), "control conservation laws")
    demand(control[2] is True, "control vector balance")
    demand(control[3] is True, "balanced control realizable")

    seq_a = evidence["balanced_zero_total"]
    legs_a = SEQUENCES["balanced_zero_total"]
    demand(seq_a[0] == [2, -2, 0], "sequence A delta profile")
    demand(seq_a[1] == [2, 0, 0], "sequence A partial sums")
    demand(sum(seq_a[0]) == 0, "sequence A total balance")
    demand(all(h >= 0 for h in seq_a[1]), "sequence A conservation laws")
    demand(tuple(sum(c) for c in zip(*legs_a)) == (0, 0), "sequence A unpermuted total zero")
    demand(seq_a[2] is True, "sequence A vector balance")
    demand(seq_a[3] is False, "balanced sequence A impossible")
    demand(layers["balanced_zero_total"][1] == {(0, 2), (2, 0)},
           "sequence A states after leg one")
    demand(all(min(s) == 0 for s in layers["balanced_zero_total"][1]),
           "sequence A zero coordinate")
    demand(layers["balanced_zero_total"][2] == set(), "sequence A leg two kills every state")

    seq_b = evidence["profile_collision"]
    legs_b = SEQUENCES["profile_collision"]
    demand(seq_b[0] == control[0], "sequence B shares control delta profile")
    demand(seq_b[1] == control[1], "sequence B shares control partial sums")
    demand(sum(seq_b[0]) == 0, "sequence B total balance")
    demand(seq_b[2] is True, "sequence B vector balance")
    demand(seq_b[3] is False, "balanced sequence B impossible")
    demand(layers["profile_collision"][1] == {(1, 0), (0, 1)},
           "sequence B states after leg one")
    demand(all(c <= 1 for s in layers["profile_collision"][1] for c in s),
           "sequence B coordinate bound")
    demand(min(legs_b[1]) == -2, "sequence B leg two depth")
    demand(layers["profile_collision"][2] == set(), "sequence B leg two kills every state")
    demand(control[3] != seq_b[3], "scalar profile does not decide realizability")

    seq_c = evidence["zero_total_legs"]
    demand(seq_c[0] == [0, 0], "sequence C delta profile")
    demand(seq_c[1] == [0, 0], "sequence C partial sums")
    demand(seq_c[2] is True, "sequence C vector balance")
    demand(seq_c[3] is False, "balanced sequence C impossible")
    demand(layers["zero_total_legs"][1] == set(), "sequence C first leg negative")

    demand(evidence["single_nonzero"][3] is False, "single nonzero leg impossible")
    demand(sum(evidence["single_nonzero"][0]) != 0, "single nonzero leg unbalanced")
    demand(evidence["zero_legs"][3] is True, "zero legs realizable")
    demand(evidence["zero_legs"][2] is True, "zero legs vector balance")

    for name, ok in agreements:
        demand(ok, name + " search agreement")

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


# ------------------------------------------------------------- cubic data

PRIMES = (2, 3, 5, 7, 11)


def horner(x, a, b, c):
    return ((x + a) * x + b) * x + c


def sylvester_discriminant(a, b, c):
    """Discriminant of x^3 + a x^2 + b x + c via Res(f, f')."""
    rows = [
        [1, a, b, c, 0],
        [0, 1, a, b, c],
        [3, 2 * a, b, 0, 0],
        [0, 3, 2 * a, b, 0],
        [0, 0, 3, 2 * a, b],
    ]
    resultant = leibniz_det(rows)
    return -resultant


def euler_criterion(value, p):
    return pow(value % p, (p - 1) // 2, p) == 1


def cubic_evidence():
    a, b, c = -4, -1, -3
    disc = sylvester_discriminant(a, b, c)
    demand(disc == -1207, "cubic discriminant")
    demand(all(disc % p != 0 for p in PRIMES), "discriminant coprime to primes")
    roots = [len([x for x in range(p) if horner(x, a, b, c) % p == 0]) for p in PRIMES]
    demand(roots == [0, 1, 1, 3, 0], "cubic root counts")
    legendre = [euler_criterion(-311, p) for p in (3, 5, 7, 11)]
    demand(legendre == [True, True, True, False], "legendre symbols of -311")
    demand(-311 % 8 == 1, "minus 311 mod 8")
    demand(all(-311 % p != 0 for p in PRIMES), "minus 311 coprime to primes")
    minus2 = [euler_criterion(-2, 3), euler_criterion(-2, 5)]
    demand(minus2 == [True, False], "minus 2 signs")
    product = 1207 * 311
    demand(product == 375377, "subfield product")
    root = math.isqrt(product)
    demand(root * root != product, "subfield product nonsquare")
    return {
        "discriminant": disc,
        "root_counts": roots,
        "legendre_minus311": legendre,
        "minus311_mod8": -311 % 8,
        "subfield_product": product,
        "subfield_nonsquare": True,
        "minus2_signs": minus2,
    }


# ------------------------------------------------------- matrix witnesses

def nest(flat):
    return [[flat[0], flat[1]], [flat[2], flat[3]]]


def flatten(matrix):
    return (matrix[0][0], matrix[0][1], matrix[1][0], matrix[1][1])


def mmul(x, y):
    return [[sum(x[i][k] * y[k][j] for k in range(2)) for j in range(2)]
            for i in range(2)]


def madd(x, y):
    return [[x[i][j] + y[i][j] for j in range(2)] for i in range(2)]


IDENT = nest((1, 0, 0, 1))
RM = nest((0, -1, 1, -1))
SM = nest((0, 1, 1, 0))
ZERO2 = nest((0, 0, 0, 0))


def group_evidence():
    t = mmul(RM, SM)
    r2 = mmul(RM, RM)
    demand(mmul(r2, RM) == IDENT, "r has order three")
    demand(mmul(SM, SM) == IDENT, "s has order two")
    demand(mmul(t, t) == IDENT, "rs has order two")
    demand(t != mmul(SM, RM), "noncommuting witnesses")
    demand(mmul(SM, t) == r2, "srs equals r2")
    demand(r2[0][0] % 13 != 0, "r2 top left nonzero mod 13")
    witnesses = [RM, SM, t, IDENT]
    det4 = leibniz_det([flatten(m) for m in witnesses])
    demand(abs(det4) == 3, "four by four determinant")
    rows8 = [flatten(m) + (0, 0, 0, 0) for m in witnesses]
    rows8 += [(0, 0, 0, 0) + flatten(mmul(m, RM)) for m in witnesses]
    det8 = leibniz_det(rows8)
    demand(abs(det8) == 9, "eight by eight determinant")
    span_r = span_rank([flatten(RM)], 13)
    with_unit = span_rank([flatten(RM), flatten(IDENT)], 13)
    unit_excluded = span_r < with_unit
    demand(unit_excluded, "unit excluded from r span")
    return {
        "det4_abs": abs(det4),
        "det8_abs": abs(det8),
        "noncommuting": True,
        "srs_equals_r2": True,
        "r2_top_mod13": r2[0][0] % 13,
        "unit_excluded_from_r_span": unit_excluded,
    }


# ------------------------------------------------------------ flag checks

def unit_vectors(d):
    return [[1 if i == j else 0 for j in range(d)] for i in range(d)]


def cross_mul(x, y):
    """Product in M2[C2]; elements are pairs of 2x2 blocks."""
    a, b = x
    c, d = y
    return (madd(mmul(a, c), mmul(b, d)), madd(mmul(a, d), mmul(b, c)))


def poly_mul_mod(x, y, relation):
    """Multiply a + bX by c + dX and reduce X^2 with the given rule."""
    a, b = x
    c, d = y
    constant = a * c
    linear = a * d + b * c
    quadratic = b * d
    add_const, add_linear = relation
    return (constant + quadratic * add_const, linear + quadratic * add_linear)


def dual_mul(x, y):
    return poly_mul_mod(x, y, (0, 1))


def group_alg_mul(x, y):
    return poly_mul_mod(x, y, (1, 0))


def flag_probe(q, basis, mul, trace, unit, label, flatten):
    demand(len(basis) % 2 == 0, label + " even basis length")
    half = len(basis) // 2
    short = basis[:half]
    flat_basis = [flatten(b) for b in basis]
    flat_short = [flatten(b) for b in short]
    gram = [[trace(mul(x, y)) % q for y in basis] for x in basis]
    symmetric = all(gram[i][j] == gram[j][i]
                    for i in range(len(basis)) for j in range(len(basis)))
    demand(symmetric, label + " gram symmetry")
    factors = factor_list(q)
    perfect = all(gauss_jordan_det_mod(gram, p) != 0 for p in factors)
    demand(perfect, label + " perfect pairing")
    basis_unit = all(gauss_jordan_det_mod(flat_basis, p) != 0 for p in factors)
    demand(basis_unit, label + " basis determinant unit")
    unit_in_short = member_of_span(flatten(unit), flat_short, q)
    demand(unit_in_short, label + " unit in short part")
    isotropy = all(trace(mul(x, y)) % q == 0 for x in short for y in short)
    demand(isotropy, label + " short isotropy")
    triple = all(trace(mul(mul(x, y), z)) % q == 0
                 for x in short for y in short for z in short)
    demand(triple, label + " short triple products")
    closed = all(member_of_span(flatten(mul(x, y)), flat_short, q)
                 for x in short for y in short)
    demand(closed, label + " short part closed under multiplication")
    reduced, pivots = echelon_basis(flat_short, q)
    return {
        "label": label,
        "q": q,
        "dim": len(basis),
        "gram_sha": digest(gram),
        "gram_symmetric": symmetric,
        "perfect_pairing": perfect,
        "basis_unit": basis_unit,
        "unit_in_short": unit_in_short,
        "short_isotropy": isotropy,
        "short_triple": triple,
        "short_closed": closed,
        "short_dim": len(reduced),
        "short_rref_sha": digest(reduced),
    }


def flags_evidence():
    def trace8(x):
        return flatten(x[1])[0] + flatten(x[1])[3]

    def trace_coeff(x):
        return x[1]

    def trace_matrix(x):
        flat = flatten(x)
        return flat[0] + flat[3]

    def flat_pair(x):
        return list(x)

    def flat_cross(x):
        return flatten(x[0]) + flatten(x[1])

    def flat_matrix(x):
        return flatten(x)

    unit8 = (nest((1, 0, 0, 1)), ZERO2)
    basis8 = [(nest(v[:4]), nest(v[4:])) for v in
              [tuple(1 if i == j else 0 for j in range(8)) for i in range(8)]]
    rows = [
        flag_probe(13, basis8, cross_mul, trace8, unit8, "matrix algebra", flat_cross),
        flag_probe(2, [(1, 0), (0, 1)], group_alg_mul, trace_coeff, (1, 0),
                   "group algebra", flat_pair),
        flag_probe(25, [(1, 0), (0, 1)], dual_mul, trace_coeff, (1, 0),
                   "dual numbers", flat_pair),
        flag_probe(2, [IDENT, nest((0, 1, 0, 0)), nest((0, 0, 1, 0)), nest((0, 0, 0, 1))],
                   mmul, trace_matrix, IDENT, "matrix ring", flat_matrix),
    ]
    demand([r["short_dim"] for r in rows] == [4, 1, 1, 2], "short part dimensions")
    return rows


# --------------------------------------------------------------- frobenius

def frobenius_evidence():
    t = mmul(RM, SM)
    r2 = mmul(RM, RM)
    elements = [
        ("p2", (RM, ZERO2), (r2, ZERO2)),
        ("p3", (SM, ZERO2), (SM, ZERO2)),
        ("p5", (t, ZERO2), (t, ZERO2)),
        ("p7", (IDENT, ZERO2), (IDENT, ZERO2)),
        ("p11", (ZERO2, RM), (ZERO2, r2)),
    ]
    basis = [(nest(v[:4]), nest(v[4:])) for v in
             [tuple(1 if i == j else 0 for j in range(8)) for i in range(8)]]
    rows = []
    for label, element, inverse in elements:
        action = []
        for x in basis:
            y = cross_mul(cross_mul(element, x), inverse)
            xflat = flatten(x[0]) + flatten(x[1])
            yflat = flatten(y[0]) + flatten(y[1])
            demand((yflat[4:] == (0, 0, 0, 0)) == (xflat[4:] == (0, 0, 0, 0)),
                   label + " preserves decomposition")
            back = cross_mul(cross_mul(inverse, y), element)
            demand(flatten(back[0]) + flatten(back[1]) == xflat,
                   label + " conjugation roundtrip")
            action.append([xflat, yflat])
        rows.append([label, True, True, digest(sorted(action))])
    return rows


# --------------------------------------------------------------- subspaces

def subspace_list():
    """All subspaces of the four-element group algebra over F2."""
    elements = [(0, 0), (1, 0), (0, 1), (1, 1)]

    def add(x, y):
        return ((x[0] + y[0]) % 2, (x[1] + y[1]) % 2)

    found = []
    for mask in range(16):
        subset = [elements[i] for i in range(4) if mask & (1 << i)]
        if (0, 0) not in subset:
            continue
        if all(add(x, y) in subset for x in subset for y in subset):
            found.append(frozenset(subset))
    return found


SUBSPACE_ELEMENTS = subspace_list()


def index_of(element):
    return element[0] + 2 * element[1]


def alg_mul(x, y):
    return poly_mul_mod(x, y, (1, 0))


def alg_trace(x):
    return x[1]


def alg_aug_trace(x):
    return (x[0] + x[1]) % 2


def functional_of(b, trace):
    return (trace(b), trace(alg_mul(b, (0, 1))))


def select_candidates(low, short, trace):
    chosen = []
    for space in SUBSPACE_ELEMENTS:
        if low:
            rows = [functional_of(b, trace) for b in space]
            if span_rank(rows, 2) > 1:
                continue
        if short and (1, 0) not in space:
            continue
        chosen.append(sorted(index_of(e) for e in space))
    return sorted(chosen)


def subspaces_evidence():
    both = select_candidates(True, True, alg_trace)
    drop_low = select_candidates(False, True, alg_trace)
    drop_short = select_candidates(True, False, alg_trace)
    augmentation = select_candidates(True, True, alg_aug_trace)
    demand(both == [[0, 1]], "both tests select the unit line")
    demand(drop_low == [[0, 1], [0, 1, 2, 3]], "drop low height candidates")
    demand(drop_short == [[0], [0, 1], [0, 2], [0, 3]], "drop shortness candidates")
    demand(augmentation == [[0, 1], [0, 1, 2, 3]], "augmentation trace candidates")
    return {
        "both": both,
        "drop_low": drop_low,
        "drop_short": drop_short,
        "augmentation": augmentation,
    }


# ----------------------------------------------------------------- duality

M2_ELEMENTS = [IDENT, nest((0, 1, 0, 0)), nest((0, 0, 1, 0)), nest((0, 0, 0, 1))]
M2_SHORT = [IDENT, nest((0, 1, 0, 0))]
M2_DEGREES = [0, 0, 1, 1]


def trace_functional(w):
    """Coefficients of x -> tr(w x) on the coordinates of x."""
    row = []
    for j in range(4):
        x = [0, 0, 0, 0]
        x[j] = 1
        product = mmul(w, nest(x))
        row.append((product[0][0] + product[1][1]) % 2)
    return row


def nullspace_points(rows, q, width):
    reduced, pivots = echelon_basis(rows, q)
    free = [c for c in range(width) if c not in pivots]
    points = []
    for mask in range(1 << len(free)):
        vector = [0] * width
        for i, c in enumerate(free):
            if mask & (1 << i):
                vector[c] = 1
        for row, col in zip(reduced, pivots):
            total = sum(row[c] * vector[c] for c in free) % q
            vector[col] = (-total) % q
        points.append(tuple(vector))
    return sorted(points)


def duality_evidence():
    width = 4
    wperp_rows = [trace_functional(w) for w in M2_SHORT]
    wperp = nullspace_points(wperp_rows, 2, width)
    demand(len(wperp) == 4, "dual space has four elements")
    sizes = []
    middle = None
    for shift in (-1, 0, 1):
        rows = [trace_functional(y) for y, deg in zip(M2_ELEMENTS, M2_DEGREES)
                if shift + deg < 1]
        points = nullspace_points(rows, 2, width)
        sizes.append(len(points))
        if shift == 0:
            middle = points
    demand(sizes == [1, 4, 16], "solution space sizes")
    demand(middle == wperp, "middle solution space is the dual")
    characterization = True
    for mask in range(16):
        x = tuple((mask >> i) & 1 for i in range(4))
        in_dual = all(sum(r * v for r, v in zip(row, x)) % 2 == 0 for row in wperp_rows)
        if in_dual != (x[0] == x[3] and x[2] == 0):
            characterization = False
    demand(characterization, "dual characterization")
    return {
        "sizes": sizes,
        "wperp_sha": digest(wperp),
        "characterization": characterization,
    }


# ---------------------------------------------------------------- formulas

def strassen_products(x, y):
    a, b, c, d = x
    e, f, g, h = y
    products = [
        (a + d) * (e + h),
        (c + d) * e,
        a * (f - h),
        d * (g - e),
        (a + b) * h,
        (c - a) * (e + f),
        (b - d) * (g + h),
    ]
    A, B, C, D, L, M, N = products
    return (A + D - L + N, C + L, B + D, A - B + C + M)


def two_product_formulas(x, y):
    a, b = x
    e, f = y
    p = a * e
    q = b * f
    z = (a + b) * (e + f)
    return {"quad": (p, z - p), "group": (p + q, z - p - q)}


def reference_quad(x, y):
    return poly_mul_mod(x, y, (0, 1))


def reference_group(x, y):
    return poly_mul_mod(x, y, (1, 0))


def formulas_evidence():
    values = (-1, 0, 1)
    pairs2 = [(x, y) for x in itertools.product(values, repeat=2)
              for y in itertools.product(values, repeat=2)]
    out2 = {"quad": [], "group": []}
    for x, y in pairs2:
        results = two_product_formulas(x, y)
        demand(results["quad"] == reference_quad(x, y), "quad formula")
        demand(results["group"] == reference_group(x, y), "group formula")
        out2["quad"].append([x, y, results["quad"]])
        out2["group"].append([x, y, results["group"]])
    pairs4 = [(x, y) for x in itertools.product(values, repeat=4)
              for y in itertools.product(values, repeat=4)]
    out4 = []
    for x, y in pairs4:
        result = strassen_products(x, y)
        demand(result == flatten(mmul(nest(x), nest(y))), "strassen formula")
        out4.append([x, y, result])
    inv2 = pow(2, -1, 13)
    demand(inv2 == 7, "inverse of two mod 13")
    basis8 = [tuple(1 if i == j else 0 for j in range(8)) for i in range(8)]
    pairs8 = [(x, y) for x in basis8 for y in basis8]
    out8 = []
    for x, y in pairs8:
        evaluated = {}
        for t in (1, -1):
            xt = tuple(x[i] + t * x[i + 4] for i in range(4))
            yt = tuple(y[i] + t * y[i + 4] for i in range(4))
            evaluated[t] = strassen_products(xt, yt)
        first = tuple((evaluated[1][i] + evaluated[-1][i]) * inv2 % 13 for i in range(4))
        second = tuple((evaluated[1][i] - evaluated[-1][i]) * inv2 % 13 for i in range(4))
        out = first + second
        expected = cross_mul((nest(x[:4]), nest(x[4:])), (nest(y[:4]), nest(y[4:])))
        demand(out == tuple(v % 13 for v in flatten(expected[0]) + flatten(expected[1])),
               "crt interpolation")
        out8.append([x, y, out])
    return {
        "dim2": {name: [len(pairs2), digest(sorted(rows))] for name, rows in out2.items()},
        "dim4": ["mat", len(pairs4), digest(sorted(out4))],
        "crt": [len(pairs8), digest(sorted(out8))],
    }


# ------------------------------------------------------------------ tensor

BASE_WEIGHTS = (0, 0, 0, 0, 1, 1, 1, 1)


def weight_table(power):
    table = [()]
    for _ in range(power):
        table = [prefix + (w,) for prefix in table for w in BASE_WEIGHTS]
    return [sum(prefix) for prefix in table]


def form_value(z):
    return sum((4 ** w) * v * v for w, v in zip(BASE_WEIGHTS, z))


def tensor_evidence():
    counts = {}
    bounds_ok = True
    for power in (1, 2, 3):
        weights = weight_table(power)
        row = []
        for k in (0, 1, 2, 3):
            row.append(len([w for w in weights if w <= k]))
            for w in weights:
                if w > k and not 4 ** w > 4 ** k:
                    bounds_ok = False
                if w <= k and not 4 ** w <= 4 ** k:
                    bounds_ok = False
        counts[str(power)] = row
    demand(counts["1"] == [4, 8, 8, 8], "tensor counts power one")
    demand(counts["2"] == [16, 48, 64, 64], "tensor counts power two")
    demand(counts["3"] == [64, 256, 448, 512], "tensor counts power three")
    demand(bounds_ok, "tensor coordinate bounds")

    box = list(itertools.product((-1, 0, 1), repeat=8))
    spans = []
    for k in (-1, 0, 1, 2):
        if k < 0:
            kept = [z for z in box if 4 * form_value(z) <= 1]
        else:
            kept = [z for z in box if form_value(z) <= 4 ** k]
        collected = {tuple(v % 13 for v in z) for z in kept}
        reduced, _ = echelon_basis([list(v) for v in collected], 13)
        dim = len(reduced)
        if k < 0:
            equals = collected == {(0,) * 8}
            expected = 0
        elif k == 0:
            equals = all(v[4:] == (0, 0, 0, 0) for v in collected)
            expected = 4
        else:
            equals = True
            expected = 8
        demand(dim == expected, "span dimension at level " + str(k))
        demand(equals, "span equals expected filtration at level " + str(k))
        spans.append([k, len(collected), dim, equals, digest(sorted(collected))])

    diagonal = [[0] * 8 for _ in range(8)]
    for i in range(4):
        diagonal[i][i] = 1
    for i in range(4, 8):
        diagonal[i][i] = 13
    index_det = leibniz_det(diagonal)
    demand(index_det == 13 ** 4, "inverse image index")
    return {
        "counts": counts,
        "bounds_hold": bounds_ok,
        "spans": spans,
        "inverse_image_index": index_det,
    }


# -------------------------------------------------------------- rank data

RANK_TABLE = [(1, 2, 2, 2), (1, 3, 2, 1), (2, 7, 4, 1), (4, 14, 8, 2)]


def rank_evidence():
    rows = []
    for h, R, d, t in RANK_TABLE:
        lower = 2 * h <= R
        upper = R <= 4 * h * h - 2 * h + 1
        alder = 2 * d - t <= R
        demand(lower and upper and alder, "rank height bounds at h=" + str(h))
        rows.append([h, R, d, t, lower, upper, alder])
    minimal = []
    for h, R in ((1, 2), (1, 3), (2, 7)):
        previous = 4 * (h - 1) ** 2 - 2 * (h - 1) + 1
        ok = previous < R
        demand(ok, "height minimality at h=" + str(h))
        minimal.append([h, R, ok])
    return {"rows": rows, "minimal": minimal}


def schedule_evidence():
    rows = []
    for R in (2, 3, 7, 14):
        for n in (1, 2, 3, 4):
            m = 2 * -(-R // n)
            current = {0: 0}
            trajectory = []
            ok = True
            for i in range(1, m + 1):
                following = {}
                for a, v in current.items():
                    for b in range(1 << n):
                        if a == b:
                            continue
                        gain = bin(b & ~a).count("1")
                        candidate = v + gain
                        if candidate > following.get(b, -1):
                            following[b] = candidate
                current = following
                at_zero = current.get(0)
                trajectory.append(at_zero)
                reached = at_zero is not None and at_zero >= R
                if reached != (i == m):
                    ok = False
                if at_zero is not None and at_zero > n * (i // 2):
                    ok = False
            demand(ok, "schedule minimality at R=" + str(R) + " n=" + str(n))
            demand(trajectory[-1] is not None and trajectory[-1] >= R,
                   "schedule attains bound at R=" + str(R) + " n=" + str(n))
            rows.append([R, n, m, digest(trajectory)])
    return {"rows": rows}


# -------------------------------------------------------------------- main

def evaluate():
    return {
        "legs": legs_evidence(),
        "cubic": cubic_evidence(),
        "group": group_evidence(),
        "flags": flags_evidence(),
        "frobenius": frobenius_evidence(),
        "subspaces": subspaces_evidence(),
        "duality": duality_evidence(),
        "formulas": formulas_evidence(),
        "tensor": tensor_evidence(),
        "rank": rank_evidence(),
        "schedule": schedule_evidence(),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", default=".")
    parser.add_argument("--math-only", action="store_true")
    parser.add_argument("--trace-stage", action="store_true")
    args = parser.parse_args()
    try:
        root = open_root(args.root)
    except (OSError, UnsafePath) as problem:
        print("GUARD-REJECT " + str(problem), file=sys.stderr)
        return 12
    if args.trace_stage:
        print("STAGE math", flush=True)
    try:
        result = evaluate()
    except BadMath as problem:
        print("MATH-REJECT " + str(problem), file=sys.stderr)
        return 10
    if not args.math_only:
        if args.trace_stage:
            print("STAGE certificate", flush=True)
        try:
            read_certificate(root.joinpath("CERTIFICATES.json"), result)
        except BadCertificate as problem:
            print("CERT-REJECT " + str(problem), file=sys.stderr)
            return 11
    sys.stdout.buffer.write(serialize(result))
    return 0


if __name__ == "__main__":
    sys.exit(main())
