#!/usr/bin/env python3
"""Independent exact re-verification of the finite Witt-carry certificates."""

import argparse
import json
import sys
from collections import Counter
from functools import cache
from pathlib import Path
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import lcm


class IndependentFailure(Exception):
    """A failed independent check with a stable identifier."""

    @property
    def check_id(self):
        return self.args[0]

    @property
    def detail(self):
        return self.args[1]


def check(condition, check_id, detail=""):
    if not condition:
        raise IndependentFailure(check_id, detail)


# ---------------------------------------------------------------------------
# List-based linear algebra over F_2 and F_p
# ---------------------------------------------------------------------------


def rref2(rows, ncols):
    """Least-coordinate reduced echelon form, retaining the augmented column."""
    pending = [v for v in rows if v]
    pivots = []
    lead = []
    while pending:
        low = min(v & -v for v in pending)
        pivot = next(v for v in pending if v & low)
        pending = [v ^ pivot if v & low else v for v in pending]
        pending = [v for v in pending if v]
        lead = [v ^ pivot if v & low else v for v in lead]
        lead.append(pivot)
        pivots.append(low.bit_length() - 1)
    check(not pivots or pivots[-1] < ncols, "ind.rref.width")
    return lead, pivots


def rank2(rows, ncols):
    return len(rref2(rows, ncols)[1])


def null_generators(rows, ncols):
    lead, pivots = rref2(rows, ncols)
    return [
        (1 << f) | sum(((v >> f) & 1) << q for v, q in zip(lead, pivots))
        for f in range(ncols) if f not in pivots
    ]


def nullspace2(rows, ncols):
    vectors = [0]
    for v in null_generators(rows, ncols):
        vectors += [v ^ old for old in vectors]
    return vectors


def parity(v):
    return v.bit_count() % 2


def rrefp(rows, ncols, p):
    """Row echelon form over F_p with list rows. Returns (rows, pivots)."""
    mat = [[v % p for v in row] for row in rows]
    pivots = []
    r = 0
    for c in range(ncols):
        sel = None
        for i in range(r, len(mat)):
            if mat[i][c] % p:
                sel = i
                break
        if sel is None:
            continue
        mat[r], mat[sel] = mat[sel], mat[r]
        inv = pow(mat[r][c] % p, -1, p)
        mat[r] = [(v * inv) % p for v in mat[r]]
        for i in range(len(mat)):
            if i != r and mat[i][c] % p:
                f = mat[i][c] % p
                mat[i] = [(a - f * b) % p for a, b in zip(mat[i], mat[r])]
        pivots.append(c)
        r += 1
        if r == len(mat):
            break
    return mat[:r], pivots


def rankp(rows, ncols, p):
    return len(rrefp(rows, ncols, p)[1])


# ---------------------------------------------------------------------------
# Section 1: thin-mode (three-dimensional factor) finite checks
# ---------------------------------------------------------------------------


def dot2(a, b):
    return (a & b).bit_count() % 2


def check_thin_mode():
    """Independent seven-point checks behind the exact minimum 28."""
    pts = list(range(1, 8))
    # Affine functions on the seven points, enumerated directly as f(x)=a+b.x.
    affine = set()
    for a in range(2):
        for b in range(8):
            mask = 0
            for x in pts:
                bit = (a + dot2(b, x)) % 2
                if bit:
                    mask |= 1 << (x - 1)
            affine.add(mask)
    # Cycle kernel: subsets of points whose vector XOR vanishes, via nullspace.
    rows = []
    for b in range(3):
        row = 0
        for x in pts:
            if (x >> b) & 1:
                row |= 1 << (x - 1)
        rows.append(row)
    kernel = set(nullspace2(rows, 7))
    check(kernel == affine, "ind.thin.affine_equals_kernel",
          f"{len(kernel)} vs {len(affine)}")
    # Punctured orthogonal planes (lines) by explicit dot products.
    lines = []
    for x in pts:
        line = [j for j in pts if dot2(x, j) == 0]
        check(len(line) == 3, "ind.thin.line_size", f"x={x}")
        s = line[0] ^ line[1] ^ line[2]
        check(s == 0, "ind.thin.line_sum", f"x={x}")
        lines.append(line)
    # Trace propagation: subsets whose selected points XOR to zero on every line.
    trace_equations = [sum(1 << (j - 1) for j in line if j & (1 << i))
                       for line in lines for i in range(3)]
    good = sorted(nullspace2(trace_equations, len(pts)))
    check(good == [0, (1 << len(pts)) - 1], "ind.thin.trace_masks")
    # Integer half-dot sum over incident pairs.
    half_dot = 0
    for x, line in zip(pts, lines):
        for j in line:
            half_dot += (x & j).bit_count() // 2
    check(half_dot % 2, "ind.thin.half_dot")
    # The three row cofactors form the inverse transpose when the determinant is one.
    def cross(a, b):
        a0, a1, a2 = ((a >> i) & 1 for i in range(3))
        b0, b1, b2 = ((b >> i) & 1 for i in range(3))
        return (a1 * b2 ^ a2 * b1) | ((a2 * b0 ^ a0 * b2) << 1) | ((a0 * b1 ^ a1 * b0) << 2)

    dual_count = 0
    for a, b, c in product(pts, repeat=3):
        first = cross(b, c)
        if not dot2(a, first):
            continue
        Y, Z = (a, b, c), (first, cross(c, a), cross(a, b))
        # Three-summand condition on the first line.
        line0 = lines[0]
        ok = False
        for y, z in zip(Y, Z):
            acc = 0
            for i, j in enumerate(line0):
                if (y & z) >> i & 1:
                    acc ^= j
            if acc:
                ok = True
                break
        check(ok, "ind.thin.three_summands", f"Y={Y}")
        dual_count += 1
    check(dual_count == (8 - 1) * (8 - 2) * (8 - 4), "ind.thin.dual_count")
    print(f"ind thin-mode: {len(affine)} affine patterns, masks {good},"
          f" half-dot {half_dot}, dual bases {dual_count}", flush=True)
    return {
        "affine_patterns": len(affine),
        "trace_masks": good,
        "incidence_half_dot_sum": half_dot,
        "three_summand_checks": dual_count,
        "dual_bases": dual_count,
    }


# ---------------------------------------------------------------------------
# Section 2: connected-span census with an independent lift solver
# ---------------------------------------------------------------------------

# Pure 4x4 products packed row-major: entry (a, b) at bit 4a + b.
PURE_PRODUCTS = {}
for _x in range(1, 16):
    for _y in range(1, 16):
        _m = 0
        for _a in range(4):
            if (_x >> _a) & 1:
                for _b in range(4):
                    if (_y >> _b) & 1:
                        _m |= 1 << (4 * _a + _b)
        PURE_PRODUCTS[_m] = (_x, _y)


def pack_matrix(x, y):
    m = 0
    for a in range(4):
        if (x >> a) & 1:
            for b in range(4):
                if (y >> b) & 1:
                    m |= 1 << (4 * a + b)
    return m


def tangent_directions(x, y):
    """The eight elementary variations of the pure product x y^t."""
    dirs = []
    for a in range(4):
        dirs.append(pack_matrix(1 << a, y))
    for b in range(4):
        dirs.append(pack_matrix(x, 1 << b))
    return dirs


TANGENTS = {m: tangent_directions(x, y) for m, (x, y) in PURE_PRODUCTS.items()}


def normalized_left_lists(r):
    """Find least multisets by joining equivalent coordinate presentations."""
    extras = list(combinations_with_replacement(range(1, 16), r - 4))
    parent = {row: row for row in extras}
    units = (1, 2, 4, 8)

    def root(row):
        while row != parent[row]:
            parent[row] = parent[parent[row]]
            row = parent[row]
        return row

    def join(a, b):
        a, b = sorted((root(a), root(b)))
        parent[b] = a

    for row in extras:
        for i, j in combinations(units, 2):
            mapped = [v ^ i ^ j if bool(v & i) != bool(v & j) else v for v in row]
            join(row, tuple(sorted(mapped)))
        for v in set(row) - set(units):
            for unit in units:
                if v & unit:
                    rest = list(row)
                    rest.remove(v)
                    rest.append(unit)
                    join(row, tuple(sorted(w ^ v ^ unit if w & unit else w for w in rest)))
    return [units + row for row in extras if root(row) == row]


def normalized_right_lists(r):
    """Choose the four pivot positions first, then fill dependent positions."""
    out = []
    for a, b, c in combinations(range(1, r), 3):
        pivots = {0: 1, a: 2, b: 4, c: 8}
        options = [
            (pivots[i],) if i in pivots else range(1, 1 << sum(j < i for j in pivots))
            for i in range(r)
        ]
        out.extend(product(*options))
    return out


def census_pairs(r):
    """Filter packed batches by the minors of each supported matrix sum."""
    right = normalized_right_lists(r)
    left = normalized_left_lists(r)
    all_lists = (1 << len(right)) - 1
    columns = [[bytearray((len(right) + 7) // 8) for _ in range(r)] for _ in range(4)]
    for i, row in enumerate(right):
        byte, flag = i // 8, 1 << (i % 8)
        for j, v in enumerate(row):
            for k in bits_of(v):
                columns[k][j][byte] |= flag
    plane_sums = []
    for column in columns:
        totals = [0]
        for plane in column:
            vector = int.from_bytes(plane, "little")
            totals += [old ^ vector for old in totals]
        plane_sums.append(totals)

    edges = list(combinations(range(r), 2))
    supports = [tuple(j for j in range(r) if s & (1 << j)) for s in range(1 << r)]
    survivors = []
    for y in left:
        masks = [sum(1 << j for j, v in enumerate(y) if v & (1 << k)) for k in range(4)]
        ties = [(a, b) for a, b in edges if y[a] == y[b]]
        usable = all_lists
        adj = {edge: 0 for edge in edges}
        for s, ix in enumerate(supports):
            if len(ix) < 2:
                continue
            rows = [tuple(plane[s & mask] for plane in plane_sums) for mask in masks]
            nonzero = [a | b | c | d for a, b, c, d in rows]
            nonzero_matrix = nonzero[0] | nonzero[1] | nonzero[2] | nonzero[3]
            usable &= nonzero_matrix
            bad = 0
            for i, j in combinations(range(4), 2):
                if s & masks[i] in (0, s & masks[j]) or not s & masks[j]:
                    continue
                u, v = rows[i], rows[j]
                for a, b in combinations(range(4), 2):
                    bad |= (u[a] & v[b]) ^ (u[b] & v[a])
            pure = nonzero_matrix & ~bad
            ceiling = max(y[i] for i in ix)
            smaller = 0
            equal = all_lists
            for k in reversed(range(4)):
                if ceiling & (1 << k):
                    smaller |= equal & ~nonzero[k]
                    equal &= nonzero[k]
                else:
                    equal &= ~nonzero[k]
            usable &= ~(pure & smaller)
            for edge in combinations(ix, 2):
                adj[edge] |= pure
        near = [usable] + [0] * (r - 1)
        for _ in range(r - 1):
            before = near.copy()
            for (a, b), linked in adj.items():
                near[a] |= before[b] & linked
                near[b] |= before[a] & linked
            if before == near:
                break
        for connected in near:
            usable &= connected
        while usable:
            low = usable & -usable
            z = right[low.bit_length() - 1]
            usable -= low
            if all(z[a] < z[b] < (z[a] ^ z[b]) for a, b in ties):
                survivors.append((y, z))
    return left, right, survivors


def solve_lift_system(y, z):
    """Test the divided carry against annihilators and solve for the corrections."""
    products = [pack_matrix(a, b) for a, b in zip(y, z)]
    dirs = [TANGENTS[m] for m in products]
    # For each tensor entry record which basis products occupy it.
    locations = [sum(1 << i for i, m in enumerate(products) if m & (1 << q))
                 for q in range(16)]
    sums = [0]
    for m in products:
        sums += [m ^ prev for prev in sums]
    forms = []
    needs_adjustment = False
    for support, m in enumerate(sums):
        if support.bit_count() < 2 or m not in PURE_PRODUCTS:
            continue
        annihilators = null_generators(products + TANGENTS[m], 16)
        if not annihilators:
            continue
        carry = sum(((support & occupied).bit_count() // 2 % 2) << q
                    for q, occupied in enumerate(locations))
        for form in annihilators:
            bit = parity(form & carry)
            forms.append((support, form, bit))
            needs_adjustment |= bool(bit)
    if not needs_adjustment:
        return 0

    constraints = []
    width = 8 * len(products)
    for support, form, rhs in forms:
        coefficient = sum(parity(form & d) << (8 * i + j)
                          for i in bits_of(support) for j, d in enumerate(dirs[i]))
        constraints.append(coefficient | (rhs << width))
    reduced, pivots = rref2(constraints, width + 1)
    check(width not in pivots, "ind.lift.inconsistent")
    solution = sum(((row >> width) & 1) << pivot for row, pivot in zip(reduced, pivots))
    mask = (1 << width) - 1
    check(all(parity(solution & row & mask) == row >> width for row in constraints),
          "ind.lift.solution")
    return 1


def check_census(r):
    left, right, bases = census_pairs(r)
    check(bool(bases), "ind.census.nonempty")
    adjusted = sum(solve_lift_system(y, z) for y, z in bases)
    fixed = len(bases) - adjusted
    print(f"ind census rank {r}: {len(left)} left, {len(right)} right,"
          f" {len(bases)} pairs, fixed/adjusted ({fixed}, {adjusted})", flush=True)
    return {
        "rank": r,
        "left_lists": len(left),
        "right_lists": len(right),
        "connected_pairs": len(bases),
        "fixed_basis_lifts": fixed,
        "common_adjustment_lifts": adjusted,
        "all_systems_consistent": True,
    }


# ---------------------------------------------------------------------------
# Section 3: Fano core, extended core, and the 28^3 witnesses (set-based)
# ---------------------------------------------------------------------------


def bits_of(v):
    return [i for i in range(v.bit_length()) if v & (1 << i)]


def tensor_indices(term, shape):
    """Flat indices of a pure tensor as a set (entrywise representation)."""
    x, y, z = term
    out = set()
    for i in bits_of(x):
        for j in bits_of(y):
            base = (i * shape[1] + j) * shape[2]
            for k in bits_of(z):
                out.add(base + k)
    return out


def entrywise_carry(terms, shape, tag):
    """Entrywise integer sum; returns the bit-1 carry set. Checks cancellation."""
    counts = {}
    for term in terms:
        for idx in tensor_indices(term, shape):
            counts[idx] = counts.get(idx, 0) + 1
    check(all(c % 2 == 0 for c in counts.values()), f"{tag}.cancellation")
    return {idx for idx, c in counts.items() if (c // 2) % 2 == 1}


def pack_indices(idxs, nbits):
    v = 0
    for i in idxs:
        v |= 1 << i
    return v


def dual_form_indices(d1, d2):
    """Diagonal dual form as a set of flat indices."""
    out = set()
    for z in range(1, 8):
        for i in bits_of(z):
            out.add((i * d1 + (z - 1)) * d2 + (z - 1))
    return out


def build_fano_terms_ind():
    terms = []
    for x in range(1, 8):
        line = [j for j in range(1, 8) if (x & j).bit_count() % 2 == 0]
        m = 0
        for j in line:
            m |= 1 << (j - 1)
        terms.append((x, m, m))
        for j in line:
            terms.append((x, 1 << (j - 1), m ^ (1 << (j - 1))))
    return terms


def tangent_variation_sets(terms, shape):
    """All elementary variation tensors as sets of flat indices."""
    out = []
    for (x, y, z) in terms:
        for i in range(shape[0]):
            out.append(tensor_indices((1 << i, y, z), shape))
        for j in range(shape[1]):
            out.append(tensor_indices((x, 1 << j, z), shape))
        for k in range(shape[2]):
            out.append(tensor_indices((x, y, 1 << k), shape))
    return out


def check_fano_core_ind():
    terms = build_fano_terms_ind()
    shape = tuple(max(v[i].bit_length() for v in terms) for i in range(3))
    a, b, c = shape
    carry, pairing, rank = tuple_statistics(terms, shape, "ind.fano")
    return {"shape": list(shape), "length": len(terms), "ambient_dimension": a * b * c,
            "tangent_rank": rank, "carry_weight": len(carry), "dual_pairing_mod_2": pairing}


def pair_pack(a, b, n):
    """Pack the outer product of vectors a (bits < m) and b (bits < n)."""
    v = 0
    for i in bits_of(a):
        for j in bits_of(b):
            v |= 1 << (i * n + j)
    return v


def ordered_residuals(columns):
    """Exhibit convention: reduce only the occupied leading coordinates."""
    width = max(map(int.bit_length, columns))
    leading = [0] * width
    recipes = [0] * width
    order = []
    for j, original in enumerate(columns):
        residual, recipe = original, 1 << j
        for q in reversed(range(width)):
            if residual >> q & 1:
                if not leading[q]:
                    leading[q], recipes[q] = residual, recipe
                    order.append(q)
                    break
                residual ^= leading[q]
                recipe ^= recipes[q]
    return [(leading[q], recipes[q]) for q in order]


def prefix_relations(columns):
    """Recover each dependency by its last column using independent inputs."""
    independent = []
    for i, v in enumerate(columns):
        trial = independent + [i]
        width = max(columns[t].bit_length() for t in trial)
        equations = [sum(((columns[t] >> q) & 1) << j for j, t in enumerate(trial))
                     for q in range(width)]
        _, pivots = rref2(equations, len(trial))
        if len(pivots) == len(trial):
            independent.append(i)
        else:
            relation, = null_generators(equations, len(trial))
            yield sum(1 << trial[j] for j in bits_of(relation))


def tuple_statistics(terms, dims, name):
    space = dims[0] * dims[1] * dims[2]
    carry = entrywise_carry(terms, dims, name)
    lam = dual_form_indices(dims[1], dims[2])
    pairing = len(lam & carry) % 2
    check(pairing != 0, name + ".detected")
    tangent = tangent_variation_sets(terms, dims)
    check(all(len(lam & v) % 2 == 0 for v in tangent), name + ".annihilated")
    return carry, pairing, rank2([pack_indices(v, space) for v in tangent], space)


def build_extended_ind():
    small = build_fano_terms_ind()
    size = len(small)
    d = max(y.bit_length() for _, y, _ in small)
    rows = [sum(1 << t for t, (_, y, _) in enumerate(small) if y & (1 << q))
            for q in range(d)]
    for relation in prefix_relations([pair_pack(x, z, d) for x, _, z in small]):
        if rank2(rows + [relation], size) > len(rows):
            rows.append(relation)
    terms = [(x, sum(((row >> i) & 1) << j for j, row in enumerate(rows)), z)
             for i, (x, _, z) in enumerate(small)]
    dims = tuple(max(t[i].bit_length() for t in terms) for i in range(3))
    check(all(rank2([t[i] for t in terms], d) == d for i, d in enumerate(dims)),
          "ind.extended.factor_spans")
    carry, _, rank = tuple_statistics(terms, dims, "ind.extended")
    products = []
    duals = []
    pair_ranks = []
    for i in range(3):
        j, k = [m for m in range(3) if m != i]
        cols = [pair_pack(t[j], t[k], dims[k]) for t in terms]
        products.append(cols)
        duals.append(null_generators(cols, dims[j] * dims[k]))
        pair_ranks.append(dims[j] * dims[k] - len(duals[-1]))
        check(pair_ranks[-1] + dims[i] == size, "ind.extended.saturation")
    contractions = [
        min(rank2([v[j] for v in terms if parity(q & v[i])], dims[j])
            for q in range(1, 1 << dims[i]))
        for i, j in ((0, 2), (2, 0))
    ]
    check(contractions[0] > 2 and contractions[1] > 1, "ind.extended.column_uniqueness")

    feasible = set()
    pure_products = 0
    _, dy, dz = dims
    for z in range(1, 1 << dz):
        equations = [sum(parity(form & pair_pack(1 << j, z, dz)) << j for j in range(dy))
                     for form in duals[0]]
        for y in nullspace2(equations, dy):
            if not y:
                continue
            pure_products += 1
            for x in range(1, 1 << dims[0]):
                xz, xy = pair_pack(x, z, dz), pair_pack(x, y, dy)
                if all(not parity(form & xz) for form in duals[1]) and all(
                    not parity(form & xy) for form in duals[2]
                ):
                    feasible.add((x, y, z))
    check(feasible == set(terms), "ind.extended.compatible_triples")
    check(len({(y, z) for _, y, z in feasible}) == size, "ind.extended.distinct_pairs")
    return terms, dims, carry, rank, products, pair_ranks, contractions, pure_products, feasible


@cache
def extended_data():
    return build_extended_ind()


def check_extended_ind():
    terms, dims, carry, rank, _, ranks, contractions, pure_count, feasible = extended_data()
    a, b, c = dims
    return {
        "shape": list(dims),
        "length": len(terms),
        "ambient_dimension": a * b * c,
        "core_tangent_rank": rank,
        "carry_weight": len(carry),
        "pair_ranks": ranks,
        "min_contraction_dimensions": contractions,
        "rank_one_pair_products": pure_count,
        "compatible_triples": len(feasible),
        "saturation_sums": [d + r for d, r in zip(dims, ranks)],
    }


def check_global_ind():
    terms, dims, carry, _, products, ranks, _, _, _ = extended_data()
    size = len(terms)
    big = (size,) * 3

    def index(coords):
        a, b, c = coords
        return (a * size + b) * size + c

    def embed(p):
        i, rem = divmod(p, dims[1] * dims[2])
        return index((i, *divmod(rem, dims[2])))

    marker = set()
    corrections = [[set() for _ in big] for _ in terms]
    for i, columns in enumerate(products):
        j, h = [m for m in range(3) if m != i]
        for a, (vector, recipe) in enumerate(ordered_residuals(columns), dims[i]):
            for q in bits_of(vector):
                c = [0] * 3
                c[i] = a
                c[j], c[h] = divmod(q, dims[h])
                marker.add(index(c))
            for t in bits_of(recipe):
                corrections[t][i].add(a)
    E = marker | {embed(p) for p in carry}

    rebuilt = entrywise_carry(terms, big, "ind.global")
    for term, per_axis in zip(terms, corrections):
        for i, values in enumerate(per_axis):
            variation = list(term)
            variation[i] = sum(1 << u for u in values)
            rebuilt.symmetric_difference_update(tensor_indices(variation, big))
    check(rebuilt == E, "ind.global.witt_target")

    ranks_of_slices = []
    for i, d in enumerate(dims):
        j, h = [q for q in range(3) if q != i]
        slices = [0] * size
        for q in E:
            a, tail = divmod(q, size * size)
            c = (a, *divmod(tail, size))
            slices[c[i]] |= 1 << (size * c[j] + c[h])
        rank = rank2(slices, size * size)
        check(rank == size, "ind.global.flattening")
        ranks_of_slices.append(rank)
        for region in ((True, False), (False, True), (True, True)):
            mask = sum(1 << (a * size + b) for a, b in product(range(size), repeat=2)
                       if (a >= dims[j], b >= dims[h]) == region)
            if all(region):
                check(not any(s & mask for s in slices), "ind.global.corner")
            else:
                check(rank2([s & mask for s in slices[:d]], size * size) == d,
                      "ind.global.cross_rank")
        expected = [
            sum(1 << ((q // dims[h]) * size + q % dims[h]) for q in bits_of(row))
            for row, _ in ordered_residuals(products[i])
        ]
        check(slices[d:] == expected, "ind.global.primed_basis")

    lam = dual_form_indices(size, size)
    check(all(not len(lam & v) % 2 for v in tangent_variation_sets(terms, big)),
          "ind.global.annihilation")
    wp, dp = len(lam & E) % 2, len(lam & marker) % 2
    check(wp != dp and dp == 0, "ind.global.pairings")
    print(f"ind global cube: ranks {ranks_of_slices}, weights {len(E)}, {len(marker)}",
          flush=True)
    return {
        "shape": list(big),
        "flattening_ranks": ranks_of_slices,
        "marker_dimensions": ranks,
        "witt_only_weight": len(E),
        "degree_one_only_weight": len(marker),
        "separator_pairing_mod_2": wp,
        "degree_only_pairing_mod_2": dp,
        "lift_reconstruction_exact": rebuilt == E,
        "witt_only_support": sorted(E),
        "degree_one_only_support": sorted(marker),
    }


# The six-label law and the two free extension inputs are mathematical data.
ORDER = 75
ANCHOR_POLYNOMIAL = (763, -38, -14, 1)
LOWER_MOMENTS = {
    ("", 0): Fraction(1),
    ("222", 1): Fraction(273, 5402),
    ("2222", 0): Fraction(-1061, 97236),
    ("22222", 0): Fraction(-5873, 3068336),
    ("22224", 2): Fraction(80701, 27615024),
    ("222222", 2): Fraction(817891, 322175280),
    ("222222", 0): Fraction(41189, 241631460),
    ("22244", 3): Fraction(-19, 10000),
    ("222244", 0): Fraction(11, 25000),
    ("222224", 1): Fraction(-100019053, 201359550000),
    ("222244", 2): Fraction(-11222387, 604078650000),
    ("222444", 4): Fraction(27, 100000),
    ("224444", 6): Fraction(-1, 8000),
}
MARK_INCREMENT = Fraction(1, 10**6)
COMPLETE_MOMENT = Fraction(-1, 1000)


@cache
def free_edges(n):
    return tuple((i, j) for j in range(2, n) for i in range(1, j))


def completed_edges(n, mask):
    edges = set()
    odd = set()
    for i in bits_of(mask):
        a, b = free_edges(n)[i]
        edges.add((a, b))
        odd ^= {a, b}
    edges.update((0, j) for j in odd)
    return frozenset(edges)


@cache
def graph_statistics(edges):
    degree = Counter(i for edge in edges for i in edge)
    triangles = sum(((a, b) in edges and (b, c) in edges and (a, c) in edges)
                    for a, b, c in combinations(sorted(degree), 3))
    return "".join(str(d) for d in sorted(degree.values())), triangles, frozenset(degree)


def cubic_rows(n):
    """Path signatures with repeated internal labels counted before graph reduction."""
    signatures = []
    for j in range(n):
        walks = Counter()
        for degree, coefficient in enumerate(ANCHOR_POLYNOMIAL):
            if degree == 0:
                if not j:
                    walks[frozenset()] += coefficient
                continue
            for internal in product(range(n + 2), repeat=degree - 1):
                fresh = set(internal) - set(range(n))
                if fresh == {n + 1}:
                    continue
                if len(fresh) == 2 and internal.index(n) > internal.index(n + 1):
                    continue
                sequence = (0, *internal, j)
                path = {(0, j)} if j else set()
                for a, b in zip(sequence, sequence[1:]):
                    if a == b:
                        break
                    path ^= {(min(a, b), max(a, b))}
                else:
                    count = 1
                    for k in range(len(fresh)):
                        count *= ORDER - n - k
                    walks[frozenset(path)] += coefficient * count
        signatures.append(walks)
    return [
        [(Counter(), completed_edges(n, i), weights) for weights in signatures]
        for i in range(1 << len(free_edges(n)))
    ]


def derive_cubic():
    systems = []
    for block in cubic_rows(5):
        for row, graph, walks in block:
            for path, count in walks.items():
                if count:
                    degrees, triangles, support = graph_statistics(graph ^ path)
                    check(not (degrees == "444444" and support == frozenset(range(6))),
                          "ind.cubic.mark_absent")
                    row[degrees, triangles] += count
            systems.append(row)
    unknowns = sorted({key for row in systems for key, count in row.items()
                       if count and len(key[0]) == 7})
    augmented = [
        [Fraction(row[k]) for k in unknowns] +
        [-sum(row[k] * LOWER_MOMENTS[k] for k in LOWER_MOMENTS)]
        for row in systems
    ]
    for i in range(len(unknowns)):
        k = next((r for r in range(i, len(augmented)) if augmented[r][i]), None)
        check(k is not None, "ind.cubic.underdetermined")
        augmented[i], augmented[k] = augmented[k], augmented[i]
        q = augmented[i][i]
        augmented[i] = [v / q for v in augmented[i]]
        for r, row in enumerate(augmented):
            if r != i and row[i]:
                augmented[r] = [u - row[i] * v for u, v in zip(row, augmented[i])]
    check(not any(row[-1] for row in augmented[len(unknowns):]), "ind.cubic.inconsistent")
    solved = {k: augmented[i][-1] for i, k in enumerate(unknowns)}
    complete = frozenset(combinations(range(7), 2))
    degrees, triangles, _ = graph_statistics(complete)
    extension = {**solved, (degrees, triangles): COMPLETE_MOMENT}
    moments = {**LOWER_MOMENTS, **extension}
    check(all(not sum(count * moments.get(k, 0) for k, count in row.items())
              for row in systems), "ind.cubic.substitution")
    return solved, extension


@cache
def character_orbits(n, preserve_mark):
    """Partition switched sign masks by permutations fixing vertex zero."""
    edges = free_edges(n)
    edge_bits = {edge: 1 << i for i, edge in enumerate(edges)}
    generators = []
    for a in range(1, n - 1):
        if preserve_mark and a == 5:
            continue  # Keep both labels in or both out of the marked six.
        labels = list(range(n))
        labels[a], labels[a + 1] = labels[a + 1], labels[a]
        generators.append([edge_bits[tuple(sorted((labels[i], labels[j])))] for i, j in edges])

    unseen = set(range(1 << len(edges)))
    orbits = []
    while unseen:
        orbit = [unseen.pop()]
        for mask in orbit:
            positions = tuple(bits_of(mask))
            for permuted_bits in generators:
                image = sum(permuted_bits[i] for i in positions)
                if image in unseen:
                    unseen.remove(image)
                    orbit.append(image)
        orbits.append(orbit)
    return orbits


def mass_table(n, moments, marked):
    size = 1 << len(free_edges(n))
    coeff = {}
    for mask in range(size):
        deg, tri, support = graph_statistics(completed_edges(n, mask))
        value = Fraction(moments.get((deg, tri), 0))
        if marked and deg == "444444" and support == frozenset(range(6)):
            value += MARK_INCREMENT
        if value:
            coeff[mask] = value
    common = lcm(*(v.denominator for v in coeff.values()))
    terms = [(mask, v.numerator * (common // v.denominator)) for mask, v in coeff.items()]
    values = [0] * size
    for orbit in character_orbits(n, marked and n > 6):
        # Sum the signed moment contributions directly at one orbit representative.
        representative = orbit[0]
        mass = sum(-v if parity(mask & representative) else v for mask, v in terms)
        for mask in orbit:
            values[mask] = mass
    denominator = size * common
    check(min(values) > 0 and sum(values) == denominator, "ind.law.mass")
    return [Fraction(v, denominator) for v in values]


def event_matrix(n, mask):
    signs = [[int(i != j) for j in range(n)] for i in range(n)]
    for q in bits_of(mask):
        i, j = free_edges(n)[q]
        signs[i][j] = signs[j][i] = -1
    return signs


def event_triple(n, mask, i, j, marked, laws):
    matrix = event_matrix(n, mask)
    masses = laws[n, marked]
    w = masses[mask]
    start = len(free_edges(n))
    extension_sum = sum(
        laws[n + 1, marked][mask | (t << start)] *
        (-1 if bool(i and t & (1 << (i - 1))) != bool(j and t & (1 << (j - 1))) else 1)
        for t in range(1 << (n - 1))
    )
    second = w * sum(a * b for a, b in zip(matrix[i], matrix[j]))
    return w * (i == j), w * matrix[i][j], second + (ORDER - n) * extension_sum


def characteristic_psd(matrix):
    """Check det(t I + A) for nonnegative coefficients and return the rank."""
    size = len(matrix)
    check(all(len(row) == size for row in matrix)
          and all(matrix[i][j] == matrix[j][i] for i in range(size) for j in range(i)),
          "ind.projector.symmetry")
    denominator = lcm(*(Fraction(v).denominator for row in matrix for v in row))
    integral = [[int(v * denominator) for v in row] for row in matrix]

    # Symmetry gives tr(A^2k) and tr(A^(2k+1)) from entrywise inner products.
    traces = [0, sum(integral[i][i] for i in range(size))]
    power = integral
    for k in range(1, size // 2 + 1):
        traces.append(sum(v * v for row in power for v in row))
        if 2 * k + 1 <= size:
            following = [[0] * size for _ in range(size)]
            for i, row in enumerate(power):
                for j in range(i + 1):
                    value = sum(u * v for u, v in zip(row, integral[j]))
                    following[i][j] = following[j][i] = value
            traces.append(sum(u * v for row, next_row in zip(power, following)
                              for u, v in zip(row, next_row)))
            power = following

    # Newton identities give the elementary symmetric functions of the eigenvalues.
    coefficients = [1]
    for k in range(1, size + 1):
        numerator = sum((-1) ** (j - 1) * traces[j] * coefficients[k - j]
                        for j in range(1, k + 1))
        coefficient, remainder = divmod(numerator, k)
        check(remainder == 0, "ind.projector.coefficient_integral")
        check(coefficient >= 0, "ind.projector.coefficient_sign", f"degree {size - k}")
        coefficients.append(coefficient)
    return max(k for k, coefficient in enumerate(coefficients) if coefficient)


def projector_ranks(pattern, laws):
    count = 1 << (4 - 1)
    n4, n5 = len(free_edges(4)), len(free_edges(5))

    def triple_at(i, j, u, v, same, marked):
        if i < 4 and j < 4:
            return event_triple(4, pattern, i, j, False, laws)
        if i < 4:
            return event_triple(5, pattern | (v << n4), i, 4, False, laws)
        if same:
            return event_triple(5, pattern | (u << n4), 4, 4, False, laws) if u == v else (0, 0, 0)
        mask = pattern | (u << n4) | (v << n5)
        return tuple(a + b for a, b in zip(
            event_triple(6, mask, 4, 5, marked, laws),
            event_triple(6, mask | (count << n5), 4, 5, marked, laws),
        ))

    diagonal = [[triple_at(4, 4, u, v, True, False) for v in range(count)] for u in range(count)]
    ordinary = [[triple_at(4, 4, u, v, False, False) for v in range(count)] for u in range(count)]
    distinguished = [[triple_at(4, 4, u, v, False, True) for v in range(count)] for u in range(count)]
    check(distinguished != ordinary, "ind.projector.mark_visible")

    def compressed(sizes):
        # Each coordinate records its group, its attachment type and multiplicity.
        labels = [(i, i, 1) for i in range(4)]
        labels += [(4 + g, t, n) for g, n in enumerate(sizes) for t in range(count)]
        matrix = []
        for a, u, n in labels:
            row = []
            for b, v, m in labels:
                if a < 4 or b < 4:
                    i, j, x, y = (a, b, u, v) if a <= b else (b, a, v, u)
                    row.append(tuple(n * m * t for t in triple_at(i, j, x, y, False, False)))
                elif a == b:
                    other = distinguished if n == 2 else ordinary
                    row.append(tuple(n * d + n * (n - 1) * o
                                     for d, o in zip(diagonal[u][v], other[u][v])))
                else:
                    row.append(tuple(n * m * t for t in ordinary[u][v]))
            matrix.append(row)
        return matrix

    def contrast(other):
        return [[tuple(a - b for a, b in zip(d, o)) for d, o in zip(drow, orow)]
                for drow, orow in zip(diagonal, other)]

    sectors = (contrast(ordinary), compressed((ORDER - 4,)),
               contrast(distinguished), compressed((2, ORDER - 6)))
    ranks = []
    for sector in sectors:
        # Polynomial projectors for eigenvalues -7 and (21 +/- sqrt(5))/2.
        iso = [[Fraction(t - 21 * s + 109 * i, 305) for i, s, t in row] for row in sector]
        a = [[Fraction(t[0]) - p for t, p in zip(row, prow)] for row, prow in zip(sector, iso)]
        b = [[2 * t[1] - 21 * t[0] + 35 * p for t, p in zip(row, prow)]
             for row, prow in zip(sector, iso)]
        twice = [u + v for u, v in zip(a, b)] + [v + [5 * x for x in u] for u, v in zip(a, b)]
        ranks.append((characteristic_psd(iso), characteristic_psd(twice)))
    return tuple(ranks)


def trace_obstruction():
    triangle = graph_statistics(frozenset(combinations(range(3), 2)))[:2]
    oriented = 6 * len(list(combinations(range(ORDER), 3)))
    cubic_trace = oriented * LOWER_MOMENTS[triangle]
    check(cubic_trace.denominator == 1, "ind.trace.integral")
    residue = cubic_trace.numerator % 4
    # Every triangle contributes either six or minus six, congruent modulo four.
    seidel = (oriented // 6) * (-6) % 4
    check(residue != seidel, "ind.trace.obstruction")

    return cubic_trace.numerator, residue, seidel


def check_seven_ind():
    solved, extension = derive_cubic()
    laws = {}
    for marked in (False, True):
        for n in range(4, 8):
            masses = mass_table(n, {**LOWER_MOMENTS, **extension}, marked)
            laws[n, marked] = masses
            if n > 4:
                previous = laws[n - 1, marked]
                check(all(sum(masses[i::len(previous)]) == w for i, w in enumerate(previous)),
                      "ind.law.projective")
    patterns = range(1 << len(free_edges(4)))
    configurations = {projector_ranks(pattern, laws) for pattern in patterns}
    cubic_trace, residue, seidel = trace_obstruction()

    def rational_text(q):
        return f"{q.numerator}/{q.denominator}"

    print(f"ind seven labels: {len(solved)} cubic moments, trace {cubic_trace}, "
          f"residues {residue}, {seidel}", flush=True)
    return {
        "new_cubic_moments": len(solved),
        "moment_table": [{"degrees": k[0], "triangles": k[1], "moment": rational_text(extension[k])}
                         for k in sorted(extension)],
        "ordinary_min_mass": rational_text(min(laws[7, False])),
        "marked_min_mass": rational_text(min(laws[7, True])),
        "anchor_patterns_checked": len(patterns),
        "projector_patterns": len(configurations),
        "projector_ranks_per_pattern": [[list(pair) for pair in rs] for rs in sorted(configurations)],
        "formal_cubic_trace": cubic_trace,
        "formal_trace_residue_mod_4": residue,
        "seidel_trace_residue_mod_4": seidel,
        "outcome_II_persists": residue != seidel,
    }


def field_kernel(equations, width, p):
    reduced, pivots = rrefp(equations, width, p)
    for f in range(width):
        if f not in pivots:
            vector = [0] * width
            vector[f] = 1
            for row, j in zip(reduced, pivots):
                vector[j] = -row[f] % p
            yield vector


def ternary_incidence():
    """A cyclic incidence trade with one wrap contributing to the divided sum."""
    p = 3
    v = [(1, 0, -i) for i in range(p)]
    d = [(1, -1, -i) for i in range(p)]
    h = [(0, 1, -t) for t in range(2)]
    normals = v + d + h
    width = len(normals)
    incidence = [((0, 1, 0), [(j, 1) for j in range(p)]),
                 ((1, 1, 0), [(j, -1) for j in range(p, 2 * p)])]
    for i in range(p):
        incidence.extend([
            ((i, 0, 1), [(i, 1), (i + p, -1), (2 * p, -1)]),
            ((i, 1, 1), [(i, -1), ((i - 1) % p + p, 1), (2 * p + 1, 1)]),
        ])
    # Standard order puts the two rows of each cyclic index before the two end rows.
    incidence = incidence[2:] + incidence[:2]
    terms = []
    for x, row in incidence:
        a = dict(row)
        indicators = [int(j in a) for j in range(width)]
        entries = [a.get(j, 0) % p for j in range(width)]
        terms.append([list(x), indicators, entries])
        for j, _ in row:
            terms.append([list(x), [int(k == j) for k in range(width)],
                          [0 if k == j else -entries[k] % p for k in range(width)]])
    return terms, normals, p


def multiset_carry(terms, p):
    counts = Counter()
    for t in terms:
        nonzero = [[(i, v) for i, v in enumerate(factor) if v] for factor in t]
        for (a, x), (b, y), (c, z) in product(*nonzero):
            counts[a, b, c] += x * y * z
    check(all(v % p == 0 for v in counts.values()), "ind.prime.cancellation")
    return {k: (v // p) % p for k, v in counts.items() if (v // p) % p}


def check_prime_ind():
    terms, normals, p = ternary_incidence()
    source_length = len(terms)

    def pair_with_dual(tensor):
        return sum(v * normals[b][a] for (a, b, c), v in tensor.items()
                   if a < 3 and b == c and b < len(normals)) % p

    detected = pair_with_dual(multiset_carry(terms, p))
    check(bool(detected), "ind.prime.detected")
    x, y, z = terms[0]
    terms = [[x + [1], y, z], [[0] * len(x) + [p - 1], y, z]] + [
        [v + [0], w, u] for v, w, u in terms[1:]
    ]
    length = len(terms)
    check(pair_with_dual(multiset_carry(terms, p)) == detected, "ind.prime.split")

    def pair_columns(i):
        a, b = [j for j in range(3) if j != i]
        return [[x * y % p for x in t[a] for y in t[b]] for t in terms]

    for i in range(3):
        equations = list(zip(*pair_columns(i)))
        rows = list(zip(*(t[i] for t in terms)))
        for relation in field_kernel(equations, length, p):
            trial = rows + [relation]
            if rankp(trial, length, p) > len(rows):
                rows = trial
        columns = list(zip(*rows))
        for t, col in zip(terms, columns):
            t[i] = list(col)
    dims = [len(v) for v in terms[0]]
    carry = multiset_carry(terms, p)
    check(pair_with_dual(carry) == detected, "ind.prime.projected")
    markers = {}
    lifts = [[v + [0] * (length - len(v)) for v in t] for t in terms]
    pair_ranks = []
    for i in range(3):
        a, b = [j for j in range(3) if j != i]
        cols = pair_columns(i)
        # A maximal independent subset, leaving the original products unchanged.
        _, chosen = rrefp(list(zip(*cols)), length, p)
        pair_ranks.append(len(chosen))
        check(len(chosen) + dims[i] == length, "ind.prime.saturation")
        for k, j in enumerate(chosen, dims[i]):
            for q, v in enumerate(cols[j]):
                if v:
                    coord = [0] * 3
                    coord[a], coord[b] = divmod(q, dims[b])
                    coord[i] = k
                    markers[tuple(coord)] = v
            lifts[j][i][k] = p
    target = carry | markers
    check(multiset_carry(lifts, p) == target, "ind.prime.lift")
    lower = pair_with_dual(target)
    check(lower == detected, "ind.prime.target")
    ranks = []
    for i in range(3):
        j, k = [a for a in range(3) if a != i]
        flattening = [[0] * (length * length) for _ in range(length)]
        mixed = [[[], []] for _ in range(dims[i])]
        for (u, v) in product(range(length), repeat=2):
            regions = (u >= dims[j], v >= dims[k])
            idx = [0] * 3
            idx[j], idx[k] = u, v
            for a, row in enumerate(flattening):
                idx[i] = a
                entry = target.get(tuple(idx), 0)
                row[u * length + v] = entry
                check(not (all(regions) and entry), "ind.prime.corner")
                if a < dims[i] and regions in ((True, False), (False, True)):
                    mixed[a][int(regions[1])].append(entry)
        for col in (0, 1):
            block = [row[col] for row in mixed]
            check(rankp(block, len(block[0]), p) == dims[i], "ind.prime.cross_rank")
        ranks.append(rankp(flattening, length * length, p))
        check(ranks[-1] == length, "ind.prime.flattening")
    for x, y, z in terms:
        for i in range(3):
            check(sum(normals[j][i] * y[j] * z[j] for j in range(len(normals))) % p == 0,
                  "ind.prime.first_partial")
        for j, normal in enumerate(normals):
            on_line = sum(a * b for a, b in zip(normal, x)) % p
            check(on_line * y[j] % p == on_line * z[j] % p == 0, "ind.prime.other_partial")
    return {"prime": p, "source_length": source_length, "length": length,
            "core_shape": dims, "pair_ranks": pair_ranks, "flattening_ranks": ranks,
            "dual_pairing": lower}


def independent_bound():
    """Find the first budget permitting other sorted shapes by enumeration."""
    narrowest = 4
    for length in range(3 * narrowest - 1, 4 * narrowest):
        shapes = list(combinations_with_replacement(range(narrowest, length + 1), 3))
        possible = [t for t in shapes if sum(t) <= length + 1]
        if any(t[:2] != (narrowest, narrowest) for t in possible):
            break
    else:
        raise IndependentFailure("ind.bound.no_transition", "")
    ranks = set()
    for budget in range(1, length):
        for a in range(narrowest, budget + 1):
            if a + 2 * narrowest <= budget + 1:
                ranks.update(range(narrowest + narrowest - 1, budget - a + 1))
    return length, sorted(ranks)


def assemble(sealed):
    def verified(key, compute):
        value = compute()
        check(sealed[key] == value, "ind.certificate.section." + key)
        return value

    glob = verified("global_separation", check_global_ind)
    thin = verified("thin_mode", check_thin_mode)
    fano = verified("fano_core", check_fano_core_ind)
    extended = verified("extended_core", check_extended_ind)
    seven = verified("seven_labels", check_seven_ind)
    prime = verified("prime_cube", check_prime_ind)
    floor, ranks = independent_bound()
    census = {f"rank_{r}": check_census(r) for r in ranks}
    return {
        "bundle": "witt_carry_minimality_and_separation",
        "certified_results": {
            "binary_length_floor": {
                "certified_interval": [floor, fano["length"]],
                "simultaneous_lift_checks": sum(x["connected_pairs"] for x in census.values()),
                "all_systems_consistent": all(x["all_systems_consistent"] for x in census.values()),
            },
            "three_dimensional_mode": {
                "exact_minimum_length": fano["length"],
                "witness_shape": fano["shape"],
                "other_modes_at_least": len(range(1, 1 << fano["shape"][0])),
            },
            "global_union_separation": {
                k: glob[k] for k in ("shape", "witt_only_weight", "degree_one_only_weight")
            },
            "seven_label_outcome_II": {
                "formal_trace": seven["formal_cubic_trace"],
                "formal_residue_mod_4": seven["formal_trace_residue_mod_4"],
                "seidel_residue_mod_4": seven["seidel_trace_residue_mod_4"],
            },
        },
        "thin_mode": thin,
        "lift_census": census,
        "fano_core": fano,
        "extended_core": extended,
        "global_separation": glob,
        "seven_labels": seven,
        "prime_cube": prime,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare the entire sealed certificate")
    parser.parse_args()
    try:
        path = Path(__file__).with_name("witt_minimality_certificates.json")
        try:
            sealed = path.read_bytes()
            data = json.loads(sealed)
        except (OSError, ValueError) as error:
            raise IndependentFailure("ind.certificate.read", str(error)) from error
        sections = {"bundle", "certified_results", "thin_mode", "lift_census", "fano_core",
                    "extended_core", "global_separation", "seven_labels", "prime_cube"}
        check(isinstance(data, dict) and data.keys() == sections, "ind.certificate.structure")
        expected = (json.dumps(assemble(data), sort_keys=True, indent=2) + "\n").encode("utf-8")
        check(expected == sealed, "ind.certificate.mismatch")
    except IndependentFailure as error:
        print(json.dumps({"verdict": "rejected", "check": error.check_id,
                          "detail": error.detail}, sort_keys=True), file=sys.stderr)
        return 1
    print("INDEPENDENT PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
