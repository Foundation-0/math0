#!/usr/bin/env python3
"""Dense tensor checks, explicit modular lifts, and small unpruned orbit checks."""

import argparse
from itertools import combinations, combinations_with_replacement, product
import json
import math
import os
from pathlib import Path
import stat
import sys


class CheckError(Exception):
    pass


def require(condition, message):
    if not condition:
        raise CheckError(message)


def certified_path(raw):
    path = Path(raw)
    if not path.is_absolute():
        path = Path.cwd().joinpath(path)
    prefix = Path(path.anchor)
    for name in path.parts[1:]:
        candidate = prefix.joinpath(name)
        require(not stat.S_ISLNK(os.lstat(candidate).st_mode), "path.symlink")
        prefix = prefix.parent if name == ".." else candidate
    return prefix


def read_root(raw):
    certified_path(sys.argv[0])
    root = certified_path(raw)
    require(root.is_dir(), "path.root")
    for variable in ("TMPDIR", "TEMP", "TMP"):
        value = os.environ.get(variable)
        if value:
            lexical = Path(os.path.abspath(value))
            require(not lexical.is_relative_to(root), "path.temp_inside")
            try:
                real = certified_path(value)
            except FileNotFoundError:
                continue
            require(not real.is_relative_to(root), "path.temp_inside")
    return root


def reject_float(token):
    raise CheckError("certificate.noninteger")


def unique_object(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "certificate.duplicate_key")
    return obj


def dot_int(left, right):
    return sum(x * y for x, y in zip(left, right, strict=True))


def axes(dimension):
    return [tuple(int(i == j) for i in range(dimension)) for j in range(dimension)]


def outer(*factors):
    return tuple(math.prod(coordinates) for coordinates in product(*factors))


def sparse(vector, p):
    return {i: a % p for i, a in enumerate(vector) if a % p}


def add_scaled(dest, source, factor, p):
    for i, a in source.items():
        value = (dest.get(i, 0) + factor * a) % p
        if value:
            dest[i] = value
        else:
            dest.pop(i, None)


class ColumnSpace:
    def __init__(self, p, track=False):
        self.p = p
        self.track = track
        self.columns = {}

    def reduce(self, vector):
        remaining = vector.copy()
        coefficients = {}
        while remaining:
            pivot = min(remaining)
            if pivot not in self.columns:
                break
            column, expression = self.columns[pivot]
            scale = remaining[pivot]
            add_scaled(remaining, column, -scale, self.p)
            if self.track:
                add_scaled(coefficients, expression, scale, self.p)
        return remaining, coefficients

    def append(self, vector, index=0):
        remainder, coefficients = self.reduce(vector)
        if remainder:
            pivot = min(remainder)
            inverse = 1 if remainder[pivot] == 1 else self.p - 1
            expression = {index: 1} if self.track else {}
            add_scaled(expression, coefficients, -1, self.p)
            self.columns[pivot] = (
                {i: v * inverse % self.p for i, v in remainder.items()},
                {i: v * inverse % self.p for i, v in expression.items()},
            )
        return bool(remainder)

    def solution(self, target):
        remainder, coefficients = self.reduce(target)
        return None if remainder else coefficients


def rank(columns, p):
    space = ColumnSpace(p)
    for col in columns:
        space.append(sparse(col, p))
    return len(space.columns)


def independent_witness(record, p):
    dimensions = record["shape"]
    terms = record["terms"]
    detector = record["detector"]
    require(len(terms) == record["length"], "witness.length")
    require(len(dimensions) == 3 and len(detector) == math.prod(dimensions), "witness.shape")
    size = len(detector)
    totals = [0] * size
    tangent = ColumnSpace(p)
    pair_columns = [[], [], []]
    for term in terms:
        require([len(v) for v in term] == dimensions, "witness.factor_shape")
        require(all(any(x % p for x in v) for v in term), "witness.zero_factor")
        tensor = outer(*term)
        totals = [u + v for u, v in zip(totals, tensor)]
    require(all(v % p == 0 for v in totals), "witness.cancellation")
    for term in terms:
        tensor = outer(*term)
        for position, d in enumerate(dimensions):
            # Substitute an actual mod-p² lift, then divide its change.
            for j in range(d):
                changed = list(term)
                v = list(changed[position])
                v[j] += p
                changed[position] = v
                difference = [(a - b) // p for a, b in zip(outer(*changed), tensor)]
                require(dot_int(detector, difference) % p == 0, "witness.derivative")
                tangent.append(sparse(difference, p))
            others = [v for i, v in enumerate(term) if i != position]
            pair_columns[position].append(outer(*others))
    divided = [v // p for v in totals]
    require(len(tangent.columns) == record["tangent_rank"], "witness.tangent_rank")
    require(tangent.append(sparse(divided, p)), "witness.carry_membership")
    value = dot_int(detector, divided) % p
    require(value and value == record["pairing"], "witness.pairing")
    require(all(rank((v[i] for v in terms), p) == d for i, d in enumerate(dimensions)),
            "witness.factor_span")
    return [rank(cols, p) for cols in pair_columns]


def normalize(v, p):
    pivot = next((a for a in v if a), 1)
    return tuple(a * pivot % p for a in v)


def projective(p, n):
    for v in product(range(p), repeat=n):
        if any(v) and next(a for a in v if a) == 1:
            yield v


def small_orbit_cover(p, n, length, claimed):
    points = list(projective(p, n))
    group = [basis for basis in product(points if p == 2 else
                                       [v for v in product(range(p), repeat=n) if any(v)],
                                       repeat=n) if rank(basis, p) == n]
    universe = {
        tuple(v) for v in combinations_with_replacement(points, length) if rank(v, p) == n
    }
    for original in claimed:
        if p == 2:
            representative = [tuple(value >> i & 1 for i in range(n)) for value in original]
        else:
            representative = list(map(tuple, original))
        orbit = set()
        for g in group:
            rows = tuple(zip(*g))
            orbit.add(tuple(sorted(normalize(tuple(dot_int(row, x) % p for row in rows), p)
                                   for x in representative)))
        require(orbit <= universe, "orbit.representative_overlap")
        universe.difference_update(orbit)
    require(not universe, "orbit.coverage")
    return len(claimed)


def pure_targets(y, z, p):
    basis_products = [outer(a, b) for a, b in zip(y, z)]
    index = ColumnSpace(p, track=True)
    for i, matrix in enumerate(basis_products):
        require(index.append(sparse(matrix, p), i), "lift.dependent_basis")
    targets = []
    for a, b in product(projective(p, len(y[0])), projective(p, len(z[0]))):
        candidate = outer(a, b)
        coordinates = index.solution(sparse(candidate, p))
        if coordinates is None or len(coordinates) < 2:
            continue
        # Use normalization by factor separately. This can choose different
        # representatives from normalization by first basis coefficient.
        discrepancy = [
            (candidate[j] - sum(c * basis_products[i][j] for i, c in coordinates.items())) // p
            for j in range(len(candidate))
        ]
        targets.append((a, b, coordinates, discrepancy))
    return basis_products, targets


def changes(y, z):
    return [outer(e, z) for e in axes(len(y))] + [outer(y, e) for e in axes(len(z))]


def corrected_factors(y, z, coeff, p):
    a = tuple(x + p * coeff.get(i, 0) for i, x in enumerate(y))
    b = tuple(x + p * coeff.get(len(y) + i, 0) for i, x in enumerate(z))
    return outer(a, b)


def explicit_modular_lift(sample):
    p = sample["prime"]
    y, z = sample["basis_factors"]
    n = len(y[0]) + len(z[0])
    basis_products, targets = pure_targets(y, z, p)
    r, width = len(y), len(basis_products[0])
    require(len(targets) == sample["extra"], "lift.extra_points")
    local_group = r + n
    local_generators = []
    local_solutions = []
    for a, b, _, discrepancy in targets:
        local = basis_products + [tuple(-u for u in t) for t in changes(a, b)]
        local_generators.append(local)
        space = ColumnSpace(p, track=True)
        for j, col in enumerate(local):
            space.append(sparse(col, p), j)
        local_solutions.append(space.solution(sparse(discrepancy, p)))
    fixed = all(solution is not None for solution in local_solutions)
    require(int(not fixed) == sample["adjusted"], "lift.adjustment")
    corrected_basis = basis_products
    if not fixed:
        # Primal block matrix. Each point has its own coefficient and factor
        # changes. Columns for common basis-factor changes span all blocks.
        space = ColumnSpace(p, track=True)
        offset = local_group * len(targets)
        for t, cols in enumerate(local_generators):
            for j, col in enumerate(cols):
                space.append({t * width + i: v for i, v in sparse(col, p).items()},
                             t * local_group + j)
        for h, (a, b) in enumerate(zip(y, z)):
            for j, col in enumerate(changes(a, b)):
                column = {}
                for t, (_, _, coeff, _) in enumerate(targets):
                    if h in coeff:
                        column.update({t * width + i: v
                                       for i, v in sparse([coeff[h] * x for x in col], p).items()})
                space.append(column, offset + h * n + j)
        rhs = sparse([x for _, _, _, d in targets for x in d], p)
        correction = space.solution(rhs)
        require(correction is not None, "lift.primal_inconsistent")
        local_solutions = [
            {j: correction.get(t * local_group + j, 0) for j in range(local_group)}
            for t in range(len(targets))
        ]
        corrected_basis = [
            corrected_factors(a, b, {j: correction.get(offset + h * n + j, 0) for j in range(n)}, p)
            for h, (a, b) in enumerate(zip(y, z))
        ]
    # Verify one simultaneous mod-p² cancellation with one relation row for
    # each target. These are actual lifted pure products, not quotient vectors.
    for (a, b, coord, _), adjust in zip(targets, local_solutions, strict=True):
        lifted = corrected_factors(a, b, {j: adjust.get(r + j, 0) for j in range(n)}, p)
        coeff = [coord.get(j, 0) + p * adjust.get(j, 0) for j in range(r)]
        require(all((v - dot_int(coeff, row)) % (p * p) == 0
                    for v, row in zip(lifted, zip(*corrected_basis))), "lift.mod_p_squared")
    return len(targets), int(not fixed)


def plane_threshold():
    points = list(projective(3, 3))
    rows = []
    for point in points:
        line = [j for j, normal in enumerate(points) if dot_int(point, normal) % 3 == 0]
        require(len(line) == 4, "plane.incidence")
        local = ColumnSpace(3)
        columns = []
        for w in product(range(3), repeat=len(line)):
            if any(dot_int(w, tuple(points[j][i] for j in line)) % 3 for i in range(3)):
                continue
            if local.append(sparse(w, 3)):
                column = {3 * j + i: c * x % 3 for j, c in zip(line, w)
                          for i, x in enumerate(point) if c * x % 3}
                value = sum(c * (dot_int(point, points[j]) // 3) for c, j in zip(w, line)) % 3
                if value:
                    column[39] = value
                columns.append(column)
        require(len(columns) == 2, "plane.row_dimension")
        rows.append(columns)
    checked = 0
    for selection in combinations(rows, 7):
        space = ColumnSpace(3)
        for columns in selection:
            for column in columns:
                space.append(column)
        require(space.append({39: 1}), "plane.detecting_stress")
        checked += 1
    require(checked == math.comb(len(points), 7), "plane.selection_count")
    return checked


def cycle(v):
    # Multiply by t³ and divide by t⁴+t+1 in polynomial coordinates.
    poly = sum(x << (3 + i) for i, x in enumerate(v[:4]))
    for i in range(6, 3, -1):
        if poly & (1 << i):
            poly ^= (1 << i) | (1 << (i - 3)) | (1 << (i - 4))
    return tuple(poly >> i & 1 for i in range(4)) + (v[4],)


def order_five_witness(record):
    phi = record["detector"]
    standard = axes(5)
    identity = {v: cycle(v) for v in standard}
    require(any(v != w for v, w in identity.items()), "order_five.nontrivial")
    for _ in range(4):
        identity = {v: cycle(w) for v, w in identity.items()}
    require(all(v == w for v, w in identity.items()), "order_five.period")
    for j, term in enumerate(product(standard, repeat=3)):
        require(dot_int(phi, outer(*(cycle(v) for v in term))) % 2 == phi[j],
                "order_five.detector_invariance")
    listed = {tuple(map(tuple, term)) for term in record["terms"]}
    require({tuple(cycle(v) for v in term) for term in listed} == listed,
            "order_five.list_invariance")
    vectors = list(projective(2, 5))
    slices = [tuple(phi[i:i + 25]) for i in range(0, 125, 25)]
    # Enumerate all pairs orthogonal to every first slice, then check both
    # contractions with the first vector in ordinary coordinate arrays.
    locus = set()
    for y, z in product(vectors, repeat=2):
        if any(dot_int(m, outer(y, z)) % 2 for m in slices):
            continue
        left = [tuple(dot_int(m, outer(e, z)) % 2 for m in slices) for e in standard]
        right = [tuple(dot_int(m, outer(y, e)) % 2 for m in slices) for e in standard]
        for x in vectors:
            if all(dot_int(x, contraction) % 2 == 0 for contraction in left + right):
                locus.add((x, y, z))
    require(locus == listed, "order_five.locus")
    require(rank((outer(*term) for term in listed), 2) == len(listed) - 1,
            "order_five.relation_dimension")
    return len(locus)


def short_shapes():
    rows = []
    for shape in combinations_with_replacement(range(4, 16), 3):
        if sum(shape) > 16 or shape[:2] == (4, 4):
            continue
        windows = []
        for i, j in combinations(range(3), 2):
            a, b, c = shape[i], shape[j], shape[3 - i - j]
            windows.append([r for r in range(a * b + 1)
                            if r + 1 >= a + b and r + c <= 15 and r + c <= a * b])
        rows.append([list(shape), windows])
    return rows


def census_arithmetic(cert):
    binary = {tuple(row[:3]): row[3:] for row in cert["binary_pairs"]}
    earlier = {tuple(row[:3]): row[3:] for row in cert["earlier_pairs"]}
    ternary = cert["ternary_pairs"]
    for key, (threshold, lists, pairs, removed, fixed, adjusted) in binary.items():
        require(0 < lists <= pairs and 0 <= removed + fixed + adjusted <= pairs,
                "census.binary_accounting")
        if threshold == 4:
            old_lists, old_pairs, old_fixed, old_adjusted = earlier[key]
            require((old_lists, old_pairs) == (lists, pairs), "census.earlier_cover")
            require(old_fixed >= fixed and old_adjusted >= adjusted and
                    old_fixed + old_adjusted == fixed + adjusted + removed, "census.earlier_counts")
        else:
            require(threshold == 5 and key not in earlier, "census.new_cover")
    shapes = short_shapes()
    require(shapes == cert["binary_shapes"], "census.binary_shapes")
    for (a, b, c), (first, _, _) in shapes:
        require(all(binary[a, b, r][0] <= c for r in first), "census.shape_threshold")
    for _, _, _, left, right, fixed, adjusted in ternary:
        require(0 < fixed + adjusted <= left * right, "census.ternary_accounting")
    for rank_min, pencils, nets, low, solved in cert["cube_flags"]:
        require(rank_min in (1, 2, 3) and pencils <= nets and low + solved <= 8191 * nets,
                "census.cube_accounting")
    counts = cert["order_five"]["counts"]
    require(0 < counts[3] <= counts[0] <= (1 << 25) and counts[2] <= counts[1],
            "census.order_five_accounting")
    return {
        "binary_adjusted": sum(row[-1] for row in binary.values()),
        "binary_lifts": sum(row[-1] + row[-2] for row in binary.values()),
        "new_binary_lifts": sum(row[-1] + row[-2] for row in binary.values() if row[0] == 5),
        "earlier_binary_lifts": sum(row[-1] + row[-2] for row in earlier.values()),
        "ternary_lifts": sum(row[-1] + row[-2] for row in ternary),
        "cube_lifts": sum(row[-1] for row in cert["cube_flags"]),
        "short_shapes": len(shapes),
    }


def inspect(cert):
    summary = census_arithmetic(cert)
    fano, plane = cert["binary_witness"], cert["ternary_witness"]
    require(fano["length"] == 28 and plane["length"] == 32, "witness.endpoint")
    independent_witness(fano, 2)
    independent_witness(plane, 3)
    order = cert["order_five"]
    require(len(order["masks"]) == len(order["witnesses"]) == order["counts"][-1],
            "order_five.hit_accounting")
    for mask, witness in zip(order["masks"], order["witnesses"], strict=True):
        require(mask == sum(v << i for i, v in enumerate(witness["detector"])), "order_five.mask")
        require(witness["length"] == 36, "order_five.length")
        require(independent_witness(witness, 2) == [20, 20, 20], "order_five.pair_ranks")
        order_five_witness(witness)
    results = [explicit_modular_lift(sample) for sample in cert["lift_samples"]]
    summary.update({
        "lift_samples": len(results), "primal_lift_relations": sum(row[0] for row in results),
        "adjusted_samples": sum(row[1] for row in results), "witnesses": 2 + len(order["witnesses"]),
        "plane_selections": plane_threshold(),
        "small_orbits": small_orbit_cover(2, 3, 5, cert["small_orbits"]["binary"])
        + small_orbit_cover(3, 2, 4, cert["small_orbits"]["ternary"]),
    })
    require(summary["plane_selections"] == cert["plane_selections"], "census.plane_count")
    return summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", default=Path(__file__).parent)
    args = parser.parse_args()
    try:
        root = read_root(args.root)
        path = certified_path(root.joinpath("CERTIFICATES.json"))
        require(path.is_file(), "certificate.file_type")
        cert = json.loads(path.read_bytes(), parse_float=reject_float, parse_constant=reject_float,
                          object_pairs_hook=unique_object)
        summary = inspect(cert)
    except (CheckError, OSError, KeyError, TypeError, ValueError, IndexError) as error:
        parser.exit(1, f"oracle: {error}\n")
    print(json.dumps(summary, sort_keys=True, separators=(",", ":"), allow_nan=False))


if __name__ == "__main__":
    main()
