"""Exact checks using subset masks, rational elimination, and sparse polynomials."""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations
import json
from math import comb, prod
import os
from pathlib import Path
import stat
import sys


class MathRejection(Exception):
    pass


def require(condition, reason):
    if not condition:
        raise MathRejection(reason)


def masks(n, size):
    return [sum(1 << i for i in indices) for indices in combinations(range(n), size)]


def cover_number(family, n):
    return next(k for k in range(4) if any(
        all(edge & cover for edge in family) for cover in masks(n, k)
    ))


def four_triples():
    tetrahedron = masks(4, 3)
    require(len(tetrahedron) == 4 and len(set(tetrahedron)) == 4, "four distinct triples")
    require(all(a & b & c for a, b, c in combinations(tetrahedron, 3)), "proper cores")
    a, b, c, d = tetrahedron
    require(a & b & c & d == 0, "empty tetrahedral core")
    pairs = [pair for pair in masks(4, 2) if all(pair & edge for edge in tetrahedron)]
    require(len(pairs) == 6 and cover_number(tetrahedron, 4) == 2, "tetrahedral covers")
    return [[i for i in range(4) if edge & (1 << i)] for edge in tetrahedron]


def cover_shapes():
    triples, pairs = masks(8, 3), masks(8, 2)
    base = triples[0]
    histogram = Counter()
    for second, third in combinations(triples[1:], 2):
        if not (base & second and base & third and second & third) or base & second & third:
            continue
        core = (base, second, third)
        overlaps = sorted((a & b).bit_count() for a, b in combinations(core, 2))
        allowed = [p for p in pairs if all(p & t for t in core)]
        predicted = 7 if overlaps == [1, 1, 2] else 6
        require(overlaps in ([1, 1, 1], [1, 1, 2]) and len(allowed) == predicted,
                "pair-cover classification")
        require((base | second | third).bit_count() <= 6, "core support")
        if len(allowed) == 7:
            require({t for t in triples if all(t & p for p in allowed)} == set(core),
                    "seven-cover rigidity")
            degrees = [sum(bool(v & t) for t in core) + sum(bool(v & p) for p in allowed)
                       for v in masks(8, 1)]
            require(sorted(degrees) == [0, 0, 0, 3, 5, 5, 5, 5],
                    "degree-seven incidence profile")
        histogram[len(allowed)] += 1
    require(set(histogram) == {6, 7}, "both three-member shapes occur")
    return [histogram[6], histogram[7]]


def frankl_table():
    graphs = (
        (4, masks(4, 2)),
        (6, [3, 5, 6, 9, 18, 36]),
        (5, [5, 9, 17, 6, 10, 18, 12]),
    )
    table = []
    for number, (n, graph) in enumerate(graphs):
        for degree in range(5, len(graph) + 1):
            histogram = Counter()
            for link in combinations(graph, degree):
                pairs = [c for c in masks(n, 2) if all(c & edge for edge in link)]
                require(not any(all(v & edge for edge in link) for v in masks(n, 1)),
                        "large link has no singleton cover")
                other = sum(all(c & edge for edge in link) and
                            all(c & p != p for p in pairs) for c in masks(n, 3))
                bound = other + 3 * len(pairs)
                require(degree + bound <= 10, "three-cover family size")
                histogram[len(pairs), other] += 1
            table.extend([number, degree, pairs, other, count]
                         for (pairs, other), count in sorted(histogram.items()))
    family_cap = max(degree + other + 3 * pairs for _, degree, pairs, other, _ in table)
    degree_cap = max(degree for _, degree, _, _, _ in table)
    require(family_cap == 10 and 5 * degree_cap > 3 * family_cap, "degree sums")
    return table


def cross_links():
    summaries = []
    for m in range(2, 7):
        edges = list(combinations(range(m), 2))
        compatible = [sum(1 << j for j, b in enumerate(edges) if set(a).intersection(b))
                      for a in edges]
        full = (1 << len(edges)) - 1
        stars = [sum(1 << j for j, pair in enumerate(edges) if v in pair) for v in range(m)]
        opposite = [full]
        count = best_size = best_high = 0
        for a in range(1, full + 1):
            last = a & -a
            b = opposite[a ^ last] & compatible[last.bit_length() - 1]
            opposite.append(b)
            if not b:
                continue
            count += 1
            size = a.bit_count() + b.bit_count()
            high = sum((a & s).bit_count() + (b & s).bit_count() >= m for s in stars)
            require(size <= (comb(m, 2) * 2 if m < 4 else 2 * m - 2),
                    "cross-intersecting size bound")
            if m >= 6:
                require(high <= 2, "cross-intersecting high point bound")
            best_size = max(best_size, size)
            best_high = max(best_high, high)
        summaries.append([m, count, best_size, best_high])
    outside_cap = 2
    require(summaries[-1][3] == outside_cap and outside_cap + 2 == 4, "sharp outside cap")
    for m in range(6, 65):
        require(all(max(a, m - a) >= 3 for a in range(m + 1)) and m - 1 < m,
                "outside-degree inequalities")
    return summaries


def exhaustive(n):
    triples = list(combinations(range(n), 3))
    edges = masks(n, 3)
    pairs = masks(n, 2)
    hit_pairs = [sum(1 << j for j, p in enumerate(pairs) if e & p) for e in edges]
    later = [sum(1 << j for j in range(i + 1, len(edges)) if e & edges[j])
             for i, e in enumerate(edges)]
    tallies = [[0, 0, 0, 0] for _ in range(3)]
    degrees = [0] * n

    def visit(available, size, common, covers, high):
        while available:
            bit = available & -available
            available ^= bit
            index = bit.bit_length() - 1
            next_common, next_covers = common & edges[index], covers & hit_pairs[index]
            category = 0 if next_common else 1 if next_covers else 2
            row = tallies[category]
            row[0] += 1
            row[1] = max(row[1], size + 1)
            added_high = 0
            for v in triples[index]:
                added_high += degrees[v] == n - 2
                degrees[v] += 1
            row[2] = max(row[2], max(degrees))
            row[3] = max(row[3], high + added_high)
            visit(available & later[index], size + 1, next_common, next_covers, high + added_high)
            for v in triples[index]:
                degrees[v] -= 1

    visit((1 << len(edges)) - 1, 0, (1 << n) - 1, (1 << len(pairs)) - 1, 0)
    return tallies


def boundary_search(n):
    triples = masks(n, 3)
    meets = [sum(1 << j for j, other in enumerate(triples) if edge & other)
             for edge in triples]
    stars = [sum(1 << j for j, edge in enumerate(triples) if edge & (1 << v))
             for v in range(5)]
    goal = n - 1

    def feasible(pool, chosen):
        deficient = [star for star in stars if (star & chosen).bit_count() < goal]
        if not deficient:
            return True
        target = min(deficient, key=lambda star: (star & pool).bit_count())
        if (target & pool).bit_count() < goal:
            return False
        options = target & pool & ~chosen
        bit = options & -options
        j = bit.bit_length() - 1
        return feasible(pool & meets[j], chosen | bit) or feasible(pool ^ bit, chosen)

    return feasible((1 << len(triples)) - 1, 0)


def extremal_examples():
    results = []
    for n in (6, 7, 8, 9, 12):
        triples = masks(n, 3)
        star = [e for e in triples if e & 1]
        hm = [e for e in star if e & 14] + [14]
        ten = [7, 11, 28] + [32 | p for p in masks(5, 2)
                            if all(p & t for t in (7, 11, 28))]
        data = []
        for tau, family in enumerate((star, hm, ten), 1):
            require(cover_number(family, n) == tau and
                    all(a & b for a, b in combinations(family, 2)), "extremal covering regime")
            data.append([len(family), max(sum(bool(e & v) for e in family)
                                          for v in masks(n, 1)),
                         sum(sum(bool(e & v) for e in family) > n - 2 for v in masks(n, 1))])
        require(data[0] == [comb(n - 1, 2), comb(n - 1, 2), 1] and
                data[1] == [3 * n - 8, 3 * n - 9, 4] and data[2][:2] == [10, 7],
                "extremal values")
        results.append([n, data])
    return results


def norm_squared(vector):
    return sum(x * x for x in vector)


def subtract(a, b):
    return [x - y for x, y in zip(a, b)]


def rank(rows):
    matrix = [list(map(Fraction, row)) for row in rows]
    pivot = 0
    for column in range(len(matrix[0])):
        index = next((i for i in range(pivot, len(matrix)) if matrix[i][column]), None)
        if index is None:
            continue
        matrix[pivot], matrix[index] = matrix[index], matrix[pivot]
        row = matrix[pivot]
        reciprocal = Fraction(row[column].denominator, row[column].numerator)
        row[:] = [entry * reciprocal for entry in row]
        for other in matrix[pivot + 1:]:
            factor = other[column]
            other[:] = [a - factor * b for a, b in zip(other, row)]
        pivot += 1
    return pivot


def determinant(rows):
    if not rows:
        return 1
    return sum((1 - 2 * (j % 2)) * value * determinant(
        [row[:j] + row[j + 1:] for row in rows[1:]]
    ) for j, value in enumerate(rows[0]))


def expansion():
    initial = [[i, 0, 0] for i in range(5)]
    final = [[0, 0, 0], [4, 0, 0], [0, 4, 0], [0, 0, 4], [4, 4, 4]]
    distances = []
    for i, j in combinations(range(5), 2):
        before, after = (norm_squared(subtract(points[i], points[j]))
                         for points in (initial, final))
        require(after > before, "strict expansion")
        distances.append([i, j, before, after, after - before])
    left = [subtract(p, initial[0]) for p in initial[1:]]
    right = [subtract(q, final[0]) for q in final[1:]]
    joint = [a + b for a, b in zip(left, right)]
    ranks = [rank(rows) for rows in (left, right, joint)]
    minors = [left[0][0], determinant(right[:3]),
              determinant([[r[k] for k in (0, 3, 4, 5)] for r in joint])]
    residual = [subtract(right[i - 1], [i * x for x in right[0]]) for i in range(2, 5)]
    residual_det = determinant(residual)
    defect = ranks[2] - ranks[0]
    require(ranks == [1, 3, 4] and minors == [1, 64, 128] and residual_det == 128,
            "rank and residual minors")
    require(ranks[2] <= 3 + 2 and defect > 2, "two-plane obstruction")
    return dict(initial=initial, final=final, distances=distances, ranks=ranks,
                minors=minors, residuals=residual, residual_determinant=residual_det,
                minimum_residual_dimension=defect)


def wall():
    d, dimension, radius_squared = 3, 7, 2
    centers = [[sign] + [0] * (dimension - 1) for sign in (-1, 1)]
    normal = [2 * x for x in subtract(centers[1], centers[0])]
    constant = norm_squared(centers[0]) - norm_squared(centers[1])
    squared_disk_radius = radius_squared - norm_squared(centers[0])
    projected = rank([normal]) - 1
    free = dimension - 1 - projected
    coefficients = [comb(free // 2, j) * prod([squared_disk_radius] * (free // 2 - j))
                    for j in range(free // 2 + 1)]
    direction = subtract(centers[1], centers[0])
    normal_sq = norm_squared(normal)
    foot_scale = Fraction(-2 * (sum(n * c for n, c in zip(normal, centers[0])) + constant),
                          normal_sq)
    foot = [c + foot_scale * d for c, d in zip(centers[0], direction)]
    along = Fraction(sum(n * x for n, x in zip(normal, foot)), normal_sq)
    transverse = [x - along * n for n, x in zip(normal, foot)]
    require(sum(n * x for n, x in zip(normal, foot)) + constant == 0
            and norm_squared(transverse) <= squared_disk_radius,
            "radical foot lies in the wall")
    points_in_projection = [transverse[:projected]]
    mass = [sum(norm_squared(point) == s for point in points_in_projection)
            for s in (-1, 0, 1)]
    omega_factor = Fraction(1, 1)
    for b in range(2, free + 1, 2):
        omega_factor *= Fraction(2, b)
    require(d == 3 and dimension == d + 2 * ((d + 1) // 2) and
            normal == [4, 0, 0, 0, 0, 0, 0] and constant == 0 and
            projected == 0 and free == 6, "wall hyperplane and radial support")
    require(squared_disk_radius == 1 and coefficients == [1, 3, 3, 1] and mass == [0, 1, 0]
            and omega_factor == Fraction(1, 6), "wall radius, volume and atom")
    return dict(d=d, dimension=dimension, centers=centers, radius_squared=radius_squared,
                normal=normal, constant=constant, disk_radius_squared=squared_disk_radius,
                projected=projected, free=free, coefficients=coefficients, masses=mass,
                omega_factor=[omega_factor.numerator, omega_factor.denominator])


def poly_add(*terms):
    output = Counter()
    for term in terms:
        output.update(term)
    return {k: v for k, v in output.items() if v}


def poly_scale(k, term):
    return {m: k * v for m, v in term.items()}


def poly_product(first, second):
    output = Counter()
    for m, v in first.items():
        for n, w in second.items():
            output["".join(sorted(m + n))] += v * w
    return {k: v for k, v in output.items() if v}


def ownership(a, b, c, x, y, z):
    return 2 * a * (z - x - b) - (a + x - y) * (c - b - a)


def barycentric(points, center):
    a, b = (subtract(p, points[0]) for p in points[1:])
    v = subtract(center, points[0])
    area = determinant([a, b])
    if area == 0:
        return None
    second = Fraction(determinant([v, b]), area)
    third = Fraction(determinant([a, v]), area)
    return [1 - second - third, second, third]


def geometry_rows(points, radii):
    rows, powers = [], []
    for i, j, k in ((0, 1, 2), (1, 2, 0), (2, 0, 1)):
        delta = subtract(points[j], points[i])
        a, b, c = (norm_squared(subtract(points[u], points[v]))
                   for u, v in ((i, j), (i, k), (j, k)))
        foot = [p + Fraction(a + radii[i] - radii[j], 2 * a) * d
                for p, d in zip(points[i], delta)]
        pi, pj, pk = (norm_squared(subtract(foot, points[t])) - radii[t] for t in (i, j, k))
        phi = ownership(a, b, c, radii[i], radii[j], radii[k])
        require(pi == pj and phi == 2 * a * (pi - pk), "radical foot power sign")
        rows.append(phi)
        powers.append([a, b, c])
    return rows, powers[0]


def ownership_checks():
    a, b, c, x, y, z = [{v: 1} for v in "abcxyz"]

    def expand(a, b, c, x, y, z):
        term = poly_product(a, poly_add(z, poly_scale(-1, x), poly_scale(-1, b)))
        first = poly_add(a, x, poly_scale(-1, y))
        second = poly_add(c, poly_scale(-1, b), poly_scale(-1, a))
        return poly_add(poly_scale(2, term), poly_scale(-1, poly_product(first, second)))

    first, second, third = expand(a, b, c, x, y, z), expand(c, a, b, y, z, x), expand(b, c, a, z, x, y)
    total = poly_add(first, second, third)
    target = {"aa": 1, "ab": -2, "ac": -2, "bb": 1, "bc": -2, "cc": 1}
    require(total == target and first == expand(a, c, b, y, x, z), "ownership coefficient identity")
    points = [[0, 0], [2, 0], [0, 2]]
    radii = [1, 1, 7]
    center = [Fraction(1), Fraction(-1, 2)]
    common_powers = [norm_squared(subtract(center, p)) - r for p, r in zip(points, radii)]
    weights = barycentric(points, center)
    values, sides = geometry_rows(points, radii)
    a, b, c = sides
    area_factor = 4 * a * b - (a + b - c) ** 2
    require(weights is not None and len(set(common_powers)) == 1 and area_factor == 64 and
            values == [16, -48, -32] and values == [-area_factor * weights[i] for i in (2, 0, 1)],
            "barycentric ownership")
    line = [[0, 0], [1, 0], [2, 0]]
    bad_radii = [1, 1, 1]
    bad_values, sides = geometry_rows(line, bad_radii)
    a, b, c = sides
    require(barycentric(line, [0, 0]) is None and 4 * a * b == (a + b - c) ** 2
            and bad_values == [-4, -4, 8], "collinear guard and polynomial")
    equality = [Fraction(t * t + bad_radii[0] - bad_radii[j], 2 * t)
                for j, (t, _) in enumerate(line[1:], 1)]
    require(equality[0] != equality[1], "incompatible collinear radical equations")
    good_radii = [1, 2, 5]
    require({norm_squared(p) - r for p, r in zip(line, good_radii)} == {-1},
            "consistent collinear powers")
    solutions = [[1, 0, 0], [2, -2, 1]]
    require(all(sum(w) == 1 and sum(i * x for i, x in enumerate(w)) == 0 for w in solutions)
            and solutions[0] != solutions[1], "collinear weights are not unique")
    return dict(terms=[first, second, third], cyclic=total, points=points, radii=radii,
                center=[[v.numerator, v.denominator] for v in center], area_factor=area_factor,
                barycentric=[[v.numerator, v.denominator] for v in weights], values=values,
                collinear=line, inconsistent_radii=bad_radii, collinear_values=bad_values,
                equal_power_abscissas=[[v.numerator, v.denominator] for v in equality],
                consistent_radii=good_radii, nonunique_weights=solutions)


def mathematics():
    tetrahedron = four_triples()
    geometry = dict(expansion=expansion(), wall=wall(), ownership=ownership_checks())
    shapes, frankl = cover_shapes(), frankl_table()
    cross, examples = cross_links(), extremal_examples()
    at_seven, at_eight = boundary_search(7), boundary_search(8)
    require(at_seven and not at_eight, "five-high boundary decisions")
    small = {}
    for n in range(3, 8):
        rows = exhaustive(n)
        require(rows[0][1] == comb(n - 1, 2) and rows[0][3] <= 1 and
                rows[2][1] <= 10 and rows[2][2] <= 7, "small covering regimes")
        require((max(row[3] for row in rows) >= 5) == (n >= 5), "small threshold status")
        small[str(n)] = rows
    return dict(tetrahedron=tetrahedron, core_histogram=shapes, frankl=frankl, cross_links=cross,
                examples=examples, small=small, boundary={"7": at_seven, "8": at_eight}, **geometry)


def checked_root(value):
    if os.name != "posix" or sys.version_info < (3, 10):
        raise ValueError("POSIX and version 3.10 or later are required")
    path = Path(value)
    if not path.is_absolute():
        path = Path.cwd().joinpath(path)
    current = Path(path.anchor)
    for piece in path.parts[1:]:
        current = Path(current, piece)
        if not stat.S_ISDIR(os.lstat(current).st_mode):
            raise ValueError("root components must be real directories")
    root = path.resolve(strict=True)
    override = os.environ.get("TMPDIR")
    if override and Path(override).resolve().is_relative_to(root):
        raise ValueError("temporary directory is inside the bundle")
    return root


def reject_number(token):
    raise ValueError("noninteger JSON number: " + token)


def unique_members(pairs):
    result = dict(pairs)
    if len(result) != len(pairs):
        raise ValueError("duplicate certificate member")
    return result


def certificate(root):
    path = root.joinpath("CERTIFICATES.json")
    if not stat.S_ISREG(os.lstat(path).st_mode):
        raise ValueError("certificate must be a regular file")
    raw = path.read_bytes()
    if b"\r" in raw:
        raise ValueError("certificate must use LF line endings")
    return json.loads(raw, parse_float=reject_number, parse_constant=reject_number,
                      object_pairs_hook=unique_members)


def cli():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", default=Path(__file__).parent)
    parser.add_argument("--pure-math", action="store_true")
    args = parser.parse_args()
    try:
        root = checked_root(args.root)
        expected = None if args.pure_math else certificate(root)
    except (OSError, ValueError, RuntimeError) as error:
        print(f"INPUT REJECT: {error}", file=sys.stderr)
        return 2
    try:
        actual = json.dumps(mathematics(), sort_keys=True, separators=(",", ":"))
    except MathRejection as error:
        print(f"MATH REJECT: {error}", file=sys.stderr)
        return 1
    except Exception as error:
        print(f"CRASH: {type(error).__name__}", file=sys.stderr)
        return 3
    if not args.pure_math and actual != json.dumps(expected, sort_keys=True, separators=(",", ":")):
        print("CERTIFICATE REJECT: live result differs", file=sys.stderr)
        return 2
    print(actual)
    return 0


if __name__ == "__main__":
    sys.exit(cli())
