"""Independent verification using graph search, determinants, and polarization."""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
import json
from math import prod
import os
from pathlib import Path
import stat
import sys


class FalseClaim(Exception):
    pass


def check(test, explanation):
    if not test:
        raise FalseClaim(explanation)


def subsets(vertices, k):
    return tuple(map(frozenset, combinations(vertices, k)))


def hits(candidate, edges):
    return not any(candidate.isdisjoint(edge) for edge in edges)


def covering(family, vertices):
    for size in range(1, 4):
        if any(hits(cover, family) for cover in subsets(vertices, size)):
            return size
    return 0


def tetrahedral_obstruction():
    vertices = frozenset(range(4))
    triples = [vertices - {i} for i in reversed(range(4))]
    check(len(set(triples)) == 4 and all(len(t) == 3 for t in triples), "tetrahedral triples")
    check(set.intersection(*(set(t) for t in triples)) == set(), "total intersection")
    check(all(set.intersection(*(set(t) for t in family))
              for family in combinations(triples, 3)), "three-way intersection")
    check(covering(triples, vertices) == 2 and all(hits(p, triples) for p in subsets(vertices, 2)),
          "all tetrahedral pair covers")
    return [sorted(t) for t in triples]


def core_catalogue():
    vertices = range(8)
    base = frozenset((0, 1, 2))
    triples = subsets(vertices, 3)
    pairs = subsets(vertices, 2)
    catalogue = Counter()
    others = [t for t in triples if t != base and not t.isdisjoint(base)]
    for first, second in combinations(others, 2):
        if first.isdisjoint(second) or first & second & base:
            continue
        core = (base, first, second)
        overlap_sum = sum(len(a & b) for a, b in combinations(core, 2))
        covers = tuple(p for p in pairs if hits(p, core))
        check(len(base | first | second) == 9 - overlap_sum and overlap_sum in (3, 4),
              "overlap count")
        check(len(covers) == overlap_sum + 3, "six and seven covers")
        if len(covers) == 7:
            check(tuple(t for t in triples if hits(t, covers)) == tuple(sorted(core, key=sorted)),
                  "seven-cover hitting triples")
            degrees = Counter(v for edge in core + covers for v in edge)
            check(sorted(degrees.values()) == [3, 5, 5, 5, 5], "degree-seven incidence profile")
        catalogue[len(covers)] += 1
    check(len(catalogue) == 2, "both shapes represented")
    return [catalogue[k] for k in (6, 7)]


def link_size_certification():
    complete = subsets(range(4), 2)
    with_leaves = subsets(range(3), 2) + tuple(frozenset((i, i + 3)) for i in range(3))
    bipartite = tuple(frozenset(e) for e in product(range(2), range(2, 5))) + (frozenset((2, 3)),)
    result = []
    for label, (n, graph) in enumerate(((4, complete), (6, with_leaves), (5, bipartite))):
        ground = frozenset(range(n))
        for d in range(5, len(graph) + 1):
            histogram = Counter()
            for omitted in combinations(graph, len(graph) - d):
                link = set(graph).difference(omitted)

                def independent(size):
                    return [u for u in subsets(ground, size) if not any(e <= u for e in link)]

                two_complements = independent(n - 2)
                bare = sum(not any(v <= u for u in two_complements)
                           for v in independent(n - 3))
                check(not independent(n - 1) and d + 3 * len(two_complements) + bare <= 10,
                      "link cover capacity")
                histogram[len(two_complements), bare] += 1
            for (pairs, bare), frequency in sorted(histogram.items()):
                result.append([label, d, pairs, bare, frequency])
    family_cap = max(d + 3 * pairs + bare for _, d, pairs, bare, _ in result)
    degree_cap = max(d for _, d, _, _, _ in result)
    check(family_cap == 10 and 5 * degree_cap > 3 * family_cap, "incidence boundary")
    return result


def opposite_pairs():
    summaries = []
    for m in range(2, 7):
        edges = subsets(range(m), 2)
        hit = {e: tuple(f for f in edges if not f.isdisjoint(e)) for e in edges}
        count = best_size = best_high = 0

        def grow(start, left, right):
            nonlocal count, best_size, best_high
            for j in range(start, len(edges)):
                edge = edges[j]
                new_right = tuple(f for f in right if f in hit[edge])
                if not new_right:
                    continue
                new_left = left + (edge,)
                size = len(new_left) + len(new_right)
                check(size <= (m * (m - 1) if m <= 3 else 2 * (m - 1)), "pair-family capacity")
                high = sum(sum(v in e for e in new_left + new_right) >= m for v in range(m))
                if m >= 6:
                    check(high < 3, "outside high points")
                count += 1
                best_size, best_high = max(best_size, size), max(best_high, high)
                grow(j + 1, new_left, new_right)

        grow(0, (), edges)
        summaries.append([m, count, best_size, best_high])
    sharp_cap = 2
    check(summaries[-1][3] == sharp_cap and sharp_cap < 3, "sharp outside cap")
    for m in range(6, 65):
        check(2 + 2 < m and all(a + b < m or a > 2 or b > 2
                                for a, b in product(range(m), repeat=2)),
              "opposite-edge forcing threshold")
    return summaries


def anchored_counts(n):
    vertices = range(n)
    triples, pairs = subsets(vertices, 3), subsets(vertices, 2)
    frequency = [Counter() for _ in range(3)]
    table = [[0, 0, 0, 0] for _ in range(3)]
    stars = [sum(1 << j for j, e in enumerate(triples) if v in e) for v in vertices]
    allowed = [sum(1 << j for j, p in enumerate(pairs) if not p.isdisjoint(e)) for e in triples]
    right = [sum(1 << j for j, f in enumerate(triples) if j > i and not f.isdisjoint(e))
             for i, e in enumerate(triples)]

    def grow(chosen, size, common, pair_covers, eligible):
        tau = 1 if common else 2 if pair_covers else 3
        frequency[tau - 1][size] += 1
        ds = [(star & chosen).bit_count() for star in stars]
        row = table[tau - 1]
        row[1:] = [max(row[1], size), max(row[2], max(ds)),
                   max(row[3], sum(d > n - 2 for d in ds))]
        while eligible:
            item = eligible & -eligible
            eligible -= item
            i = item.bit_length() - 1
            grow(chosen | item, size + 1, common.intersection(triples[i]),
                 pair_covers & allowed[i], eligible & right[i])

    grow(1, 1, triples[0], allowed[0], right[0])
    for row, histogram in zip(table, frequency):
        for family_size, anchored in histogram.items():
            count, remainder = divmod(anchored * len(triples), family_size)
            check(remainder == 0, "double count of marked edges")
            row[0] += count
    check(table[0][1] == (n - 1) * (n - 2) // 2 and table[0][3] < 2 and
          table[2][1] <= 10 and table[2][2] <= 7, "covering strata")
    check((max(row[3] for row in table) > 4) == (n in (5, 6, 7)), "small-n boundary")
    return table


def maximal_search(n):
    triples = subsets(range(n), 3)
    neighbors = [sum(1 << j for j, f in enumerate(triples) if j != i and f & e)
                 for i, e in enumerate(triples)]
    stars = [sum(1 << j for j, t in enumerate(triples) if i in t) for i in range(5)]

    def indices(mask):
        while mask:
            bit = mask & -mask
            yield bit.bit_length() - 1
            mask -= bit

    def find(chosen, possible, done):
        if not possible and not done:
            return all((chosen & s).bit_count() > n - 2 for s in stars)
        pivot = max(indices(possible | done), key=lambda j: (neighbors[j] & possible).bit_count())
        for j in indices(possible & ~neighbors[pivot]):
            bit = 1 << j
            if find(chosen | bit, possible & neighbors[j], done & neighbors[j]):
                return True
            possible ^= bit
            done |= bit
        return False

    return find(0, (1 << len(triples)) - 1, 0)


def constructions():
    output = []
    for n in (6, 7, 8, 9, 12):
        vertices = range(n)
        triples = subsets(vertices, 3)
        fixed = frozenset((1, 2, 3))
        star = [t for t in triples if 0 in t]
        hilton_milner = [t for t in star if not t.isdisjoint(fixed)] + [fixed]
        base = list(map(frozenset, ((0, 1, 2), (0, 1, 3), (2, 3, 4))))
        ten = base + [p | {5} for p in subsets(range(5), 2) if hits(p, base)]
        rows = []
        for minimum, family in enumerate((star, hilton_milner, ten), 1):
            check(covering(family, vertices) == minimum and
                  not any(a.isdisjoint(b) for a, b in combinations(family, 2)), "witness cover numbers")
            degrees = [sum(i in e for e in family) for i in vertices]
            rows.append([len(family), max(degrees), sum(d >= n - 1 for d in degrees)])
        check(rows[0][0] == (n - 1) * (n - 2) // 2 and rows[0][2] == 1 and
              rows[1][0] == 3 * n - 8 and rows[1][2] == 4 and rows[2][:2] == [10, 7],
              "sharp examples")
        output.append([n, rows])
    return output


def det(matrix):
    size = len(matrix)
    value = 0
    for axes in permutations(range(size)):
        inversions = sum(axes[i] > axes[j] for i, j in combinations(range(size), 2))
        value += (-1 if inversions % 2 else 1) * prod(matrix[i][j] for i, j in enumerate(axes))
    return value


def minor_rank(matrix):
    for k in range(min(len(matrix), len(matrix[0])), 0, -1):
        for rows in combinations(matrix, k):
            for columns in combinations(range(len(matrix[0])), k):
                if det([[r[j] for j in columns] for r in rows]):
                    return k
    return 0


def square_distance(a, b):
    return sum(x ** 2 + y ** 2 - 2 * x * y for x, y in zip(a, b))


def geometry_expansion():
    p = [[k, 0, 0] for k in range(5)]
    q = [[0, 0, 0], [4, 0, 0], [0, 4, 0], [0, 0, 4], [4, 4, 4]]
    rows = []
    for i in range(4):
        for j in range(i + 1, 5):
            old = square_distance(p[i], p[j])
            new = square_distance(q[i], q[j])
            check(new - old >= 1, "positive distance changes")
            rows.append([i, j, old, new, new - old])
    joint = [a + b for a, b in zip(p[1:], q[1:])]
    ranks = [minor_rank(rows) for rows in (p[1:], q[1:], joint)]
    cert_minors = [p[1][0], det(q[1:4]), det([[r[0]] + r[3:] for r in joint])]
    residual = [[q[i][j] - i * q[1][j] + (i - 1) * q[0][j] for j in range(3)]
                for i in range(2, 5)]
    signed = det(residual)
    minimum = ranks[-1] - ranks[0]
    check(ranks == [1, 3, 4] and cert_minors == [1, 64, 128] and signed == 128,
          "joint and vertical rank")
    check(ranks[-1] <= len(p[0]) + 2 and minimum >= 3, "failure of the affine converse")
    return dict(initial=p, final=q, distances=rows, ranks=ranks, minors=cert_minors,
                residuals=residual, residual_determinant=signed, minimum_residual_dimension=minimum)


def geometry_wall():
    d, lifted = 3, 7
    radius = 2
    zero = [0] * lifted
    basis = [[int(i == j) for j in range(lifted)] for i in range(lifted)]
    minus, plus = [-x for x in basis[0]], basis[0]

    def difference(v):
        return (square_distance(v, minus) - radius) - (square_distance(v, plus) - radius)

    offset = difference(zero)
    normal = [difference(v) - offset for v in basis]
    free = normal.count(0)
    projected = lifted - free - 1
    disk = radius - square_distance(zero, plus)
    coeff = [1]
    for _ in range(free // 2):
        coeff = [disk * a + b for a, b in zip(coeff + [0], [0] + coeff)]
    check(lifted == d + 4 and offset == 0 and normal == [4] + [0] * 6 and
          free == 6 and projected == 0, "wall support and projected dimension")
    points_in_projection = [zero[:projected]]
    atoms = [sum(sum(x * x for x in row) == t for row in points_in_projection)
             for t in (-1, 0, 1)]
    factor = Fraction(prod(2 for _ in range(free // 2)), prod(range(2, free + 1, 2)))
    check(disk == 1 and coeff == [1, 3, 3, 1] and atoms == [0, 1, 0] and
          factor == Fraction(1, 6), "wall coefficient and singular mass")
    return dict(d=d, dimension=lifted, centers=[minus, plus], radius_squared=radius, normal=normal,
                constant=offset, disk_radius_squared=disk, projected=projected, free=free,
                coefficients=coeff, masses=atoms, omega_factor=[factor.numerator, factor.denominator])


def phi(a, b, c, x, y, z):
    return a * (2 * z - 2 * x - 2 * b) + (a + x - y) * (a + b - c)


def polarization(order):
    names = "abcxyz"
    unit = {v: [int(i == v) for i in names] for v in names}

    def value(inputs):
        return phi(*(inputs[i] for i in order))

    coefficients = {}
    for v in names:
        coefficients[v + v] = value(unit[v])
    for u, v in combinations(names, 2):
        mixed = [x + y for x, y in zip(unit[u], unit[v])]
        coefficients[u + v] = value(mixed) - coefficients[u + u] - coefficients[v + v]
    return {key: c for key, c in coefficients.items() if c}


def power_tests(points, radii):
    result = []
    for i, j, k in ((0, 1, 2), (1, 2, 0), (2, 0, 1)):
        a, b, c = (square_distance(points[u], points[v]) for u, v in ((i, j), (i, k), (j, k)))
        x, y, z = radii[i], radii[j], radii[k]
        foot = [Fraction((a - x + y) * p + (a + x - y) * q, 2 * a)
                for p, q in zip(points[i], points[j])]
        first, second, third = [square_distance(foot, points[t]) - radii[t] for t in (i, j, k)]
        ownership = phi(a, b, c, x, y, z)
        check(first == second and ownership == 2 * a * (first - third), "ownership and power")
        result.append(ownership)
    return result


def weights(points, center):
    coefficients = [[1, 1, 1], [p[0] for p in points], [p[1] for p in points]]
    denominator = det(coefficients)
    if not denominator:
        return None
    rhs = [1] + center
    return [Fraction(det([[rhs[i] if j == k else x for j, x in enumerate(row)]
                         for i, row in enumerate(coefficients)]), denominator) for k in range(3)]


def geometry_ownership():
    terms = [polarization(order) for order in ((0, 1, 2, 3, 4, 5), (2, 0, 1, 4, 5, 3),
                                               (1, 2, 0, 5, 3, 4))]
    summed = {k: sum(t.get(k, 0) for t in terms) for k in set().union(*terms)}
    cyclic = {k: v for k, v in summed.items() if v}
    expected = {u + v: 1 if u == v else -2 for u, v in
                (("a", "a"), ("a", "b"), ("a", "c"), ("b", "b"), ("b", "c"), ("c", "c"))}
    check(cyclic == expected and terms[0] == polarization((0, 2, 1, 4, 3, 5)),
          "polarized cyclic coefficients and swap")
    points, radii = [[0, 0], [2, 0], [0, 2]], [1, 1, 7]
    center = [Fraction(1), Fraction(-1, 2)]
    bary = weights(points, center)
    factor = 4 * det([[1] + p for p in points]) ** 2
    values = power_tests(points, radii)
    check(bary is not None and factor == 64 and
          len({square_distance(center, p) - r for p, r in zip(points, radii)}) == 1 and
          values == [16, -48, -32] and
          all(v + factor * bary[k] == 0 for v, k in zip(values, (2, 0, 1))), "nonzero area and sign")
    line = [[0, 0], [1, 0], [2, 0]]
    radius = [1, 1, 1]
    collinear_values = power_tests(line, radius)
    abscissas = [Fraction(line[j][0] ** 2 - line[0][0] ** 2, 2 * (line[j][0] - line[0][0]))
                 for j in (1, 2)]
    check(weights(line, [0, 0]) is None and len(set(abscissas)) == 2 and
          collinear_values == [-4, -4, 8] and sum(collinear_values) == 0, "collinear obstruction")
    consistent = [1, 2, 5]
    solutions = [[1, 0, 0], [2, -2, 1]]
    check(len({square_distance(line[0], p) - r for p, r in zip(line, consistent)}) == 1 and
          solutions[0] != solutions[1] and all(sum(w) == 1 and
          [sum(x * p[i] for x, p in zip(w, line)) for i in range(2)] == line[0] for w in solutions),
          "two collinear representations")
    return dict(terms=terms, cyclic=cyclic, points=points, radii=radii,
                center=[[v.numerator, v.denominator] for v in center], area_factor=factor,
                barycentric=[[v.numerator, v.denominator] for v in bary], values=values,
                collinear=line, inconsistent_radii=radius, collinear_values=collinear_values,
                equal_power_abscissas=[[v.numerator, v.denominator] for v in abscissas],
                consistent_radii=consistent, nonunique_weights=solutions)


def rederive():
    tetrahedron = tetrahedral_obstruction()
    expansion, wall, ownership = geometry_expansion(), geometry_wall(), geometry_ownership()
    shapes, capacity = core_catalogue(), link_size_certification()
    cross, examples = opposite_pairs(), constructions()
    at_seven, at_eight = maximal_search(7), maximal_search(8)
    check(at_seven and not at_eight, "maximal clique threshold")
    small = {str(n): anchored_counts(n) for n in range(3, 8)}
    return dict(tetrahedron=tetrahedron, core_histogram=shapes, frankl=capacity,
                cross_links=cross, examples=examples, small=small,
                boundary={"7": at_seven, "8": at_eight},
                expansion=expansion, wall=wall, ownership=ownership)


def real_directory(root_name):
    if sys.version_info < (3, 10) or os.name != "posix":
        raise ValueError("POSIX and version 3.10 or later are required")
    location = Path(root_name)
    if not location.is_absolute():
        location = Path.cwd().joinpath(location)
    prefix = Path(location.anchor)
    for component in location.parts[1:]:
        prefix = prefix.joinpath(component)
        mode = os.lstat(prefix).st_mode
        if stat.S_ISLNK(mode) or not stat.S_ISDIR(mode):
            raise ValueError("root components must be real directories")
    location = location.resolve(strict=True)
    candidate = os.environ.get("TMPDIR")
    if candidate and Path(candidate).resolve().is_relative_to(location):
        raise ValueError("temporary directory is inside the bundle")
    return location


def integer_json_only(token):
    raise ValueError("noninteger JSON number: " + token)


def no_duplicate_keys(items):
    seen = {}
    for key, value in items:
        if key in seen:
            raise ValueError("duplicate certificate member")
        seen[key] = value
    return seen


def read_claims(location):
    path = location.joinpath("CERTIFICATES.json")
    if not stat.S_ISREG(os.lstat(path).st_mode):
        raise ValueError("certificate must be a regular file")
    content = path.read_bytes()
    if b"\r" in content:
        raise ValueError("certificate must use LF line endings")
    return json.loads(content, parse_float=integer_json_only, parse_constant=integer_json_only,
                      object_pairs_hook=no_duplicate_keys)


def main():
    command = argparse.ArgumentParser(description=__doc__)
    command.add_argument("--root", default=Path(__file__).parent)
    command.add_argument("--pure-math", action="store_true")
    options = command.parse_args()
    try:
        directory = real_directory(options.root)
        claims = None if options.pure_math else read_claims(directory)
    except (ValueError, OSError, RuntimeError) as error:
        print(f"INPUT REJECT: {error}", file=sys.stderr)
        return 2
    try:
        verified = json.dumps(rederive(), separators=(",", ":"), sort_keys=True)
    except FalseClaim as error:
        print(f"MATH REJECT: {error}", file=sys.stderr)
        return 1
    except Exception as error:
        print(f"CRASH: {type(error).__name__}", file=sys.stderr)
        return 3
    if not options.pure_math and json.dumps(claims, separators=(",", ":"), sort_keys=True) != verified:
        print("CERTIFICATE REJECT: live result differs", file=sys.stderr)
        return 2
    print(verified)
    return 0


if __name__ == "__main__":
    sys.exit(main())
