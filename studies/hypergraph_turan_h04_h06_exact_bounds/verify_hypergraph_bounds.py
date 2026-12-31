"""Verify exact algebra, finite witnesses and recursive constructions."""

import argparse
import json
import os
import stat
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, gcd, perm
from pathlib import Path


class MathFailure(Exception):
    pass


def require(condition, reason):
    if not condition:
        raise MathFailure(reason)


def safe_path(raw):
    path = Path(raw)
    if not path.is_absolute():
        path = Path.cwd().joinpath(path)
    cursor = Path(path.anchor)
    for component in ("", *path.parts[1:]):
        cursor = cursor.joinpath(component)
        if stat.S_ISLNK(os.lstat(cursor).st_mode):
            raise ValueError("symlink component")
    return path, path.resolve(strict=True)


def check_temp(root, raw_root):
    for name in ("TMPDIR", "TEMP", "TMP"):
        if name in os.environ:
            raw, real = safe_path(os.environ[name])
            if raw.is_relative_to(raw_root) or raw.is_relative_to(root) or real.is_relative_to(root):
                raise ValueError("temporary path inside root")
            if not real.is_dir():
                raise ValueError("temporary path must be a directory")


def reject_number(token):
    raise ValueError("noninteger JSON number")


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("duplicate JSON key")
        result[key] = value
    return result


def read_certificate(path):
    return json.loads(path.read_bytes().decode("utf-8"), parse_float=reject_number,
                      parse_constant=reject_number, object_pairs_hook=unique_object)


def canonical(value):
    return json.dumps(value, ensure_ascii=True, sort_keys=True, separators=(",", ":"))


TETRAHEDRON_MINUS = ((0, 1, 2), (0, 1, 3), (0, 2, 3))
CYCLE = tuple(tuple(sorted((i, (i + 1) % 5, (i + 2) % 5))) for i in range(5))
WITNESSES = (
    ((0, 1, 2),),
    ((0, 1, 2), (0, 1, 3)),
    ((0, 1, 2), (0, 1, 3), (0, 2, 4), (1, 3, 4), (2, 3, 4)),
    ((0, 1, 2), (0, 1, 3), (0, 2, 4), (0, 3, 5), (0, 4, 5),
     (1, 2, 5), (1, 3, 4), (1, 4, 5), (2, 3, 4), (2, 3, 5)),
)
FLAG_CASES = ((5, 0, 2), (5, 1, 3), (6, 2, 4), (6, 3, 3), (7, 3, 5), (7, 0, 3))
EXAMPLES = ((5, 1, 3, None), (8, 2, 5, None), (9, 1, 3, 1),
            (12, 4, 11, None), (18, 5, 14, None), (22, 4, 11, None),
            (27, 1, 3, 3))


def free_of_three_on_four(n, edges):
    return all(sum(t in edges for t in combinations(four, 3)) <= 2
               for four in combinations(range(n), 4))


def edge_bound(n):
    return n * n * (n - 1) // 18


def check_codegrees(n, edges):
    m = len(edges)
    pairs = tuple(combinations(range(n), 2))
    links = {pair: set() for pair in pairs}
    for a, b, c in edges:
        links[a, b].add(c)
        links[a, c].add(b)
        links[b, c].add(a)
    degrees = [len(links[pair]) for pair in pairs]
    local_sums = []
    for edge in sorted(edges):
        edge_pairs = tuple(combinations(edge, 2))
        for vertex in set(range(n)).difference(edge):
            require(sum(vertex in links[pair] for pair in edge_pairs) <= 1, "outside vertex")
        local_sums.append(sum(len(links[pair]) for pair in edge_pairs))
    require(all(value <= n for value in local_sums), "local bound")
    squares = sum(d * d for d in degrees)
    require(sum(degrees) == 3 * m, "pair incidences")
    require(squares == sum(local_sums) <= n * m, "edge incidences")
    differences = sum((a - b) ** 2 for a, b in combinations(degrees, 2))
    require(len(pairs) * squares - sum(degrees) ** 2 == differences >= 0, "Cauchy-Schwarz")
    require(9 * m * m <= comb(n, 2) * n * m and m <= edge_bound(n), "quadratic bound")
    return [n, sorted(edges), squares, differences]


def finite_checks():
    triples = tuple(combinations(range(4), 3))
    patterns = []
    for mask in range(1 << len(triples)):
        edges = {t for i, t in enumerate(triples) if mask & (1 << i)}
        expected = len(edges) < 3
        require(free_of_three_on_four(4, edges) == expected, "four-set detector")
        if expected:
            check_codegrees(4, edges)
            patterns.append(mask)
    witnesses = []
    for n, listed in enumerate(WITNESSES, 3):
        edges = set(listed)
        require(free_of_three_on_four(n, edges), "finite witness")
        require(len(edges) == edge_bound(n), "finite sharpness")
        witnesses.append(check_codegrees(n, edges))
    # Check floor tightness as an integer equivalence for the displayed formula.
    for n in range(3, 65):
        m = edge_bound(n)
        require(18 * m <= n * n * (n - 1) < 18 * (m + 1), "floor formula")
    return patterns, witnesses


def flag_checks():
    rows = []
    for n, k, m in FLAG_CASES:
        count = 0
        for roots in permutations(range(n), k):
            remaining = set(range(n)).difference(roots)
            for first in combinations(sorted(remaining), m - k):
                count += sum(1 for _ in combinations(sorted(remaining.difference(first)), m - k))
        denominator = perm(n, k) * comb(n - k, m - k) * comb(n - m, m - k)
        require(count == denominator, "flag denominator")
        rows.append([n, k, m, count])

    # An unlabelled pair of three-vertex flags in a six-vertex host.
    host = set(WITNESSES[-1])
    trials = list(combinations(range(6), 3))
    cells = [[0, 0], [0, 0]]
    for first, second in product(trials, repeat=2):
        if set(first).isdisjoint(second):
            cells[int(first in host)][int(second in host)] += 1
    require(sum(map(sum, cells)) == comb(6, 3), "flag partition")
    q = Fraction(cells[0][0] + cells[1][1] - cells[0][1] - cells[1][0], comb(6, 3))
    require(q == -1, "flag cell convention")
    density = Fraction(len(host), comb(6, 3))
    slack = 1 - density - q
    require(slack == Fraction(3, 2), "maximization sign")
    return rows, [cells, str(q), str(slack)]


def multiply(left, right):
    a, b = left
    c, d = right
    return a * c + 3 * b * d, a * d + b * c


def polynomial_product(left, right):
    terms = [[0, 0] for _ in range(len(left) + len(right) - 1)]
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            p, q = multiply(a, b)
            terms[i + j][0] += p
            terms[i + j][1] += q
    return [tuple(term) for term in terms]


def square_completion():
    lhs = polynomial_product([(-3, 2)], [(1, 0)] * 3)
    lhs[1] = (lhs[1][0] - 3, lhs[1][1])
    lhs[2] = (lhs[2][0] + 3, lhs[2][1])
    shift = [(Fraction(1, 2), Fraction(-1, 2)), (1, 0)]
    rhs = polynomial_product([(0, 2)], polynomial_product(shift, shift))
    require(lhs == rhs, "square completion")
    return [[str(p), str(q)] for p, q in rhs]


def mixed_assignments():
    profiles = []
    for bits in product((0, 1), repeat=5):
        if sum(bits) in (0, 5):
            continue
        counts = [sum(bits[v] for v in edge) for edge in CYCLE]
        require(sum(counts) == 3 * sum(bits), "cycle incidence")
        require(any(value not in (1, 3) for value in counts), "crossing cycle")
        profiles.append(counts)
    require(len(profiles) == 30, "mixed coverage")
    return len(profiles)


def layers(n, numerator, denominator, depth=None):
    while n >= 3 and (depth is None or depth > 0):
        tail = n * numerator // denominator
        yield n - tail, tail
        n = tail
        if depth is not None:
            depth -= 1


def explicit_edges(n, numerator, denominator, depth):
    start = 0
    edges = set()
    for a, b in layers(n, numerator, denominator, depth):
        end = start + a
        for u, v in combinations(range(start, end), 2):
            edges.update((u, v, w) for w in range(end, end + b))
        start = end
    return edges


def contains_cycle(n, edges):
    links = {pair: set() for pair in combinations(range(n), 2)}
    for edge in edges:
        for a, b in combinations(edge, 2):
            links[a, b].update(set(edge).difference((a, b)))
    for a in range(n):
        for b, c in permutations(range(a + 1, n), 2):
            if c not in links[a, b]:
                continue
            for d in links[tuple(sorted((b, c)))].difference((a, b, c)):
                if d <= a:
                    continue
                for e in (links[tuple(sorted((c, d)))] & links[a, b]).difference((a, b, c, d)):
                    if e > a and e in links[a, d]:
                        return True
    return False


def graph_examples():
    cycle = set(CYCLE)
    for labels in permutations(range(5)):
        relabelled = {tuple(sorted(labels[v] for v in edge)) for edge in cycle}
        require(contains_cycle(5, relabelled), "cycle positive control")
    require(contains_cycle(5, cycle | {(0, 1, 3)}), "non-induced cycle")
    for edge in cycle:
        require(not contains_cycle(5, cycle - {edge}), "cycle deletion control")
    rows = []
    for n, p, q, depth in EXAMPLES:
        edges = explicit_edges(n, p, q, depth)
        require(not contains_cycle(n, edges), "recursive freeness")
        parts = list(layers(n, p, q, depth))
        require(len(edges) == sum(comb(a, 2) * b for a, b in parts), "explicit edge count")
        require(all(b * q <= (a + b) * p < (b + 1) * q for a, b in parts),
                "finite partition rounding")
        rows.append([n, p, q, depth, parts, len(edges), str(Fraction(len(edges), comb(n, 3)))])
    return rows


def model_density(p, q):
    return Fraction(3 * p * (q - p), q * q + p * q + p * p)


def below_optimum(value):
    return value + 3 > 0 and (value + 3) ** 2 < 12


def lower_convergents():
    p, q = 5, 3
    for _ in range(12):
        yield p, q
        p, q = 2 * p + 3 * q, p + 2 * q


def convergence():
    rows = []
    previous_ideal = previous_finite = Fraction(0)
    previous_p, previous_q = 1, 1
    for k, (p, q) in enumerate(lower_convergents(), 1):
        require(p * p - 3 * q * q == -2 and gcd(p, q) == 1, "Pell equation")
        require(p * previous_q > previous_p * q and q > previous_q, "convergent order")
        previous_p, previous_q = p, q
        num, den = p - q, 2 * q
        y = Fraction(num, den)
        require(0 < y < 1 and (1 + 2 * y) ** 2 < 3, "lower recursive weight")
        ideal = model_density(num, den)
        require(ideal * (1 - y ** 3) == 3 * y * (1 - y) ** 2, "density equation")
        require(previous_ideal < ideal and below_optimum(ideal), "ideal convergence")
        epsilon = min(Fraction(1, 10 ** k), (ideal - previous_ideal) * Fraction(1, 2))
        depth = 1
        while y ** (3 * depth) >= epsilon * Fraction(1, 2):
            depth += 1
        num, den = y.numerator, y.denominator
        mesh = den ** depth
        for n in range(mesh, 3 * epsilon.denominator // epsilon.numerator + 2 * mesh, mesh):
            parts = list(layers(n, num, den, depth))
            require(len(parts) == depth and all(b * den == (a + b) * num for a, b in parts),
                    "integer partitions")
            edge_count = sum(comb(a, 2) * b for a, b in parts)
            finite = Fraction(6 * edge_count, n ** 3)
            if ideal - finite < epsilon:
                break
        require(previous_finite < finite < ideal and ideal - finite < epsilon,
                "finite convergence")
        if k == 1:
            require((n, num, den, depth) in EXAMPLES, "first convergent enumeration")
        require(finite <= Fraction(edge_count, comb(n, 3)), "density normalization")
        rows.append([p, q, str(y), str(ideal), depth, n, parts, edge_count, str(finite)])
        previous_ideal, previous_finite = ideal, finite
    target = Fraction(4641016, 10000000)
    tolerance = Fraction(1, 10 ** 12)
    require(target < previous_finite and below_optimum(previous_finite), "rational lower bound")
    require((previous_finite + tolerance + 3) ** 2 > 12, "strict gap")
    return rows, [str(target), str(tolerance)]


def mathematics():
    # Rational flag bound recorded in the certificate, lying just above 1/3.
    prior_flag_bound = Fraction(1666666677, 5000000000)
    gap = prior_flag_bound - Fraction(1, 3)
    require(gap == Fraction(31, 15000000000) > Fraction(1, 1500000000), "flag comparison")
    patterns, witnesses = finite_checks()
    flags, matrix = flag_checks()
    reference_y = Fraction(151316, 413403)
    reference = model_density(reference_y.numerator, reference_y.denominator)
    require(reference == Fraction(118973869476, 256353060613) and below_optimum(reference),
            "reference density")
    convergents, target = convergence()
    return {
        "schema": 1,
        "forbidden": [TETRAHEDRON_MINUS, CYCLE],
        "local_patterns": patterns,
        "witnesses": witnesses,
        "edge_bound": [[n, edge_bound(n)] for n in range(3, 65)],
        "flag_gap": [str(prior_flag_bound), str(gap)],
        "flag_samples": [flags, matrix],
        "square_coefficients": square_completion(),
        "mixed_assignments": mixed_assignments(),
        "recursive_examples": graph_examples(),
        "convergents": convergents,
        "target": target,
        "reference_weight": [str(reference_y), str(reference)],
    }


def certificate_reason(data, expected):
    if type(data) is not dict or set(data) != set(expected):
        return "fields"
    for field, value in expected.items():
        if canonical(data[field]) != canonical(value):
            return field
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--pure-math", action="store_true")
    mode.add_argument("--emit", action="store_true")
    mode.add_argument("--certificate", type=Path)
    args = parser.parse_args()
    try:
        raw_script, _ = safe_path(__file__)
        raw_root, root = safe_path(args.root if args.root is not None else raw_script.parent)
        if not root.is_dir():
            raise ValueError("root must be a directory")
        check_temp(root, raw_root)
        cert = None
        if not (args.pure_math or args.emit):
            _, cert = safe_path(args.certificate or root.joinpath("CERTIFICATES.json"))
            if not cert.is_file():
                raise ValueError("certificate must be a regular file")
    except (OSError, ValueError) as error:
        print("GUARD-REJECT", type(error).__name__, error if type(error) is ValueError else "path")
        return 4
    try:
        result = mathematics()
    except MathFailure as error:
        print("MATH-REJECT", error)
        return 2
    if args.emit:
        print(json.dumps(result, sort_keys=True, indent=2))
    elif cert is not None:
        try:
            data = read_certificate(cert)
        except ValueError:
            print("CERTIFICATE-REJECT encoding")
            return 3
        reason = certificate_reason(data, result)
        if reason is not None:
            print("CERTIFICATE-REJECT", reason)
            return 3
        print("CERTIFICATE-PASS primary")
    else:
        print("MATH-PASS primary")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
