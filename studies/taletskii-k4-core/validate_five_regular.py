"""Cross-check the five-regular certificate with explicit exterior graphs.

Run with Python 3.10+ and the standard library. The primary module supplies
the tables and the values under test. The reference calculation uses sets,
explicit induced degrees and forward differences at integer arguments.
"""

import sys
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations
from math import factorial
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_five_regular as cert


def check(condition, message):
    if not condition:
        raise ValueError(message)


def subsets(vertices):
    for size in range(len(vertices) + 1):
        yield from combinations(vertices, size)


def members(mask, size):
    check(0 <= mask < 2**size, "Mask outside patch")
    return frozenset(i for i in range(size) if mask >> i & 1)


def validated_patches():
    """Check all labeled proper neighborhoods and all three enlargements."""
    pairs = set(combinations(range(5), 2))
    missing = {frozenset(edges) for edges in subsets(pairs) if len(edges) < 10}
    for edges in cert.neighborhoods():
        orbit = {
            frozenset(tuple(sorted((perm[u], perm[v]))) for u, v in edges)
            for perm in permutations(range(5))
        }
        check(orbit <= missing, "Repeated or invalid neighborhood")
        missing -= orbit
        # Signature records the exposed vertices and edges between them.
        expected = {(7, 0), (8, 0), (8, 1)} if len(edges) == 9 else {(6, 0)}
        for adj in cert.patches(edges):
            size = len(adj)
            graph = [members(mask, size) for mask in adj]
            check(graph[5] == frozenset(range(5)), "Incorrect root neighborhood")
            check({e for e in pairs if e[1] in graph[e[0]]} == set(edges),
                  "Incorrect induced neighborhood")
            for v, neighbors in enumerate(graph):
                check(v not in neighbors and len(neighbors) <= 5, "Invalid patch degree")
                check(all(v in graph[u] for u in neighbors), "Asymmetric patch")
            if len(edges) == 9:
                check(all(len(graph[v]) == 5 for v in range(5)), "Incomplete enlargement")
                check(all(graph[v] & graph[5] for v in range(6, size)), "Unused vertex")
            signature = (size, int(size == 8 and 7 in graph[6]))
            check(signature in expected, "Unexpected enlargement")
            expected.remove(signature)
            yield adj, graph
        check(not expected, "Missing enlargement")
    check(not missing, "Uncovered labeled neighborhood")


def colorings(length):
    """Restricted growth strings give each partition one canonical labeling.

    A negative color blocks selection, zero is free and each positive color
    identifies one occupied exterior vertex shared by its class.
    """
    if not length:
        yield ()
        return
    for prefix in colorings(length - 1):
        for color in range(-1, max((0,) + prefix) + 2):
            yield prefix + (color,)


def validated_boundaries(adj, graph):
    size = len(graph)
    boundary = [i for i, neighbors in enumerate(graph) if len(neighbors) < 5]
    supplied = {}
    for blocked, eligible, groups in cert.boundaries(adj):
        parts = tuple(members(mask, size) for mask in groups)
        key = members(blocked, size), frozenset(parts)
        check(all(parts) and len(parts) == len(key[1]), "Invalid exterior class")
        union = frozenset().union(*parts)
        check(sum(map(len, parts)) == len(union), "Overlapping exterior classes")
        check(union == members(eligible, size) and not blocked & eligible, "Invalid eligibility")
        check(key not in supplied, "Duplicate boundary")
        supplied[key] = blocked, eligible, groups

    for colors in colorings(len(boundary)):
        labels = dict(zip(boundary, colors, strict=True))
        blocked = frozenset(v for v, c in labels.items() if c < 0)
        groups = tuple(frozenset(v for v, c in labels.items() if c == i)
                       for i in range(1, max((0,) + colors) + 1))
        key = blocked, frozenset(groups)
        check(key in supplied, f"Missing boundary {colors}")
        yield supplied.pop(key), blocked, groups
    check(not supplied, "Extraneous boundaries")


def materialize(graph, blocked, groups):
    """Realize each blocked site by an exterior neighbor already paired.

    The outside vertices are selected. Their other, unselected neighbors
    cannot affect the rooted terms and need not be represented.
    """
    neighbors = [set(row) for row in graph]

    def append_vertex(adjacent):
        new = len(neighbors)
        neighbors.append(set(adjacent))
        for v in adjacent:
            neighbors[v].add(new)
        return new

    for group in groups:
        append_vertex(group)
    for v in sorted(blocked):
        paired_neighbor = append_vertex([v])
        append_vertex([paired_neighbor])
    return neighbors, set(range(len(graph), len(neighbors)))


def state(v, u, neighbors, chosen):
    selected = neighbors[v] & chosen
    exclusive = selected - neighbors[u] - {u}
    if v not in chosen:
        return int(bool(exclusive))
    if not selected:
        return 2
    return 4 if exclusive else 3


def explicit_terms(graph, blocked, groups):
    neighbors, outside = materialize(graph, blocked, groups)
    terms = Counter()
    for subset in subsets(range(len(graph))):
        chosen = outside.union(subset)
        degrees = [len(neighbors[v] & chosen) for v in chosen]
        if any(d > 1 for d in degrees):
            continue
        power = sum(degrees) // 2 - len(blocked)
        paired = 5 in chosen and bool(neighbors[5] & chosen)
        flow = []
        for u in neighbors[5]:
            a = state(5, u, neighbors, chosen)
            b = state(u, 5, neighbors, chosen)
            if a != b:
                flow.append((len(neighbors[u] & neighbors[5]), a, b))
        terms[power, paired, tuple(sorted(flow))] += 1
    return terms


def interpolate(samples):
    """Expand sum_j Delta^j P(0) times the polynomial binomial(t, j)."""
    result = [0] * len(samples)
    falling = [1]
    for j in range(len(samples)):
        factor, remainder = divmod(samples[0], factorial(j))
        check(remainder == 0, "Nonintegral falling-factorial coefficient")
        for i, coefficient in enumerate(falling):
            result[i] += factor * coefficient
        # Multiply the falling factorial by (t - j).
        falling = [x - j * y for x, y in zip([0] + falling, falling + [0], strict=True)]
        samples = [b - a for a, b in zip(samples, samples[1:])]
    return result


@cache
def coefficients(power, paired, flow):
    """Evaluate the cleared expression directly before interpolation."""
    check(0 <= power <= 5 and (not paired or power), "Unexpected edge count")
    result = []
    for k in range(8):
        quarter = k // 2
        samples = []
        for t in range(8):
            numerator = k + (k + 1) * t
            denominator = 8 * (1 + t)
            q = 4 * numerator - quarter * denominator

            def quadratic(table):
                a, b, c = table[quarter]
                return a * denominator**2 + b * denominator * q + c * q**2

            bound = quadratic(cert.BOUND)
            for common, a, b in flow:
                correction = quadratic(cert.FLOW[common, min(a, b), max(a, b)])
                bound += correction if a < b else -correction
            value = bound * numerator**power * denominator**(5 - power)
            if paired:
                value -= (cert.SCALE // 2) * numerator**(power - 1) * denominator**(8 - power)
            samples.append(value)
        result.extend(interpolate(samples))
    result = tuple(result)
    check(result == cert.contribution(power, paired, flow), "Coefficient mismatch")
    return result


def validate_local_terms():
    patches = cases = completions = 0
    minimum = None
    coefficients.cache_clear()
    for adj, graph in validated_patches():
        patches += 1
        sets = list(cert.induced_sets(adj))
        for boundary, blocked, groups in validated_boundaries(adj, graph):
            cases += 1
            row = explicit_terms(graph, blocked, groups)
            actual = Counter(cert.terms(adj, sets, *boundary))
            check(row and row == actual, f"Term mismatch at {adj}, {boundary}")
            completions += sum(row.values())
            totals = [0] * 64
            for term, multiplicity in row.items():
                for i, value in enumerate(coefficients(*term)):
                    totals[i] += multiplicity * value
            low = min(totals)
            check(low >= 0, f"Negative transformed coefficient at {adj}, {boundary}")
            minimum = low if minimum is None else min(minimum, low)
    check((patches, cases, completions) == (35, 16656, 183705), "Unexpected coverage")
    print(f"Matched {patches} patches, {cases} boundaries, {completions} completions")
    print(f"Interpolated {coefficients.cache_info().currsize} distinct term vectors")
    print(f"Minimum summed transformed coefficient {minimum}")


def validate_integral():
    check(cert.SCALE == 1_000_000 and len(cert.BOUND) == 4, "Unexpected table format")
    # Simpson quadrature is exact on each quadratic quarter.
    integral = Fraction()
    for a, b, c in cert.BOUND:
        midpoint = a + Fraction(b, 2) + Fraction(c, 4)
        integral += (a + 4 * midpoint + (a + b + c)) / (24 * cert.SCALE)
    lower = sum(Fraction(1, 2 * j * 3**j) for j in (1, 3, 5))
    check(integral == Fraction(414689, 2400000) < lower == Fraction(421, 2430),
          "Integrated bound mismatch")
    print(f"Integrated bound {integral} < 421/2430")


def examples():
    yield "K6", [set(range(6)) - {i} for i in range(6)], (22, 7)
    for cycles, counts in [((8,), (45, 17)), ((3, 5), (43, 18)), ((4, 4), (47, 17))]:
        graph = [set(range(8)) - {i} for i in range(8)]
        start = 0
        for size in cycles:
            for i in range(size):
                u, v = start + i, start + (i + 1) % size
                graph[u].remove(v)
                graph[v].remove(u)
            start += size
        yield f"K8 minus cycles {cycles}", graph, counts
    yield "K5,5", [{j for j in range(10) if (i - j) % 2} for i in range(10)], (88, 63)
    for n, counts in [(10, (106, 41)), (12, (318, 77)), (14, (855, 155)), (16, (2133, 337))]:
        steps = (-2, -1, 1, 2, n // 2)
        graph = [{(i + s) % n for s in steps} for i in range(n)]
        yield f"Circulant on {n} vertices", graph, counts


def validate_examples():
    for name, graph, expected in examples():
        n = len(graph)
        vertices = set(range(n))
        for v, row in enumerate(graph):
            check(len(row) == 5 and v not in row and all(v in graph[u] for u in row),
                  f"Invalid graph {name}")
        seen = {0}
        pending = [0]
        while pending:
            new = graph[pending.pop()] - seen
            seen.update(new)
            pending.extend(new)
        check(seen == vertices, f"Disconnected graph {name}")
        independent = dominating = at_zero = at_one = 0
        for subset in subsets(range(n)):
            chosen = set(subset)
            independent += all(not graph[v] & chosen for v in chosen)
            dominating += all(len(graph[v] & chosen) >= 4 for v in vertices - chosen)
            degrees = [len(graph[v] & chosen) for v in chosen]
            if max(degrees, default=0) <= 1:
                at_one += 1
                at_zero += sum(degrees) == 0
        check((dominating, independent) == (at_one, at_zero) == expected, f"Endpoints at {name}")
        gap = 2**n * independent**4 - dominating**4
        check(gap < 0 if n == 6 else gap > 0, f"Strict comparison at {name}")
        print(f"{name}  D4={dominating}  i={independent}")


def validate_rejection():
    """Invalidate the primary cache before and after replacing its bound."""
    original = cert.BOUND
    try:
        cert.BOUND = ((0, 0, 0),) * 4
        cert.contribution.cache_clear()
        try:
            cert.verify()
        except ValueError as exc:
            check(str(exc).startswith("Local inequality failed"), f"Unexpected rejection {exc}")
        else:
            raise ValueError("Accepted zero bound")
    finally:
        cert.BOUND = original
        cert.contribution.cache_clear()
    print("Planted zero bound rejected by the local inequality check")


def main():
    validate_integral()
    validate_local_terms()
    validate_examples()
    validate_rejection()


if __name__ == "__main__":
    main()
