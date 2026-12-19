"""An exact shared-slot example for equation (3) of profiles.md."""

from collections import Counter
from itertools import combinations_with_replacement, product
from math import prod


def make_certificate():
    """Build the points by rows and count unordered pairs directly."""
    p, g, q = 37, 4, 3
    moduli = (p, p + 2, p + 4)
    period = prod(moduli)
    scales = [period // m for m in moduli]
    if g * q**2 > p or g * (q + 1)**2 <= p:
        raise ValueError("Slot capacity mismatch")
    # One bucket. Each edge has a different mark at either end.
    edges = [(i, 18 - i, slot) for i, slot in enumerate((0, 1, 1, 2, 2, 2))]
    edges += [(7, 12, 1), (8, 11, 3)]
    points = set()
    per_slot = {(s, ell): [] for s in (18, 19) for ell in range(g)}
    for left, right, ell in edges:
        ends = ([], [])
        for r, t in product(range(q), range(2, p - 2)):
            u = ell * q**2 + q * r
            rows = ((r, t, -r), (u, 0, t - u))
            for side, mark in enumerate((left, right)):
                pos = sum(v * w for v, w in zip(rows[side], scales))
                if not 0 <= pos < period:
                    raise ValueError("Point left its marked interval")
                value = mark * period + pos
                ends[side].append((value, t))
                points.add(value + 1)
        sums = set()
        for (a, t), (b, _) in product(*ends):
            if ((a + b) * p - t * period) // (period * p) != left + right:
                raise ValueError("Incorrect carry")
            sums.add(a + b)
        if len(sums) != (q * (p - 4))**2:
            raise ValueError("Collision within one edge")
        per_slot[left + right, ell].append(sums)

    if len(points) != 2 * len(edges) * q * (p - 4):
        raise ValueError("Duplicated points")
    capacity = q**2 * p * (period // (moduli[0] * moduli[1]))
    slots, graph_counts = [], Counter()
    for (s, ell), family in per_slot.items():
        union = set().union(*family)
        overlap = set.intersection(*family) if family else set()
        if len(union) > capacity or not union.isdisjoint(graph_counts.keys()):
            raise ValueError("Invalid slot support")
        for image in family:
            graph_counts.update(image)
        slots.append([s, ell, len(family), capacity, len(union), len(overlap)])

    full_counts = Counter(a + b for a, b in combinations_with_replacement(points, 2))

    def statistics(counts):
        return dict(occupied=len(counts), defect=sum(counts.values()) - len(counts),
                    classes=[list(row) for row in sorted(Counter(counts.values()).items())])

    return dict(moduli=list(moduli), points=len(points), slots=slots,
                graph=statistics(graph_counts), full=statistics(full_counts))


def verify(certificate):
    """Compare every scalar and require exactly the expected keys and types."""
    def compare(got, expected):
        if type(got) is not type(expected):
            raise ValueError("Wrong profile type")
        if isinstance(expected, dict):
            if got.keys() != expected.keys():
                raise ValueError("Wrong profile fields")
            return sum(compare(got[k], v) for k, v in expected.items())
        if isinstance(expected, list):
            if len(got) != len(expected):
                raise ValueError("Wrong profile length")
            return sum(compare(x, y) for x, y in zip(got, expected))
        if got != expected:
            raise ValueError("Incorrect profile value")
        return 1

    return compare(certificate, make_certificate())


def crosscheck(certificate):
    """Independently scan CRT classes, then square the point polynomial in factors."""
    import json

    period = 37 * 39 * 41
    a = pow(39 * 41, -1, 37)
    b = pow(37 * 41, -1, 39)
    d = pow(37 * 39, -1, 41)
    # A fixed sum s admits only floors s and s+1. Read all three residues.
    capacity, occupied = Counter(), Counter()
    for value in range(18 * period, 21 * period):
        label, position = value * a % 37, value * b % 39
        if label >= 36 or position >= 37:
            continue
        s = (37 * value - position * period) // (37 * period)
        if s not in (18, 19):
            continue
        key = s, label // 9
        capacity[key] += 1
        other = (value * d + label) % 41
        if 2 <= position <= 34 and 2 <= other <= 34:
            occupied[key] += 1

    rows, graph = [], Counter()
    for s, groups in ((18, (1, 2, 3, 0)), (19, (0, 1, 0, 1))):
        for slot, j in enumerate(groups):
            # Every edge here has the same image given the same sum and slot.
            size = occupied[s, slot] if j else 0
            rows.append([s, slot, j, capacity[s, slot], size, size])
            if j:
                graph[j] += size

    # The point polynomial factors as two offset polynomials times two
    # geometric series. Compute ordered sums, add the diagonal, then halve.
    shift = (39 * 41) - (37 * 39)
    left = [period * i + shift * r + 1
            for i in (0, 1, 2, 3, 4, 5, 7, 8) for r in range(3)]
    right = [period * i + shift * (9 * ell + 3 * r) + 1
             for i, ell in ((18, 0), (17, 1), (16, 1), (15, 2),
                            (14, 2), (13, 2), (12, 1), (11, 3)) for r in range(3)]
    parts = [(left, 37 * 41), (right, 37 * 39)]
    double = Counter()
    for base, stride in parts:
        for base2, stride2 in parts:
            starts = Counter(x + y for x in base for y in base2)
            shifts = Counter(i * stride + j * stride2
                             for i in range(2, 35) for j in range(2, 35))
            for x, u in starts.items():
                for y, v in shifts.items():
                    double[x + y] += u * v
        double.update(2 * (x + i * stride) for x in base for i in range(2, 35))
    if any(v % 2 for v in double.values()):
        raise ValueError("Odd coefficient after diagonal correction")
    full = Counter(v // 2 for v in double.values())

    def report(hist):
        return {"defect": sum((j - 1) * n for j, n in hist.items()),
                "classes": [[j, hist[j]] for j in sorted(hist)],
                "occupied": sum(hist.values())}

    independent = {"slots": rows, "points": (len(left) + len(right)) * 33,
                   "graph": report(graph), "full": report(full),
                   "moduli": [37, 39, 41]}
    if type(certificate) is not dict or certificate.keys() != independent.keys():
        raise ValueError("Wrong profile fields")
    for name in independent:
        if json.dumps(certificate[name], sort_keys=True) != json.dumps(independent[name], sort_keys=True):
            raise ValueError(f"Independent profile mismatch in {name}")
    return len(independent)


if __name__ == "__main__":
    example = make_certificate()
    print(f"Profile values checked {verify(example)}, independent checks {crosscheck(example)}")
