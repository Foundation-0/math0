"""Exact local certificate for the connected 5-regular case. See REGULAR.md."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from math import comb
from pathlib import Path

VERTICES = range(5)
CENTER = 5
OUTSIDE = 6
FREE = 0
BLOCKED = -1
SCALE = 10**6
INTERVALS = 16


def require(ok, message):
    if not ok:
        raise ValueError(message)


def neighborhoods():
    """All ten-bit graphs on five neighbors, modulo relabeling. Omit K5."""
    pairs = list(combinations(VERTICES, 2))
    digits = {edge: 1 << j for j, edge in enumerate(pairs)}
    seen = set()
    for mask in range(2**10 - 1):
        if mask in seen:
            continue
        edges = [edge for edge in pairs if mask & digits[edge]]
        for perm in permutations(VERTICES):
            seen.add(sum(digits[tuple(sorted((perm[u], perm[v])))] for u, v in edges))
        adj = [set() for _ in VERTICES]
        for u, v in edges:
            adj[u].add(v)
            adj[v].add(u)
        yield adj
    require(len(seen) == 1023, "incomplete neighborhood enumeration")


def boundaries(adj, labels=()):
    """Positive labels name shared, initially isolated external partners."""
    i = len(labels)
    if i == 5:
        yield labels
        return
    yield from boundaries(adj, labels + (FREE,))
    if len(adj[i]) < 4:
        yield from boundaries(adj, labels + (BLOCKED,))
        for partner in range(1, max((0,) + labels) + 2):
            yield from boundaries(adj, labels + (partner,))


def configurations(adj, labels):
    """Enumerate assignments inside the closed neighborhood, including the center."""
    available = [i for i in VERTICES if labels[i] != BLOCKED]
    for size in range(len(available) + 1):
        for choice in combinations(available, size):
            chosen = set(choice)
            used = [labels[i] for i in choice if labels[i] > 0]
            if len(used) != len(set(used)):
                continue
            for center_on in (False, True):
                if center_on and size > 1:
                    continue
                mates = {}
                if center_on:
                    mates[CENTER] = choice[0] if choice else None
                for i in choice:
                    neighbors = adj[i] & chosen
                    if center_on:
                        neighbors.add(CENTER)
                    if labels[i] > 0:
                        neighbors.add(OUTSIDE)
                    if len(neighbors) > 1:
                        break
                    mates[i] = next(iter(neighbors), None)
                else:
                    occupied_ends = sum(value is not None for value in mates.values())
                    power = (occupied_ends + len(used)) // 2
                    yield mates, chosen, used, power


def columns():
    """File order within the 34 edge-reversal statistics."""
    for t in range(4):
        for category, states in (
            ("isolated", (1, 2)),
            ("exclusive", (0, 2)),
            ("off", ((0, 1), (0, 2), (1, 2))),
            ("common", (1, 2) if t else ()),
        ):
            for state in states:
                yield t, category, state


INDEX = {key: i for i, key in enumerate(columns(), start=1)}


def statistics(adj, labels):
    # Column 0 contains the conditional partition polynomial. For each
    # edge only the antisymmetric part of the statistic is needed.
    terms = Counter()
    for mates, chosen, used, power in configurations(adj, labels):
        terms[power, 0] += 1
        for i in VERTICES:
            if CENTER in mates and i in mates:
                continue
            # Exclusive side of neighbor i. When both endpoints are absent,
            # a formerly isolated partner can now be matched to a selected neighbor.
            external = 0 if labels[i] == FREE else (
                2 if labels[i] == BLOCKED or labels[i] in used else 1
            )
            # Exclusive side of the center.
            private = chosen - adj[i] - {i}
            internal = 0 if not private else (
                1 if len(private) == 1 and mates[next(iter(private))] is None else 2
            )
            t = len(adj[i])
            if CENTER not in mates and i not in mates:
                if internal == external:
                    continue
                key = (t, "off", tuple(sorted((external, internal))))
                sign = 1 if external < internal else -1
                k = power
            else:
                partner = mates[i] if i in mates else mates[CENTER]
                kind = "isolated" if partner is None else (
                    "common" if partner in adj[i] else "exclusive"
                )
                key = (t, kind, internal if i in mates else external)
                sign = 1 if i in mates else -1
                # Matched events carry at least one factor of x.
                k = power - int(partner is not None)
            if key in INDEX:
                require(0 <= k <= 5, "incorrect event power")
                terms[k, INDEX[key]] += sign
    return labels.count(FREE), tuple(sorted((k, i, a) for (k, i), a in terms.items() if a))


def lift(j):
    """Clear denominators under x=(j+(j+1)y)/(16(1+y)), for x^k, k=0..5."""
    table = [[0] * 6 for _ in range(6)]
    for k in range(6):
        for a in range(k + 1):
            factor = comb(k, a) * j**(k-a) * (j + 1)**a * INTERVALS**(5-k)
            for b in range(6 - k):
                table[k][a + b] += factor * comb(5 - k, b)
    return table


def verify(rows, certificate):
    require(len(certificate) == 2 * INTERVALS, "wrong number of linear pieces")
    require(all(len(row) == 1 + len(INDEX) for row in certificate), "wrong width")
    for j in range(INTERVALS):
        left, right = certificate[2*j:2*j+2]
        table = lift(j)
        for f, terms in rows:
            # Left and right endpoint multipliers apply to polynomials
            # evaluated throughout the interval, not only at its endpoints.
            p = [-SCALE * f, 0, 0, 0, 0, 0]
            q = p.copy()
            for k, i, a in terms:
                p[k] += a * left[i]
                q[k] += a * right[i]
            coeffs = [0] * 7
            for k in range(6):
                if p[k] or q[k]:
                    for b, factor in enumerate(table[k]):
                        coeffs[b] += p[k] * factor
                        coeffs[b + 1] += q[k] * factor
            if min(coeffs) < 0:
                raise ValueError(f"negative coefficient on interval {j}, f={f}, terms={terms}")
    integral = Fraction(sum(row[0] for row in certificate), 2 * SCALE * INTERVALS)
    log_bound = sum(Fraction(1, k * 3**k) for k in (1, 3, 5))
    require(integral < log_bound, "integral too large")
    return integral, log_bound


def main():
    certificate = [
        list(map(int, line.split()))
        for line in Path(__file__).with_suffix(".tsv").read_text(encoding="ascii").splitlines()
    ]
    graphs = views = 0
    rows = set()
    for adj in neighborhoods():
        graphs += 1
        for labels in boundaries(adj):
            views += 1
            rows.add(statistics(adj, labels))
    require((graphs, views, len(rows)) == (33, 16643, 6480), "coverage mismatch")
    print(f"neighborhoods={graphs} views={views} distinct rows={len(rows)}")
    integral, bound = verify(rows, certificate)
    print(f"intervals={INTERVALS} coefficients={7*INTERVALS*len(rows)}")
    print(f"integral <= {integral} < {bound} < log(2)/2")


if __name__ == "__main__":
    main()
