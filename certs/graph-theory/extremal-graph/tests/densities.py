"""Evaluate serialized flag tables on all labelled graphs of orders one to five."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product


def degrees(n, mask):
    values = [0] * n
    for bit, (i, j) in enumerate(combinations(range(n), 2)):
        values[i] += mask >> bit & 1
        values[j] += mask >> bit & 1
    return tuple(sorted(values))


def tables(data):
    # At order four the eleven degree sequences already distinguish all types.
    triples, quads = {}, {}
    for row in data.splitlines():
        tag, *tokens = row.split()
        if tag not in (b"flag3", b"flag4"):
            continue
        mask, _, *values = map(int, tokens)
        if tag == b"flag3":
            triples[mask.bit_count()] = Fraction(values[10], values[11])
        else:
            key = degrees(4, mask)
            if key in quads:
                raise ValueError("ambiguous four-vertex degree sequence")
            # Skip the complete indicator. Keep S2 by root type, S3, S4 and slack.
            coords = [Fraction(a, b) for a, b in zip(values[1::2], values[2::2])]
            quads[key] = [coords[j] for j in (6, 7, 10, 11, 12)]
    return triples, {m: quads[degrees(4, m)] for m in range(64)}


def evaluate(n, mask, triples, quads):
    a = [[0] * n for _ in range(n)]
    for bit, (i, j) in enumerate(combinations(range(n), 2)):
        a[i][j] = a[j][i] = mask >> bit & 1
    deg = list(map(sum, a))
    # Samples include coincidences. Bits 0, 1 and 3 describe x,y,z.
    counts = Counter()
    for x, y, z, w in product(range(n), repeat=4):
        code = (a[x][y] + 2*a[x][z] + 4*a[x][w] +
                8*a[y][z] + 16*a[y][w] + 32*a[z][w])
        counts[code] += 1
    induced = Counter()
    coefficients = [0] * 5
    for code, count in counts.items():
        induced[(code & 11).bit_count()] += count
        for j, q in enumerate(quads[code]):
            coefficients[j] += count * q
    mantel = sum(count * triples[k] for k, count in induced.items())
    g0, g1, vertex, edge, slack = coefficients

    # These formulas square the actual conditional means before integrating.
    difference = [0, 0]
    edge_sum = 0
    for i, j in product(range(n), repeat=2):
        difference[a[i][j]] += (deg[i] - deg[j])**2
        if a[i][j]:
            common = sum(u * v for u, v in zip(a[i], a[j]))
            edge_sum += (4 * common - deg[i] - deg[j])**2
    if (2*mantel != n * sum((2*d - n)**2 for d in deg)
            or [g0, g1] != difference
            or 6*vertex != n * sum((3*d - 2*n)**2 for d in deg)
            or 4*edge != edge_sum or slack < 0):
        raise ValueError(f"conditional flag squares on order {n}, mask {mask}")

    # Clear the common n^4 denominator.
    size = sum(deg)
    single, triangle, complete = induced[1], induced[3], counts[63]
    e = size * n**2
    if (3*n**4 - 6*e + 6*triangle != 6*mantel + 2*single
            or 3*(triangle + e - 2*size**2) != 3*(g0 + g1) + single
            or 4*n**4 - 6*e + 9*complete != 6*(vertex + edge + slack)):
        raise ValueError(f"density identity on order {n}, mask {mask}")


def check_densities(data):
    triples, quads = tables(data)
    total = 0
    for n in range(1, 6):
        for mask in range(1 << (n * (n-1) // 2)):
            evaluate(n, mask, triples, quads)
            total += 1
    print(f"finite labelled graphs={total}")
