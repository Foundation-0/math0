"""Two-colour clique certificates and the finite Turán bound."""

from itertools import combinations, product
from math import comb, prod


def _red(graph, i, j):
    return (graph[i] >> j) & 1


def _mono(graph, vertices, colour):
    return all(_red(graph, i, j) == colour for i, j in combinations(vertices, 2))


def _mask(vertices):
    return sum(1 << i for i in vertices)


def _graph_checks(graph):
    n = len(graph)
    if any(row < 0 or row >> n or _red(graph, i, i) for i, row in enumerate(graph)):
        raise ValueError("invalid adjacency row")
    if any(_red(graph, i, j) != _red(graph, j, i) for i, j in combinations(range(n), 2)):
        raise ValueError("asymmetric adjacency")


def _flip(graph, i, j):
    new = list(graph)
    new[i] ^= 1 << j
    new[j] ^= 1 << i
    return new


def _check_flips(cert, graph, s, t):
    n = len(graph)
    # Rotations preserve cyclic distance. Check every pair as well.
    for gap in range(1, n // 2 + 1):
        expected = 3 if n == 17 else (1, 1, 2, 0)[gap - 1]
        colour = 1 - _red(graph, 0, gap)
        k = s if colour else t
        for i in range(n if gap * 2 != n else n // 2):
            j = (i + gap) % n
            changed = _flip(graph, i, j)
            others = sorted(set(range(n)) - {i, j})
            # Every new forbidden clique must use the recoloured pair.
            hits = [_mask((i, j, *tail)) for tail in combinations(others, k - 2)
                    if _mono(changed, (i, j, *tail), colour)]
            if _red(changed, i, j) != colour or len(hits) != expected:
                raise ValueError("unexpected clique count after recolouring")
            if i == 0:
                cert.row("ramsey-flip", n, gap, colour, len(hits), min(hits, default=0))


def _extensions(cert, graph):
    # Bit x denotes the extension whose red neighbourhood at vertex 17 is x.
    n = len(graph)
    total = 1 << n
    universe = (1 << total) - 1
    red_sets = []
    for i in range(n):
        stride = 1 << i
        pattern = ((1 << stride) - 1) << stride
        width = 2 * stride
        while width < total:
            pattern |= pattern << width
            width *= 2
        red_sets.append(pattern)

    covers = []
    counts = []
    examples = []
    for colour in (1, 0):
        sets = red_sets if colour else [universe ^ m for m in red_sets]
        triples = [v for v in combinations(range(n), 3) if _mono(graph, v, colour)]
        covered = 0
        for i, j, k in triples:
            covered |= sets[i] & sets[j] & sets[k]
        covers.append(covered)
        counts.append(len(triples))
        examples.append((1 << n) | min(map(_mask, triples)))
    red, blue = covers
    if red | blue != universe:
        raise ValueError("uncovered Paley extension")
    both = (red & blue).bit_count()
    cert.row("ramsey-extend", n + 1, *counts, total - blue.bit_count(),
             total - red.bit_count(), both, *examples)


def _lower(cert):
    squares = {i * i % 17 for i in range(1, 17)}
    if squares != {1, 2, 4, 8, 9, 13, 15, 16}:
        raise ValueError("incorrect quadratic residues")
    witnesses = (
        (5, 3, 3, {1, 4}),
        (8, 3, 4, {1, 4, 7}),
        (13, 3, 5, {1, 5, 8, 12}),
        (17, 4, 4, squares),
    )
    lower = {}
    for n, s, t, shifts in witnesses:
        rows = [_mask((i + d) % n for d in shifts) for i in range(n)]
        record = cert.row("ramsey", n, s, t, len(shifts), comb(n, s), comb(n, t),
                          0, 0, *rows)
        graph = record[8:]
        _graph_checks(graph)
        if any(row.bit_count() != record[3] for row in graph):
            raise ValueError("wrong circulant degree")
        for col, k, expected, target in ((1, s, record[4], record[6]),
                                         (0, t, record[5], record[7])):
            seen = hits = 0
            for vertices in combinations(range(n), k):
                seen += 1
                hits += _mono(graph, vertices, col)
            if seen != expected or hits != target:
                raise ValueError("failed exhaustive Ramsey lower bound")
        lower[s, t] = n + 1
        if n == 17:
            perm = cert.row("paley-map", *(3 * i % n for i in range(n)))
            if sorted(perm) != list(range(n)):
                raise ValueError("Paley map is not bijective")
            for i, j in combinations(range(n), 2):
                if _red(graph, i, j) == _red(graph, perm[i], perm[j]):
                    raise ValueError("Paley map must exchange colours")
        if n in (8, 17):
            _check_flips(cert, graph, s, t)
        if n == 17:
            _extensions(cert, graph)
    return lower


def _upper(cert, lower):
    upper = {}
    for t in (3, 4, 5):
        # Without a red edge the whole graph is blue.
        cert.row("ramsey-base", 2, t, t, comb(t, 2))
        upper[2, t] = upper[t, 2] = t
    for s, t in ((3, 3), (3, 4), (3, 5), (4, 4)):
        a, b = upper[s - 1, t], upper[s, t - 1]
        tighten = a % 2 == b % 2 == 0
        n = a + b - int(tighten)
        # Red degree i and blue degree n-1-i must both avoid an induction step.
        possible = [i for i in range(n) if i < a and n - 1 - i < b]
        if possible:
            if possible != [a - 1] or n * possible[0] % 2 != 1:
                raise ValueError("handshake contradiction unavailable")
        if n != lower[s, t]:
            raise ValueError("Ramsey bounds do not meet")
        cert.row("ramsey-step", s, t, a, b, n, int(tighten), n * sum(possible))
        upper[s, t] = upper[t, s] = n


def _turan_identities(cert):
    # Exact interpolation. Independent variables p,z,w,h have degrees <= 3,1,1,1.
    coeff = cert.row("turan-degree", 1, 1, 1, 1)
    if min(coeff) < 0:
        raise ValueError("negative degree slack")
    for p, z, w, h in product(range(1, 5), range(2), range(2), range(2)):
        n, r = p + z, p + w
        degree_sum = n * (p - 1) - h
        terms = (p * w, z * w, p * h, w * h)
        if (r - 1) * n * p - r * degree_sum != sum(a * b for a, b in zip(coeff, terms)):
            raise ValueError("maximum clique averaging identity")

    # Degrees in q,r,b at most 2,3,2. Using b=r for multiples avoids a branch.
    a, c = cert.row("turan-difference", 1, -1)
    for q, r, b in product(range(3), range(3, 7), range(1, 4)):
        n = q * r + b
        current = a * (r - 1) * n * n + c * b * (r - b)
        prior = a * (r - 1) * (n - 1) ** 2 + c * (b - 1) * (r - b + 1)
        if current - prior != 2 * r * (n - q - 1):
            raise ValueError("balanced partition difference identity")


def _turan_graph(cert, n, r):
    parts = [tuple(range(i, n, r)) for i in range(r)]
    sizes = list(map(len, parts))
    if min(sizes) < 1 or max(sizes) - min(sizes) > 1:
        raise ValueError("unbalanced Turán partition")
    rows = [((1 << n) - 1) ^ _mask(parts[i % r]) for i in range(n)]
    m = sum(k * (r - 1) // r for k in range(1, n + 1))
    b = n % r
    if 2 * r * m != (r - 1) * n * n - b * (r - b):
        raise ValueError("wrong extremal edge count")
    saturation = sum(comb(v, 2) * (prod(sizes) // v) for v in sizes)
    missing = comb(n, 2) - m
    record = cert.row("turan", n, r, m, comb(n, r + 1), 0, missing, saturation, *rows)
    graph = record[7:]
    _graph_checks(graph)
    if sum(row.bit_count() for row in graph) != 2 * m:
        raise ValueError("wrong Turán graph size")
    checked = hits = 0
    for vertices in combinations(range(n), r + 1):
        checked += 1
        hits += _mono(graph, vertices, 1)
    if checked != record[3] or hits != record[4]:
        raise ValueError("failed Turán clique test")

    tested = total = 0
    for i, j in combinations(range(n), 2):
        if _red(graph, i, j):
            continue
        new = _flip(graph, i, j)
        others = sorted(set(range(n)) - {i, j})
        count = sum(_mono(new, (i, j, *tail), 1) for tail in combinations(others, r - 1))
        if count <= 0 or count * sizes[i % r] != prod(sizes):
            raise ValueError("missing edge saturation failed")
        total += count
        tested += 1
    if (tested, total) != (record[5], record[6]):
        raise ValueError("wrong saturation totals")


def verify(cert):
    _upper(cert, _lower(cert))
    _turan_identities(cert)
    for n in range(6, 16):
        for r in range(2, 6):
            _turan_graph(cert, n, r)
