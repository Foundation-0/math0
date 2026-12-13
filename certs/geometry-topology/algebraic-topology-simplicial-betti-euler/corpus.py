"""Construct the two-colour subcomplex filtrations for the native tests."""

from hashlib import sha256
from itertools import combinations


def filtration(seed, vertices, width, stops):
    """Each new maximal simplex is assigned to A, B or both, once for all."""
    def key(face):
        return sha256(seed.to_bytes(4, "little") + bytes(face)).digest()

    facets = sorted(combinations(range(vertices), width), key=key)
    if stops[-1] > len(facets):
        raise ValueError("short filtration")
    for end in stops:
        yield [(s, 1 + key(s)[-1] % 3) for s in facets[:end]]


def cases(complexes):
    for record in complexes:
        yield [(tuple(s), 1 + i % 3) for i, s in enumerate(record["facets"])]
    for seed in range(256):
        width = 5 if seed % 32 == 0 else 4 if seed % 4 == 0 else 3
        step = 1 + seed % 3
        yield from filtration(seed, 10 + seed % 8, width, range(6 + step, 6 + 17 * step, step))
    # Cross both vector widths in a single packed row and leave ragged tails.
    for seed in (41, 53):
        yield from filtration(256 + seed, seed, 3, (601, 787, 1031, 1253))


def close(coloured):
    masks = [{} for _ in range(max(len(s) for s, _ in coloured))]
    for s, colour in coloured:
        for k, level in enumerate(masks):
            for t in combinations(s, k + 1):
                level[t] = level.get(t, 0) | colour
    return masks


def insert(basis, value, companion=0):
    """Eliminate a packed column, carrying out the same additions on a companion.

    A new pivot returns None. A dependency returns its companion sum.
    """
    while value:
        pivot = value.bit_length()
        if pivot not in basis:
            basis[pivot] = (value, companion)
            return None
        x, y = basis[pivot]
        value ^= x
        companion ^= y
    return companion


def boundary_ranks(columns, colours):
    """Ranks of the boundary and the Mayer–Vietoris connecting map over F₂."""
    # Split each simplex into A if available and into B otherwise. Given
    # a cycle a+b in the union, the connecting class is represented by ∂a
    # modulo the boundaries of the intersection. Column dependencies give
    # a basis of cycles. The companions compute ∂a for each such cycle.
    union, image = {}, {}
    vectors = [sum(1 << (abs(i) - 1) for i in column) for column in columns]
    for v, m in zip(vectors, colours):
        if m == 3:
            insert(image, v)
    intersection_rank = len(image)
    for v, m in zip(vectors, colours):
        cycle = insert(union, v, v if m & 1 else 0)
        if cycle is not None:
            insert(image, cycle)
    return len(union), len(image) - intersection_rank


def emit(stream, masks):
    levels = [sorted(level) for level in masks]
    columns = [[]]
    for lower, upper in zip(levels, levels[1:]):
        index = {s: i for i, s in enumerate(lower, 1)}
        columns.append([tuple((-1)**j * index[s[:j] + s[j+1:]] for j in range(len(s)))
                        for s in upper])
    pairs = [(0, 0)] + [
        boundary_ranks(columns[k], [masks[k][s] for s in levels[k]])
        for k in range(1, len(levels))
    ]
    ranks = [rank for rank, _ in pairs] + [0]
    chi = [0] * 4
    print(len(levels), file=stream)
    for k, level in enumerate(masks):
        counts = (len(level), sum(bool(m & 1) for m in level.values()),
                  sum(bool(m & 2) for m in level.values()), sum(m == 3 for m in level.values()))
        beta = counts[0] - ranks[k] - ranks[k+1]
        if not 0 <= pairs[k][1] <= beta or counts[0] != counts[1] + counts[2] - counts[3]:
            raise ValueError("incorrect dimension or cover")
        print(counts[0], ranks[k], beta, *counts[1:], pairs[k][1], file=stream)
        for j, count in enumerate(counts):
            chi[j] += (-1)**k * count
    print(*chi, file=stream)
    for k, level in enumerate(levels):
        print(*(masks[k][s] for s in level), file=stream)
    for d in columns:
        for column in d:
            print(*column, file=stream)
    return ranks[:-1], sum(d for _, d in pairs)


def write(complexes, path):
    expected = len(complexes) + 256 * 16 + 8
    seen = set()
    connecting = 0
    with path.open("w", encoding="ascii") as stream:
        print(expected, file=stream)
        for i, coloured in enumerate(cases(complexes), 1):
            masks = close(coloured)
            # Keep every labelled complex distinct, even after closing gaps in the labels.
            labels = {v: j for j, (v,) in enumerate(sorted(masks[0]))}
            key = tuple(sorted(tuple(labels[v] for v in s) for s, _ in coloured))
            if key in seen:
                raise ValueError("repeated labelled complex")
            seen.add(key)
            ranks, ranksum = emit(stream, masks)
            connecting += ranksum
            if i <= len(complexes) and ranks != complexes[i-1]["rank_mod2"]:
                raise ValueError("native input disagrees with integral certificate")
    if i != expected:
        raise ValueError("incorrect number of native cases")
    print(f"Exported {i} complexes including 258 filtrations, sum of connecting ranks {connecting}")
