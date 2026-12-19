"""Produce a finite counterexample to closure of individual commutators."""

from itertools import combinations


def certificate():
    # Coordinates of v tensor w strictly above the diagonal, over F_2.
    def tensor(v, w):
        result = 0
        for bit, (i, j) in enumerate(combinations(range(4), 2)):
            result |= (((v >> i) & (w >> j)) & 1) << bit
        return result

    vectors = range(16)
    cocycle = [[tensor(v, w) for w in vectors] for v in vectors]
    values = sorted({tensor(v, w) ^ tensor(w, v) for v in vectors for w in vectors})
    return {
        "order": 1024,
        "cocycle": cocycle,
        "values": values,
        "pairs": [[1, 2], [4, 8]],
        "product": tensor(1, 2) ^ tensor(4, 8),
    }
