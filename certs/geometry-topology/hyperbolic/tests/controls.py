"""Positive controls independent of the enumeration, with exact target signs."""

from itertools import combinations, combinations_with_replacement
from math import isqrt


def _gram(signature, labels):
    return "G " + " ".join(map(str, (sum(signature), *signature, *labels)))


def _star(*arms, indefinite=False):
    used = 1
    labels = {}
    for arm in arms:
        vertex = 0
        for order in arm:
            labels[vertex, used] = order
            vertex, used = used, used+1
    s = (used-1, 1, 0) if indefinite else (used-1, 0, 1)
    return _gram(s, [labels.get(pair, 2) for pair in combinations(range(used), 2)])


def controls():
    # The eight small obstructions used in the rank >=12 proof.
    yield _star((3,), (3,), (3,), (3,))
    yield _star((3,), (3,), (4,))
    yield _star((6, 3))
    yield _star((3, 4, 3, 3))
    yield _star((5, 3, 3, 3), indefinite=True)
    for lengths in ((2, 2, 2), (1, 3, 3), (1, 2, 5)):
        yield _star(*((3,)*i for i in lengths))
    yield _star((3,), (3, 3), (3,)*6, indefinite=True)
    # Independent angle classification of all unordered triples.
    for a, b, c in combinations_with_replacement((0, 2, 3, 4, 5, 6), 3):
        if a:
            gap = a*b + a*c + b*c - a*b*c
        else:
            gap = 0 if b == c == 2 else -1
        yield _gram((2 + (gap > 0), int(gap < 0), int(gap == 0)), (a, b, c))
    yield _gram((2, 0, 2), (0, 2, 2, 2, 2, 0))
    yield _gram((4, 2, 0), (4,4,2,2,2, 4,2,2,2, 2,2,2, 5,5, 5))
    yield _gram((6, 1, 0), (6,2,3,4,5,6, 5,4,4,4,2, 6,6,3,2, 3,2,2, 5,2, 5))
    yield "T 2 3 7 1"
    yield "T 2 3 6 0"
    yield "T 0 3 1000000000 2"
    yield "T 2 2 0 0"
    for d, u, v in ((2, 3, 2), (3, 2, 1), (5, 9, 4)):
        x, y = 1, 0
        while x < 2**63:
            if x >= 2**48:
                for s in (-1, 1):
                    yield f"Q {d} {s*x} {-s*y} {s}"
            x, y = u*x+d*v*y, v*x+u*y
        y = isqrt(((1 << 127)-1)//d)
        yield f"Q {d} 0 {y} 1"
        yield f"Q {d} 0 0 0"
    yield "Q 2 -9223372036854775808 1 -1"


if __name__ == "__main__":
    print(*controls(), sep="\n")
