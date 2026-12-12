"""Check optimality under arbitrary replacement of two rows or two columns."""

from fractions import Fraction
from itertools import combinations
from math import lcm
from pathlib import Path
import sys


def inverse(order, value, signs):
    """Return the integer numerator and common denominator of the inverse."""
    n = int(order)
    if n not in (15, 19, 22, 23, 27, 34):
        raise ValueError("unsupported order")
    if len(signs) != n*n or set(signs) != {"+", "-"}:
        raise ValueError("malformed signs")
    aug = [
        [Fraction(1 if ch == "+" else -1) for ch in signs[i*n:(i+1)*n]]
        + [Fraction(i == j) for j in range(n)]
        for i in range(n)
    ]
    determinant = Fraction(1)
    for j in range(n):
        p = next((i for i in range(j, n) if aug[i][j]), None)
        if p is None:
            raise ValueError("singular matrix")
        aug[p], aug[j] = aug[j], aug[p]
        pivot = aug[j][j]
        determinant *= pivot if p == j else -pivot
        aug[j] = [t / pivot for t in aug[j]]
        for i, old in enumerate(aug):
            if i != j and old[j]:
                aug[i] = [t - old[j]*v for t, v in zip(old, aug[j])]
    if abs(determinant) != int(value) << (n-1):
        raise ValueError("incorrect determinant")
    d = lcm(*(v.denominator for row in aug for v in row[n:]))
    return [[int(v*d) for v in row[n:]] for row in aug], d


def maximum_area(u, v):
    """Traverse one half of a centrally symmetric polygon in edge order."""
    edges = [(a, b) if (a, b) > (0, 0) else (-a, -b)
             for a, b in zip(u, v) if a or b]
    # Positive horizontal component first, then vertical rays.
    edges.sort(key=lambda e: (e[0] == 0, Fraction(e[1], e[0] or 1)))
    p, q = -sum(a for a, _ in edges), -sum(b for _, b in edges)
    vertices = []
    for a, b in edges:
        vertices.append((p, q))
        p += 2*a
        q += 2*b
    return max(abs(a*d - b*c) for (a, b), (c, d) in combinations(vertices, 2))


def main(path):
    cases = [line.split() for line in Path(path).read_text("ascii").splitlines()]
    if [int(row[0]) for row in cases] != [15, 19, 22, 23, 27, 34]:
        raise ValueError("unexpected witness set")
    count = 0
    for fields in cases:
        mat, d = inverse(*fields)
        for axis in (mat, zip(*mat)):
            for a, b in combinations(axis, 2):
                if maximum_area(a, b) != d*d:
                    raise ValueError("two-line replacement score mismatch")
                count += 1
    print(f"row and column pairs verified {count}")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: neighborhood.py FILE")
    main(sys.argv[1])
