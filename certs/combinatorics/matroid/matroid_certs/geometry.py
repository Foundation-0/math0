"""Forced incidences over arbitrary commutative fields."""

from itertools import combinations

from .matrix import column_ranks, determinant


def _cross(u, v):
    return tuple(u[i - 2] * v[i - 1] - u[i - 1] * v[i - 2] for i in range(3))


def certify_fano(matrix, fano, relaxed):
    """A projective frame forces all three remaining points up to scale."""
    cols = list(zip(*matrix))
    frame = (0, 1, 2, 6)
    for triple in combinations(frame, 3):
        mask = sum(1 << i for i in triple)
        if (fano[mask] != 3 or relaxed[mask] != 3 or
                abs(determinant([cols[i] for i in triple])) != 1):
            raise ValueError("invalid Fano frame")
    for point, (i, j, k) in enumerate(((0, 1, 2), (0, 2, 1), (1, 2, 0)), 3):
        # The two lines ij and k6 are distinct and required in both matroids.
        for u, v in ((i, j), (k, 6)):
            mask = (1 << u) | (1 << v) | (1 << point)
            if fano[mask] != 2 or relaxed[mask] != 2:
                raise ValueError("missing Fano incidence")
        forced = _cross(_cross(cols[i], cols[j]), _cross(cols[k], cols[6]))
        if forced not in (cols[point], tuple(-x for x in cols[point])):
            raise ValueError("wrong frame intersection")
    for triple in combinations(range(7), 3):
        d = determinant([cols[i] for i in triple])
        if triple != (3, 4, 5) and abs(d) > 1:
            raise ValueError("additional characteristic dependence")
    special = determinant(cols[3:6])
    if special != -2 or fano[56] != 2 or relaxed[56] != 3:
        raise ValueError("Fano characteristic test failed")
    return special % 2, special


class _Poly(dict):
    """Sparse Z[a,b] coefficients, keyed by exponent pair."""

    def __sub__(self, other):
        out = _Poly(self)
        for m, x in other.items():
            y = out.get(m, 0) - x
            if y:
                out[m] = y
            else:
                del out[m]
        return out

    def __mul__(self, other):
        out = _Poly()
        for (i, j), x in self.items():
            for (k, l), y in other.items():
                m = i + k, j + l
                out[m] = out.get(m, 0) + x * y
        return _Poly((m, x) for m, x in out.items() if x)


def pappus_matrix(a, b):
    """Intersection of Ai Bj with Aj Bi for ij = 01, 02, 12."""
    return ((0, 0, 0, 1, 1, 1, 1, a, a - 1),
            (1, 1, 1, 0, 0, 0, 1, b, b - 1),
            (0, 1, a, 0, 1, b, 1, a * b, a * b - 1))


def certify_pappus(pappus, relaxed):
    """Symbolic projective obstruction, followed by finite field exhaustion."""
    zero = _Poly()
    one = _Poly({(0, 0): 1})
    a = _Poly({(1, 0): 1})
    b = _Poly({(0, 1): 1})
    # Put the common point of the two lines at [0:0:1]. On each line
    # the first two points set the affine origin and unit independently.
    for r in (pappus, relaxed):
        if r[7] != 2 or r[56] != 2:
            raise ValueError("missing initial lines")
        for i, j in combinations(range(9), 2):
            if r[(1 << i) | (1 << j)] != 2:
                raise ValueError("expected distinct projective points")
        for i in range(6):
            opposite = 56 if i < 3 else 7
            if r[(1 << i) | opposite] != 3:
                raise ValueError("intersection of initial lines must be unmarked")
    left = [(zero, one, x) for x in (zero, one, a)]
    right = [(one, zero, y) for y in (zero, one, b)]
    points = []
    for t, (i, j) in enumerate(combinations(range(3), 2), 6):
        pair = (1 << i) | (1 << j)
        if any(r[pair | (pair << 3)] != 3 for r in (pappus, relaxed)):
            raise ValueError("coincident defining lines")
        for x, y in ((i, j), (j, i)):
            mask = (1 << x) | (1 << (3 + y)) | (1 << t)
            if pappus[mask] != 2 or relaxed[mask] != 2:
                raise ValueError("missing Pappus incidence")
        points.append(_cross(_cross(left[i], right[j]), _cross(left[j], right[i])))
    expected = ((one, one, one), (a, b, a * b), (a - one, b - one, a * b - one))
    if tuple(points) != expected:
        raise ValueError("unexpected symbolic intersection coordinates")
    if tuple(x - y for x, y in zip(points[1], points[0])) != points[2]:
        raise ValueError("final Pappus line is not forced")
    if pappus[448] != 2 or relaxed[448] != 3:
        raise ValueError("unexpected final line rank")
    counts = []
    for p in (2, 3, 5):
        tried = 0
        for x in range(2, p):
            for y in range(2, p):
                if column_ranks(pappus_matrix(x, y), p) == pappus:
                    raise ValueError("unexpected small-field Pappus realization")
                tried += 1
        counts.append(tried)
    return *counts, 2, 3
