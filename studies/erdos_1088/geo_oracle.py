"""Check the two root shells and the signed construction directly."""

from itertools import chain, combinations, product
from math import comb


def _roots(n):
    # Doubled coordinates. In dimension four use only the even coset.
    points = [(0,) * n]
    for parity in range(1 if n == 4 else 2):
        for x in product(range(-2 + parity, 3, 2), repeat=n):
            if sum(x) % 4 == 0 and sum(t * t for t in x) == 8:
                points.append(x)
    spectrum = {
        sum((a - b) ** 2 for a, b in zip(x, y))
        for x, y in combinations(points, 2)
    }
    if len(points) != {4: 25, 8: 241}[n] or spectrum != {8, 16, 24, 32}:
        raise AssertionError("Root shell or centre")
    return [len(points), len(spectrum), 0]


def _johnson(D):
    # Multiply the projected coordinates by D before measuring any distance.
    points = [tuple(D * (j in a) - 5 for j in range(D)) for a in combinations(range(D), 5)]
    for scale in (-1, 2):
        for i in range(D):
            points.append(tuple(scale * (D * (i == j) - 1) for j in range(D)))
    n = len(points)
    labels = [[0] * n for _ in points]
    colours = {}
    for i, j in combinations(range(n), 2):
        key = sum((x - y)**2 for x, y in zip(points[i], points[j]))
        labels[i][j] = colours.setdefault(key, 1 << len(colours))
    if 0 in colours:
        raise AssertionError("Coincident points")

    count = 0
    for a, b, c, d in combinations(range(n), 4):
        seen = (labels[a][b] | labels[a][c] | labels[a][d]
                | labels[b][c] | labels[b][d] | labels[c][d])
        if seen.bit_count() == 6:
            raise AssertionError(("Rainbow", a, b, c, d))
        count += 1
    if count != comb(n, 4):
        raise AssertionError("Missing quadruples")
    return [n, len(colours), count]


def verify_geometry():
    return {"D4": _roots(4), "E8": _roots(8), "J8": _johnson(8), "J9": _johnson(9)}


if __name__ == "__main__":
    print(verify_geometry())


def signed_examples():
    # Integer coordinates scaled by 2D, at the two parities and the exceptional scale.
    out = []
    for D, s, sums, factor in ((10, 9, {0, 2}, 8), (18, 9, {-2, 2}, 2),
                               (15, 14, {-1, 3}, 13)):
        r = 3 if s == 14 else 2
        old = [tuple(2 * (D * (i in A) - s) for i in range(D)) for A in combinations(range(D), s)]
        new = []
        for A in combinations(range(D), r):
            for sign in product((-1, 1), repeat=r):
                if sum(sign) in sums:
                    z = dict(zip(A, sign))
                    new.append(tuple(factor * (D*z.get(j, 0) - sum(sign)) for j in range(D)))
        old_labels, new_labels, cross, radii = set(), set(), set(), set()
        points = old + new + [(0,)*D]
        # Coordinate permutations are transitive on old points and preserve
        # both sets. One fixed old endpoint against every other point covers
        # every pair orbit touching the old layer. Check all remaining pairs.
        pairs = chain(((0, j) for j in range(1, len(points))),
                      combinations(range(len(old), len(points)), 2))
        for i, j in pairs:
            d = sum((x-y)**2 for x, y in zip(points[i], points[j]))
            if not d:
                raise AssertionError("Duplicate")
            if j == len(points)-1:
                radii.add(d)
            elif i >= len(old):
                new_labels.add(d)
            elif j < len(old):
                old_labels.add(d)
            else:
                cross.add(d)
        if (len(radii) > 3 or len(cross) > r+1 or len(new_labels) > 4*r or len(old_labels) > s):
            raise AssertionError("Signed layer counts")
        out.append((len(points), len(points)-1+comb(len(new)+1, 2)))
    return out
