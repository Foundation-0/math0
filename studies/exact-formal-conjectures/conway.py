"""Necessary conditions for equitable partitions with parameters (99,14,1,2)."""

import json
from fractions import Fraction as F
from itertools import combinations_with_replacement, product


def require(condition):
    if not condition:
        raise ArithmeticError("inconsistent quotient certificate")


def spectral_data():
    # The two restricted multiplicities follow from the dimension and trace.
    r, s = 3, -4
    require(r + s == 1 - 2 and r * s == 2 - 14)
    f = F(-14 - 98 * s, r - s)
    g = 98 - f
    require(f.denominator == g.denominator == 1 and 14**2 + f*r*r + g*s*s == 99*14)
    spectrum = [[14, 1], [r, int(f)], [s, int(g)]]

    # Projector entries on the diagonal, edges and non-edges.
    projectors = []
    for root, other in ((r, s), (s, r)):
        projectors.append([(a - other * i - F(14 - other, 99)) / (root - other)
                           for i, a in ((1, 0), (0, 1), (0, 0))])
    krein = []
    for left, right in combinations_with_replacement(projectors, 2):
        d, a, b = [x*y for x, y in zip(left, right)]
        row = []
        for t, _ in spectrum:
            u = 84 if t == 14 else -1 - t
            scaled = 49 * 99 * (d + t*a + u*b)
            require(scaled.denominator == 1 and scaled >= 0)
            row.append(int(scaled))
        krein.append(row)
    return spectrum, krein


def admissible(q, sizes):
    for i, row in enumerate(q):
        for j, entry in enumerate(row):
            walk = sum(value * q[k][j] for k, value in enumerate(row))
            if walk + entry != 12 * (i == j) + 2 * sizes[j]:
                return False
    return True


def two_cells():
    candidates, survivors = 0, []
    for a, x in product(range(1, 50), range(1, 15)):
        b = 99 - a
        y, remainder = divmod(a*x, b)
        if remainder or y > 14 or 14 - x >= a or 14 - y >= b:
            continue
        if a*(14-x) % 2 or b*(14-y) % 2:
            continue
        candidates += 1
        q = [[14-x, x], [y, 14-y]]
        passes = admissible(q, [a, b])
        require(passes == (14-x-y in (3, -4)))
        if passes:
            survivors.append([a, x, y])
    return candidates, survivors


def three_cells():
    candidates, survivors = 0, []
    for x, y, z in product(range(15), repeat=3):
        q = [[14-x-y, x, y], [x, 14-x-z, z], [y, z, 14-y-z]]
        if any(q[i][i] < 0 or q[i][i] % 2 for i in range(3)):
            continue
        candidates += 1
        if admissible(q, [33]*3):
            survivors.append([x, y, z])
    return candidates, survivors


def diagnostics():
    # Subtract 2⁻⁵⁴ vvᵀ. The three eigenvectors are 1, v and (1,1,-2).
    v = [1, -1, 0]
    q = [[6 - 4*(i == j) for j in range(3)] for i in range(3)]
    t = F(1, 2**54)
    w = [[q[i][j] - t*v[i]*v[j] for j in range(3)] for i in range(3)]
    eigenvalues = []
    for u in ([1, 1, 1], v, [1, 1, -2]):
        action = [sum(x*y for x, y in zip(row, u)) for row in w]
        require(action == [action[0]*x for x in u])
        eigenvalues.append(action[0])
    lam = eigenvalues[1]
    require(eigenvalues == [14, -4 - 2*t, -4] and not admissible(w, [33]*3))
    nonintegral = any(x.denominator != 1 for row in w for x in row)
    residual = 2**106 * (lam - 3) * (lam + 4)

    # A compressed pair of spectral projectors must have a positive
    # semidefinite Schur product. Sum its entries against the all-ones vector.
    total = F(0)
    for i, j in product(range(3), repeat=2):
        r = (w[i][j] + 4*(i == j) - 6) / 7
        total += r * ((i == j) - F(1, 3) - r)
    require(nonintegral and residual.denominator == 1 and total < 0)
    require(-49 * 2**106 * total == residual)

    # Only this diagnostic sees rounded input. All three directions remain
    # eigenvectors because the rounded matrix coincides with the original.
    rounded = [list(map(float, row)) for row in w]
    errors = [abs(sum(x*y for x, y in zip(rounded[0], u)) - target)
              for u, target in (([1, 1, 1], 14), (v, -4), ([1, 1, -2], -4))]
    accepted = rounded == q and max(errors) < 1e-12
    require(accepted)

    signs = [-1, 1, 1]
    switched = []
    for i, row in enumerate(q):
        degree = 0
        for j, x in enumerate(row):
            seidel = signs[i]*signs[j]*(33 - (i == j) - 2*x)
            degree += (33 - (i == j) - seidel) // 2
        switched.append(degree)
    require(all(d != 14 for d in switched))
    return [54, int(accepted), int(nonintegral), int(residual)], switched


def certificate():
    spectrum, krein = spectral_data()
    two, pairs = two_cells()
    three, triples = three_cells()
    dyadic, switched = diagnostics()
    require(len(pairs) == 8 and triples == [[6, 6, 6]])
    return dict(spectrum=spectrum, triangles=99*14//6, krein49=krein,
                two_balanced=two, two_survivors=pairs, three_even=three,
                three_survivors=triples, dyadic=dyadic, switch_degrees=switched)


if __name__ == "__main__":
    print(json.dumps(certificate(), separators=(",", ":")))
