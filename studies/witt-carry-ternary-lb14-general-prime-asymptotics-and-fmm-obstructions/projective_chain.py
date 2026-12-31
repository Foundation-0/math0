"""Exact projection certificates for first-step lifting obstructions."""
from pathlib import Path
from runpy import run_path


def require(value):
    if not value:
        raise ArithmeticError("radix projection certificate failed")


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def normalize(x, p):
    leading = next((a % p for a in x if a % p), None)
    require(leading is not None)
    return tuple(a*pow(leading, -1, p) % p for a in x)


def configuration(p, k):
    require(2 <= k <= p-2)
    points, normals, edges = {}, {}, {}

    def line(a, b, *others):
        u = normalize(tuple(a[i-2]*b[i-1]-a[i-1]*b[i-2] for i in range(3)), p)
        j = normals.setdefault(u, len(normals))
        for point in (a, b, *others):
            v = normalize(point, p)
            i = points.setdefault(v, len(points))
            require(dot(u, v) % p == 0)
            edges[i, j] = None

    def A(i):
        return (i, 0, 1)

    def B(i):
        return (i, 1, 1)

    def C(d):
        return (-d, k, k-1)

    def D(d):
        return (-d, -1, k-1)

    H, J, K, T = (1, 0, 0), (0, 1, 0), (-1, 1, 0), (1, 1, 0)
    line(A(0), A(1), H)
    line(B(0), B(1), H)
    line(A(0), B(0), J)
    line(A(1), B(1), J)
    line(H, J, K)
    line(A(1), B(0), K)
    if k == 2:
        line(H, J, T)
        line(A(0), B(1), T)
        line(A(0), J, C(0), D(0))
        line(B(1), K, C(0))
        line(A(1), T, D(0))
        line(H, C(0), C(1))
        line(H, D(0), D(1))
        line(A(1), B(0), C(1))
        line(A(0), B(1), D(1))
        require((len(points), len(edges)) == (12, 38))
    else:
        for i in range(2, k+1):
            line(A(0), H, A(i))
            line(B(i-1), K, A(i))
            line(B(0), H, B(i))
            line(A(i), J, B(i))
        line(A(0), J, D(0), C(0))
        line(A(1), B(k), D(0))
        line(B(1), A(k), C(0))
        for d in range(1, k):
            line(D(0), H, D(d))
            line(C(0), H, C(d))
            line(A(0), B(d), D(d))
            line(B(0), A(d), C(d))
        require(len(points) <= 4*k+5 and len(edges) <= 16*k+14)
    digits = []
    x = p
    while x >= k:
        x, d = divmod(x, k)
        digits.append(d)
    m = len(digits)
    for step, d in enumerate(reversed(digits)):
        source, target, center = (B, A, C) if step % 2 else (A, B, D)
        y = k*x+d
        line(source(x), center(d), target(y))
        line(target(0), H, target(y))
        x = y
    require(x == p)
    bound = 5*m+(48 if k == 2 else 20*k+17)
    require(len(edges)+len(points) <= bound)
    return list(points), list(normals), list(edges), m, bound


def balanced_weights(p, points, normals, edges):
    """Track dependencies through elimination of the incidence derivative."""
    n = len(points)
    pivots = {}
    witness = None
    for h, (i, j) in enumerate(edges):
        v = [0]*(3*(n+len(normals)))
        v[3*i:3*i+3] = normals[j]
        v[3*(n+j):3*(n+j)+3] = points[i]
        c = [0]*len(edges)
        c[h] = 1
        for a, (u, d) in pivots.items():
            if v[a]:
                b = v[a]
                v = [(t-b*s) % p for t, s in zip(v, u)]
                c = [(t-b*s) % p for t, s in zip(c, d)]
        a = next((i for i, t in enumerate(v) if t), None)
        if a is not None:
            b = pow(v[a], -1, p)
            pivots[a] = ([t*b % p for t in v], [t*b % p for t in c])
        else:
            pair = sum(t*(dot(points[i], normals[j])//p) for t, (i, j) in zip(c, edges)) % p
            if pair and witness is None:
                witness = [t*pow(pair, -1, p) % p for t in c]
    require(witness is not None)
    weights = {}
    for t, (i, j) in zip(witness, edges):
        if t:
            weights.setdefault(i, {})[j] = t
    for i, row in weights.items():
        require(len(row) >= 3)
        for a in range(3):
            require(sum(t*normals[j][a] for j, t in row.items()) % p == 0)
    for j in range(len(normals)):
        for a in range(3):
            require(sum(row.get(j, 0)*points[i][a] for i, row in weights.items()) % p == 0)
    return weights, len(pivots)


def projective_checks():
    plane = run_path(str(Path(__file__).with_name("prime_family.py")))
    for p in (5, 7, 11, 13, 31, 257, 65537):
        require(all(p % d for d in range(2, p) if d*d <= p))
        for k in (2, 3, 5):
            if k > p-2:
                continue
            points, normals, edges, m, bound = configuration(p, k)
            weights, rank = balanced_weights(p, points, normals, edges)
            length = sum(len(row) + int(not (len(row) == 4 or
                         len(row) == 3 and p % 3 == 1)) for row in weights.values())
            require(length <= bound)
            if p % 3 == 1:
                require(length <= 4*m+(49 if k == 2 else 20*k+18))
            result = plane["verify_witness"](p, (points, normals, weights), length)
            require(result[-1] == 1)
            print("radix", p, k, "steps/points/lines/edges/rank", m, len(points),
                  len(normals), len(edges), rank, "length/partials/entries/pair", *result)


if __name__ == "__main__":
    projective_checks()
