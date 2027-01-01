"""Exact certificates for projective plane diagonal obstructions."""
from itertools import combinations, product


def require(ok):
    if not ok:
        raise ArithmeticError("prime certificate failed")


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def plane(p):
    return ([(1, 0, 0)] + [(i, 1, 0) for i in range(p)]
            + [(i, j, 1) for j in range(p) for i in range(p)])


def short_supports(p, minimum):
    """Test the entire incidence space on each normalized row set."""
    points = plane(p)
    masks = [sum(1 << i for i, x in enumerate(points) if dot(x, y) % p == 0)
             for y in points]
    through = [[mask for mask in masks if mask >> i & 1] for i in range(len(points))]
    count = systems = 0
    for y in range(1, p):
        for u, v in combinations(range(p), 2):
            base = (0, 1, 2, p+1, p+2, p+1+p*y+u, p+1+p*y+v)
            base_mask = sum(1 << i for i in base)
            others = [i for i in range(len(points)) if i not in base]
            for n in range(7, minimum):
                for more in combinations(others, n-7):
                    count += 1
                    rows = base + more
                    mask = base_mask + sum(1 << i for i in more)
                    if any(sum((z & mask).bit_count() >= 3 for z in through[i]) < 3
                           for i in rows):
                        continue
                    systems += 1
                    cols = [j for j, z in enumerate(masks) if (z & mask).bit_count() >= 3]
                    pivots = {}
                    for r, i in enumerate(rows):
                        for s, j in enumerate(cols, n):
                            if not masks[j] >> i & 1:
                                continue
                            vector = [0]*(3*(n+len(cols)))
                            vector[3*r:3*r+3] = points[j]
                            vector[3*s:3*s+3] = points[i]
                            carry = dot(points[i], points[j]) // p
                            for k, (w, c) in pivots.items():
                                if vector[k]:
                                    t = vector[k]
                                    carry = (carry-t*c) % p
                                    vector = [(a-t*b) % p for a, b in zip(vector, w)]
                            if not any(vector):
                                require(carry % p == 0)
                            else:
                                k = next(i for i, a in enumerate(vector) if a)
                                t = pow(vector[k], -1, p)
                                pivots[k] = ([(a*t) % p for a in vector], (carry*t) % p)
    return count, systems


def cycle(p):
    rows = [(1, 0, i) for i in range(p)] + [(0, 1, i) for i in range(p)]
    rows += [(1, -1, 0), (1, -1, 1)]
    cols = [(i, i, -1) for i in range(p)] + [(i+1, i, -1) for i in range(p)]
    cols += [(0, 1, 0), (1, 0, 0)]
    weights = {i: {i: 1, p+(i-1) % p: -1, 2*p: -1} for i in range(p)}
    weights.update({p+i: {i: -1, p+i: 1, 2*p+1: -1} for i in range(p)})
    weights[2*p] = {i: -1 for i in range(p)}
    weights[2*p+1] = {p+i: 1 for i in range(p)}
    return rows, cols, weights


def chain(p):
    # Left-to-right binary chain. Keep integer coefficients until reduction.
    steps = []
    x = 1
    for digit in bin(p)[3:]:
        steps.append((x, x))
        x += x
        if digit == "1":
            steps.append((x, 1))
            x += 1
    require(x == p)
    mass = {p: 1}
    table = {}
    for x, y in reversed(steps):
        k = mass.pop(x+y)
        for s in (x, y):
            mass[s] = mass.get(s, 0) + k
        for a, b, t in ((x,y,k), (x,0,-k), (0,y,-k), (0,0,k)):
            table[a, b] = (table.get((a, b), 0)+t) % p
    require(mass == {1: p})
    rows, cols = [], [(0, 1, 0), (1, 0, 0), (1, 1, 0)]
    weights = {}
    for (x, y), k in table.items():
        if not k:
            continue
        s = (x+y) % p
        j = len(cols)
        cols.append((x+y, x, -1))
        for h, (point, coefficient, correction) in enumerate((
                ((1, 0, s), k, -x*k), ((0, 1, x), -k, y*k),
                ((1, -1, y), -k, x*k))):
            if point not in rows:
                rows.append(point)
            row = weights.setdefault(rows.index(point), {})
            row[j] = coefficient % p
            row[h] = (row.get(h, 0)+correction) % p
    for i in weights:
        weights[i] = {j: k for j, k in weights[i].items() if k}
    require(sum(len(w)+1 for w in weights.values()) <= 15*len(steps)+9)
    return len(steps), (rows, cols, weights)


def instance(p):
    points = plane(p)
    if p == 2:
        weights = {i: {j: 1 for j, y in enumerate(points) if dot(x, y) % p == 0}
                   for i, x in enumerate(points)}
    elif p == 3:
        return cycle(p)
    elif p == 5:
        weights = {
            0: {26: 2, 1: 2, 6: 3}, 1: {8: 3, 0: 4, 6: 2},
            2: {27: 3, 6: 4, 15: 3}, 3: {20: 1, 3: 3, 6: 4},
            6: {3: 3, 0: 4, 1: 2}, 7: {20: 2, 1: 3, 15: 3},
            11: {27: 4, 0: 1, 26: 1}, 13: {15: 2, 3: 2, 8: 4, 26: 4},
            23: {27: 1, 8: 1, 20: 3}}
    elif p == 7:
        weights = {
            0: {50: 1, 1: 1, 8: 6}, 1: {9: 1, 0: 6, 8: 6},
            2: {45: 6, 7: 5, 8: 1}, 8: {7: 6, 0: 6, 1: 1},
            9: {42: 1, 1: 6, 35: 6}, 15: {54: 5, 0: 1, 50: 2},
            19: {50: 5, 45: 3, 35: 6}, 24: {54: 3, 7: 1, 42: 4},
            35: {45: 4, 9: 1, 42: 2}, 42: {54: 6, 9: 6, 35: 2}}
    else:
        raise ValueError(p)
    return points, points, weights


def split(w, p):
    support = [i for i, z in enumerate(w) if z]
    d = len(support)
    if d == 3 and p % 3 == 1 or d == 4 and p % 2 == 1:
        root = next(a for a in range(2, p) if pow(a, 3, p) == 1) if d == 3 else 0
        for k in range(d):
            b, c = [0]*len(w), [0]*len(w)
            for h, j in enumerate(support):
                x = pow(root, k*h, p) if d == 3 else (-1)**((k & h).bit_count())
                b[j], c[j] = w[j]*x % p, pow(d*x, -1, p)
            yield b, c
    else:
        u = [int(bool(z)) for z in w]
        yield w, u
        for j in support:
            yield ([z*int(i == j) for i, z in enumerate(w)],
                   [int(i == j)-a for i, a in enumerate(u)])


def verify_witness(p, data, expected):
    rows, cols, weights = data
    active = sorted(set().union(*weights.values()))
    normals = [cols[j] for j in active]
    terms = []
    for i, row in weights.items():
        w = [row.get(j, 0) for j in active]
        terms += [(rows[i], b, c) for b, c in split(w, p)]
    require(len(terms) == expected)
    r = range(len(active))
    for x, b, c in terms:
        for j in r:
            require(dot(x, normals[j])*b[j] % p == dot(x, normals[j])*c[j] % p == 0)
        for h in range(3):
            require(sum(normals[j][h]*b[j]*c[j] for j in r) % p == 0)
    carry = 0
    for h, j, k in product(range(3), r, r):
        total = sum(x[h]*b[j]*c[k] for x, b, c in terms)
        require(total % p == 0)
        if j == k:
            carry += normals[j][h]*(total//p)
    require(carry % p != 0)
    return len(terms), len(terms)*(3+2*len(active)), 3*len(active)**2, carry % p


def prime_checks():
    for p, n, length in [(2, 7, 28), (3, 8, 32), (5, 9, 36), (7, 10, 30)]:
        count, systems = short_supports(p, n)
        witness = verify_witness(p, instance(p), length)
        print("plane", p, "sets", count, "systems", systems, "length/partials/entries/pair", *witness)
    for p in (3, 5, 7, 11, 13, 31, 257):
        size, data = chain(p)
        length = sum(len(w)+int(not (len(w) == 4 or len(w) == 3 and p % 3 == 1))
                     for w in data[2].values())
        print("chain", p, size, "length/partials/entries/pair", *verify_witness(p, data, length))


if __name__ == "__main__":
    prime_checks()
