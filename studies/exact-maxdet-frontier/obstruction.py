"""One-row inverse conditions and separating sums at order 23."""

from fractions import Fraction
from itertools import product
from math import lcm


def require(condition, message):
    if not condition:
        raise ValueError(message)


def target(kind):
    widths = (
        (5, 5, 5, 5, 1, 1, 1),
        (5, 5, 5, 4, 1, 1, 1, 1),
        (5, 5, 5, 3, 2, 1, 1, 1),
        (5, 5, 5, 5, 1, 1, 1),
    )[kind]
    cells = [a for a, w in enumerate(widths) for _ in range(w)]
    gram = [[23 if i == j else 3 if a == b else -1
             for j, b in enumerate(cells)] for i, a in enumerate(cells)]
    if kind == 3:
        for j in (21, 22):
            gram[20][j] = gram[j][20] = 3
    if kind == 1:
        u = v = {j: 1 for j in range(19, 23)}
    elif kind == 3:
        u, v = {20: 1, 21: -1}, {20: 1, 22: -1}
    else:
        u, v = {21: 1}, {22: 1}
    return widths, cells, gram, u, v


def compressed_inverse(widths, cells, gram):
    # Full rational inverse first. Verify each cell of 20 G^-1 - I is constant.
    aug = [[Fraction(z) for z in row] + [Fraction(i == j) for j in range(23)]
           for i, row in enumerate(gram)]
    determinant = Fraction(1)
    for k, row in enumerate(aug):
        pivot = row[k]
        require(pivot > 0, "nonpositive pivot")
        determinant *= pivot
        aug[k] = [z / pivot for z in row]
        for i in range(23):
            if i != k:
                a = aug[i][k]
                aug[i] = [x - a*y for x, y in zip(aug[i], aug[k])]
    require(determinant == (703125000 << 22)**2, "wrong determinant")
    e = [[20*row[23+j] - (i == j) for j in range(23)] for i, row in enumerate(aug)]
    d = lcm(*(z.denominator for row in e for z in row))
    rep = [cells.index(i) for i in range(len(widths))]
    c = [[int(d * e[i][j]) for j in rep] for i in rep]
    for i, a in enumerate(cells):
        for j, b in enumerate(cells):
            require(c[a][b] == d * e[i][j], "compression")
    return d, c


def separate(kind):
    widths, cells, gram, u, v = target(kind)
    d, c = compressed_inverse(widths, cells, gram)
    require(all(widths[cells[i]] == 1 for i in {*u, *v}), "not singleton")
    required = sum(x*y*gram[i][j] for i, x in u.items() for j, y in v.items())
    scores = []
    for s in product(*(range(-w, w+1, 2) for w in widths)):
        if (23 - sum(s)) % 4:
            continue  # switch this row to even negative weight
        q = sum(x * sum(y*z for y, z in zip(s, row)) for x, row in zip(s, c))
        if q != -3*d:
            continue
        a = sum(x*s[cells[i]] for i, x in u.items())
        b = sum(y*s[cells[j]] for j, y in v.items())
        scores.append(a*b)
    require(bool(scores), "no locally admissible profile")
    lo, hi = 23*min(scores), 23*max(scores)
    require(required < lo or required > hi, "no separation")
    print(23, kind, d, len(scores), lo, hi, required)


if __name__ == "__main__":
    for index in range(4):
        separate(index)
