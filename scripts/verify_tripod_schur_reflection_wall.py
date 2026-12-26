#!/usr/bin/env python3
"""Exact checks using dense matrices and pivoted elimination. No external packages."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
import json


def check(condition, label):
    if not condition:
        raise ValueError(label)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def transpose(a):
    return tuple(zip(*a, strict=True))


def apply(a, x):
    return tuple(dot(row, x) for row in a)


def mul(a, b):
    cols = transpose(b)
    return tuple(apply(cols, row) for row in a)


def scale(c, a):
    return tuple(tuple(c * v for v in row) for row in a)


def add(a, b):
    return tuple(tuple(x + y for x, y in zip(u, v, strict=True))
                 for u, v in zip(a, b, strict=True))


def diag(values):
    return tuple(tuple(x if i == j else 0 for j in range(len(values)))
                 for i, x in enumerate(values))


def eye(n):
    return diag((1,) * n)


def outer(x, y):
    return tuple(tuple(a * b for b in y) for a in x)


def norm2(a):
    return sum(dot(row, row) for row in a)


def eliminate(a):
    """Compute determinant and inverse by row operations on [A | I]."""
    n = len(a)
    rows = [list(map(F, row + unit)) for row, unit in zip(a, eye(n), strict=True)]
    det = 1
    for j in range(n):
        pivot = next((i for i in range(j, n) if rows[i][j]), None)
        if pivot is None:
            return 0, None
        if pivot != j:
            rows[j], rows[pivot] = rows[pivot], rows[j]
            det = -det
        value = rows[j][j]
        det *= value
        rows[j] = [x / value for x in rows[j]]
        for i in range(n):
            if i != j and rows[i][j]:
                c = rows[i][j]
                rows[i] = [x - c * y for x, y in zip(rows[i], rows[j], strict=True)]
    return det, tuple(tuple(row[n:]) for row in rows)


def inverse(a):
    _, inv = eliminate(a)
    check(inv is not None, "singular inverse")
    check(mul(a, inv) == mul(inv, a) == eye(len(a)), "inverse products")
    return inv


def tripod():
    examples = {}
    tested = 0
    for k in (2, 3, 4, 6):
        arm = F(k, k*k - 1)
        optimum = F(k*k, k + 1)
        baseline = F(k*k, 4)
        check((optimum == baseline) == (k == 3), "quadratic coincidence")
        for a in product((arm, F(1, 3), F(7, 5)), repeat=k):
            s = sum(a)
            r = sum(1 / x for x in a)
            price = s - 1 / r
            det, _ = eliminate(((s, 1), (1, r)))
            gap = sum((x - y)**2 / (x*y) for x, y in combinations(a, 2))
            wire = sum(x + y for x, y in combinations(a, 2))
            equal = len(set(a)) == 1
            check(det == r * price, "Schur complement")
            check(r * (k*k*price - (k*k - 1)*s) == gap >= 0, "Lagrange gap")
            check((gap == 0) == equal, "equality condition")
            check(wire == (k - 1)*s and wire / price <= optimum, "unit price")
            check((wire / price == optimum) == equal, "unique maximizer")
            if a == (arm,) * k:
                check(price == 1 and wire == optimum, "symmetric price")
            tested += 1
        examples[str(k)] = dict(arm=arm, wire=optimum, quadratic=baseline)
    side = 2 * examples["3"]["arm"]
    defect = (side / 2)**2 - (side**2 - side**2 / 4)
    check(defect == F(-9, 32) < 0, "midpoint defect")
    check(3 * side / F(9, 8) == 2 < examples["3"]["wire"], "flat price")
    return dict(stars=tested, examples=examples, defect=defect)


def step(u, beta):
    return add(eye(len(u)), scale(-beta, outer(u, u)))


def permutations5():
    units = eye(5)
    ones = (1,) * 5
    lift = add(scale(5, units), scale(-2, outer(ones, ones)))
    check(mul(lift, lift) == scale(25, units) and transpose(lift) == lift, "involution")
    check(eliminate(lift)[0] == -3125, "integral determinant")
    check(eliminate(scale(F(1, 5), lift))[0] == -1, "lift determinant")
    check(apply(lift, ones) == (-5,) * 5, "constant direction")
    for i in range(4):
        x = tuple(a - b for a, b in zip(units[i], units[4], strict=True))
        check(apply(lift, x) == tuple(5*a for a in x), "sum zero basis")
    twists = {}
    involutions = Counter()
    swaps = odd = 0
    for p in permutations(range(5)):
        matrix = tuple(units[i] for i in p)
        check(mul(lift, matrix) == mul(matrix, lift), "commutation")
        inversions = sum(i > j for i, j in combinations(p, 2))
        sign = (-1)**inversions
        check(eliminate(matrix)[0] == sign, "sign by inversions")
        odd += inversions % 2
        twists[p] = scale(sign, matrix)
        check(eliminate(twists[p])[0] == 1, "positive twist")
        moved = [i for i, j in enumerate(p) if i != j]
        if moved and all(p[j] == i for i, j in enumerate(p)):
            involutions[len(moved)] += 1
        if len(moved) == 2:
            i, j = moved
            u = tuple(a - b for a, b in zip(units[i], units[j], strict=True))
            check(step(u, 1) == matrix, "transposition reflection")
            swaps += 1
    check((len(twists), odd, swaps) == (120, 60, 10), "permutation counts")
    check(involutions == {2: 10, 4: 15} and involutions.total() == 25, "involution split")
    check(len(set(twists.values())) == 120, "faithfulness")
    for p, a in twists.items():
        for q, b in twists.items():
            check(mul(a, b) == twists[tuple(q[i] for i in p)], "twist composition")
    k = (F(3, 5), F(4, 5), 0, 0, 0)
    v = (0, 0, F(4, 5), 0, F(-3, 5))
    collapsed = mul(step(v, 1), mul(lift, step(k, 1)))
    check(apply(collapsed, k) == (0,) * 5 and eliminate(collapsed)[0] == 0, "collapse")
    h = step(k, 2)
    check(mul(transpose(h), h) == units and eliminate(h)[0] == -1, "reflection")
    check(eliminate(step(k, F(2, 3)))[0] == F(1, 3), "positive gate")
    return dict(commuting=len(twists), involutions=involutions.total(), odd=odd, transpositions=swaps,
                twist_products=len(twists)**2, scaled_determinant=-3125)


def blocks():
    keys = ((1, 2, -1, 0), (0, -1, 2, 1), (2, 0, 3, -1), (1, 1, 1, 1), (0, 1, 0, 2))
    for count in (2, 3, 5):
        k = keys[:count]
        kt = transpose(k)
        for reflect in (False, True):
            gates = tuple(F(2, dot(u, u)) if reflect else F(i+1, i+3)
                          for i, u in enumerate(k))
            b = diag(gates)
            g = mul(b, mul(k, kt))
            m = tuple(tuple(g[i][j] if j < i else int(i == j) for j in range(count))
                      for i in range(count))
            check(eliminate(m)[0] == 1, "unit lower triangular")
            t = mul(inverse(m), b)
            q = add(eye(4), scale(-1, mul(kt, mul(t, k))))
            seq = eye(4)
            for u, beta in zip(k, gates, strict=True):
                seq = mul(step(u, beta), seq)
            check(q == seq, "WY order")
            check((mul(transpose(q), q) == eye(4)) == reflect, "orthogonality condition")
            if reflect:
                check(eliminate(q)[0] == (-1)**count, "block determinant")
    return dict(row_counts=[2, 3, 5], products=6)


def projector(x, s):
    xt = transpose(x)
    d = eye(len(x))
    small = add(scale(s, eye(len(xt))), mul(xt, x))
    right = add(d, scale(-1, mul(x, mul(inverse(small), xt))))
    if s:
        left = inverse(add(d, scale(F(1, s), mul(x, xt))))
        check(left == right, "Woodbury")
    return right


def edits():
    for x in (((1,), (2,), (-1,)), ((1, 2), (3, -1), (1, 1)), ((1, 2), (2, 4), (0, 0))):
        for s in (F(1, 2), F(3, 7), 2):
            projector(x, s)
    e = eye(3)
    x = transpose(e[:2])
    ridge = projector(x, F(1, 2))
    hard = projector(x, 0)
    check(ridge == diag((F(1, 3), F(1, 3), 1)), "ridge diagonal")
    check(projector(scale(F(7, 2), x), F(49, 8)) == ridge, "rescaling")
    check(hard == diag((0, 0, 1)), "hard diagonal")
    key, target = (1, 0, 1), e[2]
    floor = F(dot(target, target), dot(key, key))
    check(floor == F(1, 2) > F(1, 2)**2 > F(3, 20)**2, "clamps")
    norms = []
    for p in (e, ridge, hard):
        y = apply(p, key)
        w = scale(F(1, dot(key, y)), outer(target, y))
        check(apply(w, key) == target, "zero residual")
        check(norm2(w) >= floor, "Frobenius floor")
        norms.append(norm2(w))
        if p == ridge:
            check(norm2(mul(w, x)) == F(1, 16), "ridge leakage")
            check(norm2(w) + 2*norm2(mul(w, x)) == F(3, 4), "weighted minimum")
            check(norm2(w) < F(1, dot(y, y)) == F(9, 10), "ridge is not a hard projection")
        if p == hard:
            check(norm2(mul(w, x)) == 0, "preserved plane")
    check(norms == [floor, F(5, 8), 1], "edit norms")
    for values in product((-1, 0, 2), repeat=6):
        a = (values[:3], values[3:])
        y = apply(a, key)
        check(dot(y, y) <= norm2(a) * dot(key, key), "row sum bound")
    return dict(squared_norms=norms, squared_caps=[F(1, 4), F(9, 400)], residual=0)


def packing():
    a, b = (10, 2, 2, 6), (10, -10, -10, -10)
    def pack(row):
        step_size = F(max(map(abs, row)), 127)
        return step_size, tuple(round(v / step_size) for v in row)
    sa, qa = pack(a)
    sb, qb = pack(b)
    check(dot(b, a) == 0, "unpacked product")
    check(qa == (127, 25, 25, 76) and qb == (127, -127, -127, -127), "rounding")
    post = sa * sb * abs(dot(qb, qa)) / 2
    check(dot(qb, qa) == 127 and post == F(50, 127) > F(3, 20), "packed norm")
    return dict(before=0, after=post, cap=F(3, 20))


def greedy():
    moves = {"I": lambda x, y: (x, y), "A": lambda x, y: (-y, x), "B": lambda x, y: (x+2, y)}
    def cost(word):
        x, y = 1, 0
        for op in reversed(word):
            x, y = moves[op](x, y)
        return x*x + (y-3)**2
    check([cost(op) for op in moves] == [10, 4, 18], "greedy choice")
    check(min(cost(op + "A") for op in moves) == 4, "best continuation")
    check(cost("AB") == 0 < cost("BA"), "order matters")
    return {op: cost(op) for op in ("I", "A", "B", "AB", "BA")}


def star_geometry():
    eigenvalues = {}
    for k in range(1, 65):
        count = k*(k-1)//2
        check((count == k) == (k == 3), "pair count")
        if k >= 4:
            check(count-k == k*(k-3)//2 > 0, "excess distances")
    for k in (2, 3, 4, 6):
        ones = (1,)*k
        r = F(k, k*k-1)
        for radius in (r, -r, 0):
            # Derive the Gram entries from the paths through the hub.
            gram = tuple(tuple(radius**2 - F((2*radius)**2 if i != j else 0, 2)
                               for j in range(k)) for i in range(k))
            value = (2-k)*radius**2
            check(apply(gram, ones) == (value,)*k, "constant eigenvector")
            check((value < 0) == (k >= 3 and radius != 0), "eigenvalue sign")
        eigenvalues[str(k)] = (2-k)*r**2
    check(eigenvalues["3"] == F(-9, 64) and 2*eigenvalues["3"] == F(-9, 32),
          "tripod eigenvalue and defect")
    return eigenvalues


def quadratic_mul(u, v, d=5):
    a, b = u
    c, e = v
    return a*c + d*b*e, a*e + b*c


def shifts():
    # Coefficients in ascending order, reduced modulo x^m - x - 1.
    def multiply(p, q):
        m = len(p)
        out = [0]*(2*m-1)
        for i, a in enumerate(p):
            for j, b in enumerate(q):
                out[i+j] += a*b
        for j in range(2*m-2, m-1, -1):
            out[j-m] += out[j]
            out[j-m+1] += out[j]
        return tuple(out[:m])

    for m in range(2, 13):
        one = (1,) + (0,)*(m-1)
        x = (0, 1) + (0,)*(m-2)
        inv = (-1,) + (0,)*(m-2) + (1,)
        check(multiply(x, inv) == one, "inverse in quotient")
        pos, neg = [one], [one]
        for _ in range(max(m, 7)):
            pos.append(multiply(pos[-1], x))
            neg.append(multiply(neg[-1], inv))
        check(pos[m] == tuple(a+b for a, b in zip(x, one, strict=True)), "shift")
        check(tuple(a+b for a, b in zip(neg[m-1], neg[m], strict=True)) == one,
              "complementary powers")
        if m == 3:
            check(tuple(2*a-b for a, b in zip(pos[5], pos[7], strict=True)) == one,
                  "plastic polynomial")
            check(tuple(a+b for a, b in zip(pos[2], neg[5], strict=True)) == (2, 0, 0),
                  "plastic carry")
    silver_inv = (-1, 1)
    check(quadratic_mul((1, 1), silver_inv, 2) == (1, 0), "silver inverse")
    square = quadratic_mul(silver_inv, silver_inv, 2)
    total = tuple(a+b for a, b in zip(silver_inv, square, strict=True))
    check(total == (2, -1) != (1, 0), "silver obstruction")
    return dict(degrees=list(range(2, 13)), silver_sum=total)


def recall():
    def within(r, p, q):
        return r <= p+q or (r-p-q)**2 <= 4*p*q

    caps = [2*t**2 for t in (F(1, 2), F(3, 20))]
    check(caps == [F(1, 2), F(9, 200)] and all(not within(1, p, 0) for p in caps),
          "zero drift cannot reach unit target")
    check(within(1, F(5, 8), F(1, 16)) and (1-F(1, 4))**2 == F(9, 16) <= F(5, 8),
          "ridge budget")
    tested = 0
    for x, y in (((1, 0, 0), (0, 0, 1)), ((1, 0, 0), (0, 1, 1)),
                 ((1, 1, 0), (1, -1, 1)), ((0, 0, 0), (1, 0, 1))):
        check(dot(x, y) == 0, "orthogonal split")
        key = tuple(a+b for a, b in zip(x, y, strict=True))
        for v in product((-1, 0, 1), repeat=6):
            w = (v[:3], v[3:])
            r, u, t = apply(w, key), apply(w, x), apply(w, y)
            p, q = norm2(w)*dot(y, y), dot(u, u)
            check(dot(t, t) <= p and dot(u, t)**2 <= q*dot(t, t), "Cauchy bounds")
            check(within(dot(r, r), p, q), "squared recall")
            tested += 1
    return dict(squared_reach=caps, edits=tested)


def quaternions():
    # Four times each coordinate in the basis (1, sqrt(5)).
    zero = (0, 0)
    signs = (-1, 1)
    axes = {tuple((s*x, 0) for x in row) for row in scale(4, eye(4)) for s in signs}
    octahedron = {p for p in axes if p[0] == zero}
    tetra = axes | {tuple((2*s, 0) for s in v) for v in product(signs, repeat=4)}
    icosa = set(tetra)
    for perm in permutations(range(4)):
        if sum(i > j for i, j in combinations(perm, 2)) % 2:
            continue
        for a, b, c in product(signs, repeat=3):
            v = (zero, (2*a, 0), (b, b), (-c, c))
            icosa.add(tuple(v[i] for i in perm))
    check((len(octahedron), len(tetra), len(icosa)) == (6, 24, 120), "vertex counts")

    def hamilton(u, v):
        # i*j = k, j*k = i, k*i = j, with signs reversed in the other order.
        result = [[0, 0] for _ in range(4)]
        for i, a in enumerate(u):
            for j, b in enumerate(v):
                sign = 1 if not i or not j or j == i % 3 + 1 else -1
                for t, coeff in enumerate(quadratic_mul(a, b)):
                    result[i ^ j][t] += sign*coeff
        check(all(x % 4 == 0 for pair in result for x in pair), "product scale")
        return tuple((a//4, b//4) for a, b in result)

    unit = ((4, 0), zero, zero, zero)
    minus_unit = ((-4, 0), zero, zero, zero)
    for group in (tetra, icosa):
        check(all(hamilton(p, q) in group for p in group for q in group), "closure")
        check({p for p in group if hamilton(p, p) == unit} == {unit, minus_unit},
              "quaternion square roots of unity")

    def distance2(p, q):
        a = b = 0
        for (x, y), (u, v) in zip(p, q, strict=True):
            a += (x-u)**2 + 5*(y-v)**2
            b += 2*(x-u)*(y-v)
        return F(a, 16), F(b, 16)

    results = {}
    for name, points, counts, expected in (
            ("Oct", octahedron, (1, 4), F(27, 4)),
            ("2T", tetra, (1, 6, 8, 8), F(167)),
            ("2I", icosa, (1, 12, 12, 12, 12, 20, 20, 30), F(5395))):
        reference = None
        for p in points:
            check(distance2(p, (zero,)*4) == (1, 0), "unit quaternion")
            shells = Counter(distance2(p, q) for q in points if p != q)
            if reference is None:
                reference = shells
            check(shells == reference and sorted(shells.values()) == list(counts),
                  "distance shells at every vertex")
            real = radical = 0
            for (a, b), n in shells.items():
                denominator = a*a - 5*b*b
                real += n*a / denominator
                radical -= n*b / denominator
            check(radical == 0 and real*len(points) / 2 == expected, "Riesz energy")
        results[name] = dict(per_vertex=real, energy=expected, radical=radical)
    return results


def encode(value):
    if isinstance(value, F):
        return str(value)
    raise TypeError(type(value).__name__)


if __name__ == "__main__":
    results = dict(tripod=tripod(), permutations=permutations5(), wy=blocks(),
                   edits=edits(), packing=packing(), greedy=greedy(),
                   eigenvalues=star_geometry(), powers=shifts(), recall=recall(),
                   energies=quaternions())
    print(json.dumps(results, default=encode, sort_keys=True, separators=(",", ":")))
