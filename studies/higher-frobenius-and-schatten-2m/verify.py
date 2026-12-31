"""Independent finite checks with integer and rational arithmetic."""
from collections import Counter
from fractions import Fraction
from functools import reduce
from itertools import combinations, product
from math import comb, prod


totals = Counter()


def check(group, condition, detail=()):
    if not condition:
        raise ArithmeticError((group, detail))
    totals[group] += 1


def negative(condition, name):
    check("negative", condition, name)


def polynomial(a, x):
    return sum(c * x**j for j, c in enumerate(a))


def formal(a, p):
    return a[1] % p != 0 and all(j * a[j] % p == 0 for j in range(2, len(a)))


def root_free(a, p):
    return all(polynomial(a, x) % p != 0 for x in range(p))


def expand(b, c, p):
    a = [0] * (p * (len(b) - 1) + 1)
    a[1] = c
    a[::p] = b
    return a


def formula(p, k):
    return sum((-1)**j * comb(p, j) * p**max(0, k + 1 - j) for j in range(p + 1))


def fields():
    for p, k in [(2, 1), (2, 2), (2, 5), (3, 1), (3, 2), (3, 3), (5, 1)]:
        count = 0
        for a in product(range(p), repeat=k*p + 1):
            direct = formal(a, p) and root_free(a, p)
            sparse = all(not v for i, v in enumerate(a) if i != 1 and i % p)
            reduced = a[1] != 0 and sparse and all(
                (polynomial(a[::p], x) + a[1]*x) % p for x in range(p))
            check("ambient", direct == reduced, (p, k, a))
            count += direct
        check("density", count == (p - 1) * formula(p, k))
        print(f"p={p} k={k} classes={count}/{p**(k*p+1)}")
    for p, k in [(2, 7), (3, 5), (5, 2), (5, 3), (5, 4), (5, 5), (7, 3), (11, 2)]:
        # A histogram of forbidden constants avoids the inclusion-exclusion recurrence.
        for c in range(1, p):
            count = top = 0
            for b in product(range(p), repeat=k):
                bad = {(-x*c - x*polynomial(b, x)) % p for x in range(p)}
                count += p - len(bad)
                if b[-1]:
                    top += p - len(bad)
                a = expand((1, *b), c, p)
                check("tower", root_free(a, p) == (1 not in bad), (p, k, c, b))
            check("density", count == formula(p, k))
            check("full_degree", top == count - formula(p, k-1))
            if k+1 >= p:
                check("saturated", count == (p-1)**p * p**(k+1-p))
    good = expand([1, 0, 1], 1, 5)
    bad = expand([1, 3, -2], 1, 5)
    negative(sum(good[5::5]) == sum(bad[5::5]) != -1 and root_free(good, 5)
             and not root_free(bad, 5), "same coefficient sum")
    negative(not root_free(expand([1, 0, -1], 1, 5), 5), "sum cancels but a root remains")
    # Add (x^3-x)^2 to 1+x-x^3. Its derivative vanishes as a function.
    a = [1, 1, 1, -1, -2, 0, 1]
    derivative = [j*v for j, v in enumerate(a) if j]
    negative(root_free(a, 3) and not formal(a, 3) and
             all(polynomial(derivative, x) % 3 == 1 for x in range(3)), "pointwise derivative")
    negative(formula(5, 2) == 44 and formula(5, 2) != Fraction(4**5, 5**2),
             "premature independence")


def valuation(x, p):
    if not x:
        raise ValueError("zero has no finite valuation")
    v = 0
    while x % p == 0:
        v += 1
        x //= p
    return v


def determinant(rows):
    a = [list(map(Fraction, row)) for row in rows]
    det = Fraction(1)
    for i in range(len(a)):
        j = next((j for j in range(i, len(a)) if a[j][i]), None)
        if j is None:
            return 0
        if i != j:
            a[i], a[j] = a[j], a[i]
            det = -det
        det *= a[i][i]
        for j in range(i+1, len(a)):
            ratio = Fraction(a[j][i], a[i][i])
            a[j] = [u - ratio*v for u, v in zip(a[j], a[i])]
    check("integral", det.denominator == 1)
    return det.numerator


def alternant(nodes, values):
    d = len(nodes) - 1
    det = determinant([[x**j for j in range(d)] + [y] for x, y in zip(nodes, values)])
    vand = prod(y-x for x, y in combinations(nodes, 2))
    if vand:
        dd = sum(Fraction(y, prod(x-z for z in nodes if z != x)) for x, y in zip(nodes, values))
        check("interpolation", det == vand * dd and dd.denominator == 1)
    else:
        check("collision", det == 0)
    return det, vand


def determinants():
    for p, k in [(2, 2), (2, 4), (3, 2), (3, 3), (5, 2), (5, 3), (7, 2)]:
        d = p*k
        nodes = [(-1)**i * (p*i + 1) for i in range(d+1)]
        for top in (0, 1, -1, p, p*p):
            a = [(-1)**i * (2*i+3) for i in range(d)] + [top]
            det, vand = alternant(nodes, [polynomial(a, x) for x in nodes])
            check("det", det == top*vand)
            if top:
                check("valuation", valuation(det, p) == valuation(vand, p) + valuation(top, p))
            else:
                negative(not det and vand != 0, ("missing leading term", p, k))
            for shift in (0, 3):
                values = [p**shift * ((p+1)*polynomial(a, x) + p*x**(d+2)) for x in nodes]
                actual, _ = alternant(nodes, values)
                cut = p**(shift+valuation(vand, p))
                check("perturbation", actual % cut == 0 and
                      (actual % (p*cut) != 0) == (top % p != 0))
        alternant(nodes[:-1] + [nodes[0]], [x**d for x in nodes[:-1] + [nodes[0]]])
    base = list(range(7))
    for top in (2, 3):
        a = expand([1, 1 if top == 2 else 2, top], 1, 3)
        check("boundary", formal(a, 3) and root_free(a, 3))
        det, vand = alternant(base, [polynomial(a, x) for x in base])
        check("boundary", valuation(det, 3) == valuation(vand, 3) + (top == 3))
        if top == 3:
            negative(det % (3*vand) == 0, "admissible nonunit top")


def leaf(p, a, r, m, e, delta):
    def evaluate(x, modulus):
        y = x
        for _ in range(m*p**e):
            y = (y+p**r*(polynomial(a, y) + p*polynomial(delta, y))) % modulus
        return (y-x) % modulus
    return evaluate


def node(left, right):
    def evaluate(x, modulus):
        return (left(x + right(x, modulus), modulus) - left(x, modulus)) % modulus
    return evaluate


def cosets(p, w, fn, digits):
    # Exhaust the actual image, then invert each target by searching the next digit.
    size = p**digits
    step = p**(w+1)
    modulus = step*size
    for u in range(p):
        table = [fn(u+p*z, modulus) for z in range(size)]
        expected = {table[0] % step + j*step for j in range(size)}
        check("cosets", set(table) == expected)
        for i, j in combinations(range(size), 2):
            check("isometry", valuation(table[i]-table[j], p) == w+1+valuation(i-j, p))
        for z, target in enumerate(table):
            a = 0
            for level in range(digits):
                options = [a+j*p**level for j in range(p)]
                hits = [b for b in options if (table[b]-target) % (step*p**(level+1)) == 0]
                check("digits", len(hits) == 1)
                a = hits[0]
            check("lifts", a == z)
        negative((table[0]+1) % modulus not in table, "incompatible target")


def trees():
    for p, b in [(2, [1, 0, 1]), (3, [1, 1, 2]), (5, [1, 0, 1])]:
        a = expand(b, 1, p)
        d = len(a)-1
        bad = expand([1, -1, p], 1, p)
        r = 2 if p == 2 else 1
        m = p-1
        A = leaf(p, bad, r, m, 1, [0, 2, -1])
        B = leaf(p, [m*v for v in a], r+1, 1, 0, [1])
        C = leaf(p, a, r, 1, 0, [-1, 2])
        for fn, tail, unit in [(node(A, node(B, C)), a, m*m),
                               (node(node(A, B), C), a, m*m),
                               (node(C, node(A, B)), [m*v for v in a], m),
                               (node(B, node(C, A)), bad, m*m)]:
            w = 3*r+2
            for x in range(-p, 2*p):
                actual = fn(x, p**(w+1))
                check("tree", (actual-p**w*unit*polynomial(tail, x)) % p**(w+1) == 0)
            nodes = list(range(-1, d))
            v = sum(valuation(y-x, p) for x, y in combinations(nodes, 2))
            # A multiple of V preserves integrality of divided differences after reduction.
            modulus = p**(w+2) * prod(y-x for x, y in combinations(nodes, 2))
            det, _ = alternant(nodes, [fn(x, modulus) for x in nodes])
            check("tree_det", det % p**(w+v) == 0 and
                  (det % p**(w+v+1) != 0) == (tail[-1] % p != 0))
            cosets(p, w, fn, 2)
        cosets(p, 0, lambda x, modulus: polynomial(a, x) % modulus, 3)
    a = expand([1, 0, 1], 1, 5)
    check("witness", [z for z in range(625) if (polynomial(a, 1+5*z)-8) % 3125 == 0] == [116])
    low = leaf(2, [1, 1, 0, 0, 1], 1, 1, 1, [])
    negative(low(0, 8) == 0, "dyadic depth one")
    negative(len({(1+(3*z)**3) % 9 for z in range(3)}) == 1, "nonunit slope")


def transpose(a):
    return tuple(zip(*a, strict=True))


def mul(a, b):
    cols = transpose(b)
    return tuple(tuple(sum(x*y for x, y in zip(row, col, strict=True))
                       for col in cols) for row in a)


def scale(c, a):
    return tuple(tuple(c*x for x in row) for row in a)


def trace(a):
    return sum(row[i] for i, row in enumerate(a))


def gram(a):
    return mul(transpose(a), a)


def moment(a, q):
    # A left-associated product, independent of dyadic contraction.
    return trace(reduce(mul, [gram(a)] * (q//2)))


def aligned(a, b):
    pairs = [(x, y) for row, col in zip(a, transpose(b), strict=True)
             for x, y in zip(row, col, strict=True)]
    return all(x*v == u*y for (x, y), (u, v) in combinations(pairs, 2))


def equality_test(edges):
    q = len(edges)
    if q == 2:
        return aligned(*edges)
    if any(not any(map(any, a)) for a in edges):
        return True
    pairs = list(zip(edges[::2], edges[1::2], strict=True))
    return (equality_test([mul(a, b) for a, b in pairs])
            and all(equality_test([gram(a), gram(transpose(b))] * (q//4))
                    for a, b in pairs))


def cycle(edges, weights, t, tight=None):
    q = len(edges)
    tr = trace(reduce(mul, edges))
    vals = [moment(a, q) for a in edges]
    rhs = prod(vals)
    check("holder", tr**q <= rhs)
    check("equality", (tr**q == rhs) == equality_test(edges))
    if tight is not None:
        check("sharp", (tr**q == rhs) == tight)
    for a, b in zip(edges, edges[1:] + edges[:1], strict=True):
        check("pair", moment(mul(a, b), q)**2 <= moment(a, 2*q)*moment(b, 2*q))
    check("amgm", q*abs(tr) <= sum(vals))
    check("amgm_eq", (q*abs(tr) == sum(vals)) == (tr**q == rhs and len(set(vals)) == 1))
    weighted = [x*w for x, w in zip(vals, weights, strict=True)]
    check("weights", 0 <= t**q <= prod(weights))
    check("weighted", q*t*abs(tr) <= sum(weighted))
    expected = len(set(weighted)) == 1 and (
        not prod(weighted) or (t**q == prod(weights) and tr**q == rhs))
    check("weighted_eq", (q*t*abs(tr) == sum(weighted)) == expected)
    if all(x >= 0 for a in edges for row in a for x in row):
        check("positive", tr >= 0)
    return tr


def matrix(n, r, seed):
    return tuple(tuple(((i+2)*(j+3)*(seed+1)+2*i-j+seed**2) % 7-3
                       for j in range(r)) for i in range(n))


def matrix_cases():
    binary = [((a, b), (c, d)) for a, b, c, d in product(range(2), repeat=4)]
    for edges in product(binary, repeat=2):
        cycle(list(edges), [1, 1], 1)
    for edges in product(binary[::3], repeat=4):
        cycle(list(edges), [1, 4, 4, 1], 2)
    for q in (2, 4, 8, 16, 32):
        for seed in range(10):
            dims = [1+(i+seed*i+seed) % 4 for i in range(q)]
            edges = [matrix(dims[i], dims[(i+1) % q], seed+i) for i in range(q)]
            cycle(edges, [1, 9]*(q//2), 3)
            factors = [matrix(1+i%3, 3, seed+i) for i in range(q)]
            gr = [gram(a) for a in factors]
            tr = cycle(gr, [2]*q, 1)
            check("factorised", tr**q <= prod(moment(a, 2*q) for a in factors))
            a = matrix(4, 3, seed)
            z = tuple(tuple(4*x - sum(row[j] for row in a)
                            for j, x in enumerate(line)) for line in a)
            check("centred", moment(z, 2)**(q//2) <= 3**(q//2-1)*moment(z, q))
        a = ((1, -2, 3), (4, 1, 0))
        tr = cycle([a, transpose(a)]*(q//2), [1]*q, 1, True)
        check("sharp", tr == moment(a, q))
        scaled = [a, scale(-2, transpose(a))]*(q//2)
        tr = cycle(scaled, [2**q, 1]*(q//2), 2**(q//2), True)
        check("weighted_sharp", abs(tr)*2**(q//2) == moment(a, q)*2**q)
        cycle([a, scale(0, transpose(a))]*(q//2), [0, 1]*(q//2), 0, True)
        cycle([a, transpose(a)]*(q//2), [0]*q, 0, True)
        # A rank-one telescoping cycle with several different intermediate sizes.
        vectors = [tuple(range(1, i % 4 + 2)) for i in range(q)]
        edges = [tuple(tuple(x*y for y in vectors[(i+1) % q]) for x in vectors[i])
                 for i in range(q)]
        cycle(edges, [1]*q, 1, True)
        for t in (1, 2):
            plus = ((1+t, 1-t), (1-t, 1+t))
            minus = ((1-t, 1+t), (1+t, 1-t))
            tr = cycle([plus]*(q-1)+[minus], [1]*q, 1)
            check("split", tr == 2**q-(2*t)**q)
            if t == 2:
                negative(tr < 0, "signed balanced cycle")
                if q == 8:
                    negative(tr == -65280, "signed octagon")
            else:
                check("boundary", tr == 0)
        ident = ((1, 0), (0, 1))
        rot = ((0, -1), (1, 0))
        negative(cycle([rot]+[ident]*(q-1), [1]*q, 1, False) == 0,
                 "equal edge moments do not imply equality")
    factors = [((1, 0),), ((1, 1),), ((1, -2),), ((1, 0),)]
    negative(cycle([gram(a) for a in factors], [1]*4, 1) == -1, "Gram trace")
    negative(4*2 > sum([1]*4), "weight product hypothesis")
    negative(2**8 > prod(moment(((1, 0), (0, 1)), 8) for _ in range(4)),
             "wrong cycle length")


def main():
    fields()
    determinants()
    trees()
    matrix_cases()
    print(" ".join(f"{k}={v}" for k, v in sorted(totals.items())))
    print(f"PASS checks={sum(totals.values())} negative_controls={totals['negative']}")


if __name__ == "__main__":
    main()
