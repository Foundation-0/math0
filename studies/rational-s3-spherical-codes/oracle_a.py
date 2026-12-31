"""Direct monomial, integer Gram and quadratic-field checks."""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from math import prod
from pathlib import Path

BASE = Path(__file__).resolve().parent
UNIT = 10**6


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def read(name):
    return [tuple(map(int, line.split())) for line in
            (BASE / name).read_text(encoding="ascii").splitlines()]


def inner(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def audit(c, n, r, cap):
    require(len(c) == n and all(len(x) == 4 for x in c), "dimensions")
    for x in c:
        require(inner(x, x) == r, "norm")
    dots = []
    for x, y in combinations(c, 2):
        u = inner(x, y)
        require(u <= 0 or u*u <= cap*cap, "angle")
        dots.append(u)
    require(max(dots) == cap and cap < r, "maximum")
    if n == 16:
        require(sum(x[0] for x in c) == 210, "first moment")
    else:
        for degree in range(1, 4):
            for ids in combinations_with_replacement(range(4), degree):
                t = sum(prod(x[i] for i in ids) for x in c)
                target = n*r if degree == 2 and ids[0] == ids[1] else 0
                require(4*t == target, "moment")
        require(8*sum(x[0]**4 for x in c) != n*r*r, "fourth moment")
        require(all(tuple(-a for a in x) in c for x in c), "antipodes")
    return dots


def covering(c):
    expected = {tuple(s[j]*(109 if j == k else 45) for j in range(4))
                for k in range(4) for s in product((-1, 1), repeat=4)}
    require(set(c) == expected, "signed permutations")
    # In descending absolute coordinates write the input as nonnegative
    # multiples of (1,0,0,0), (1,1,0,0), (1,1,1,0), (1,1,1,1).
    for i, j in product(range(1, 5), repeat=2):
        entry = (64+45*i)*(64+45*j) - 11858*min(i, j)
        require(entry >= 0 and (entry == 0) == (i == j == 2), "covering form")
    require(max(x[0]+x[1] for x in c) == 154, "attainment")
    require(154**2*8978 == 2*17956*5929, "covering fraction")
    require(sign((4*5929-8978, -8978)) > 0, "covering gap")


# Coordinates a + b*phi, where phi^2 = 1 + phi.
def times(x, y):
    a, b = x
    c, d = y
    return a*c+b*d, a*d+b*c+b*d


def sign(q):
    a, b = q
    a = 2*a+b
    if a*b >= 0:
        return (a+b > 0) - (a+b < 0)
    t = a*a-5*b*b
    return ((t > 0) - (t < 0)) * (1 if a > 0 else -1)


def floor_ok(i, k, price):
    a, b = classes[i]
    w = (1, 0)
    for _ in range(k):
        w = times(w, (4-a, -b))
    def residual(n):
        return sign((UNIT*2**k-n*w[0], -n*w[1]))
    return residual(price) >= 0 and residual(price+1) < 0


classes = [(-4, 0), (0, -2), (-2, 0), (2, -2), (0, 0),
           (-2, 2), (2, 0), (0, 2), (4, 0)]


def polynomials(label):
    a, b = classes[label]
    z = (a//2, b//2)
    previous, current = (0, 0), (1, 0)
    terms = []
    for k in range(1, 6):
        u, v = times(z, current)
        previous, current = current, (u-previous[0], v-previous[1])
        if k <= 2:
            terms.append(500*current[0]+809*current[1])
        else:
            require(current[1] == 0, "irrational character")
            terms.append(current[0])
    return tuple(terms)


table = [polynomials(i) for i in range(9)]


def factors():
    data = read("factors.txt")
    require(len(data) == 65, "factor rows")
    widths = [8, 18, 16, 25, 36]
    for row, width in zip(data[:5], widths, strict=True):
        require(len(row) == width+1 and min(row) > 0, "diagonal weights")
    roots = []
    for row in data[5:]:
        require(len(row) == 8+sum(widths), "coordinate count")
        roots.append(tuple(zip(row[:8:2], row[1:8:2], strict=True)))
    all_roots = set(roots) | {tuple((-a, -b) for a, b in x) for x in roots}
    basis = [(0, 0), (1, 0), (0, 1), (-1, 1)]
    expected = set()
    for p in permutations(range(4)):
        if sum(i > j for i, j in combinations(p, 2)) % 2 == 0:
            for s in product((-1, 1), repeat=4):
                expected.add(tuple(tuple(s[j]*u for u in basis[p[j]]) for j in range(4)))
    short = {tuple((a, 0) for a in x) for x in product((-1, 1), repeat=4)}
    short.update(tuple((s*int(i == j), 0) for i in range(4))
                 for s in (-2, 2) for j in range(4))
    require(all_roots == expected | short and len(all_roots) == 120, "600-cell")
    for x, y in product(all_roots, repeat=2):
        xy = list(map(times, x, y))
        v = tuple(map(sum, zip(*xy)))
        require(v in classes and (v == (4, 0)) == (x == y), "root distance")
        require(x == y or sign((-v[0], 2-v[1])) >= 0, "omitted vertex")
        if x in short and y in short:
            require(classes.index(v) % 2 == 0, "24-cell domain")
    for i, x in enumerate(roots):
        for j, y in enumerate(roots):
            label = classes.index(tuple(map(sum, zip(*map(times, x, y)))))
            start = 8
            for k, width in enumerate(widths):
                scale, *w = data[k]
                end = start+width
                left, right = data[i+5][start:end], data[j+5][start:end]
                val = sum(a*b*c for a, b, c in zip(left, right, w, strict=True))
                require(val == scale*table[label][k], "Gram factorization")
                require(table[8-label][k] == (-1)**(k+1)*table[label][k], "parity")
                start = end


def duals():
    result = {}
    for line in read("duals.txt"):
        k, restricted, *rest = line
        fees = rest[:8]
        scale, offset, *coeff = rest[8:]
        require(scale > 0 and min(coeff) >= 0 and len(coeff) == 5, "dual signs")
        for i, fee in enumerate(fees):
            require(floor_ok(i, k, fee), "wrong floor")
            if not restricted or i % 2 == 0:
                require(offset+inner(coeff, table[i]) <= scale*fee, "minorant")
        result[k, restricted] = (scale, offset, offset+inner(coeff, table[8]))
    keys = {(k, f) for k in range(1, 5) for f in (0, 1)} | {(8, 0)}
    require(set(result) == keys and len(read("duals.txt")) == 9, "dual inventory")
    return result


def contacts():
    for cutoff, scale, offset, coeff, tests in (
            (6, 3000, 2000, (7, 7, 2000, 500, 0), [(16, 10)]),
            (7, 1183962, 139750, (500, 559, 250000, 139750, 62519),
             [(32, 24), (64, 290)])):
        limits = [0]*cutoff + ([1, 6] if cutoff == 6 else [1])
        values = [offset+inner(coeff, t) for t in table]
        require(all(v <= scale*p for v, p in zip(values[:8], limits, strict=True)),
                "close pair minorant")
        for n, target in tests:
            require(n*(offset*n-values[8]) > target*scale, "edge count")


def main():
    factors()
    contacts()
    proofs = duals()
    p = read("points.txt")
    for n, c, r, cap in [(16, p[:16], 5832225, 2288978), (32, p[16:48], 121, 78),
                         (64, p[48:], 17956, 13906)]:
        dots = audit(c, n, r, cap)
        require(2*cap < r if n == 16 else sign((2*cap, -r)) < 0, "separation")
        if n == 64:
            covering(c)
        bad = c.copy()
        bad[0] = (bad[0][0]+1, *bad[0][1:])
        try:
            audit(bad, n, r, cap)
        except ValueError as exc:
            require(str(exc) == "norm", "tamper diagnosis")
        else:
            raise ValueError("accepted mutation")
        print(n, len(dots), cap, r, "tamper rejected")
        for k in range(1, 5) if n != 16 else (1, 2, 3, 4, 8):
            den, a, b = proofs[k, int(n == 16 and k < 8)]
            bound = n*(n*a-b)//(2*den)
            terms = [Fraction(r, 2*(r-u))**k for u in dots]
            up = sum(-((-v*UNIT)//1) for v in terms)
            require(sum(terms)*UNIT <= up < bound, "energy comparison")
            print(n, 2*k, up, bound)


if __name__ == "__main__":
    main()
