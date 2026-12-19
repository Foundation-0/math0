"""Check Section 4-5 Singer fiber-product counts, including characteristic two."""
from itertools import combinations, product
from math import isqrt
from fractions import Fraction


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


class Field:
    """Prime field or binary field K represented by polynomial bits."""

    def __init__(self, q):
        self.q = q
        self.poly = {8: 11, 16: 19, 32: 37}.get(q)
        if self.poly is None:
            check(q > 1 and all(q % d for d in range(2, isqrt(q)+1)), "prime")
        self.inverse = {}
        for x in range(1, q):
            choices = [y for y in range(1, q) if self.mul(x, y) == 1]
            check(len(choices) == 1, "base field")
            self.inverse[x] = choices[0]

    def add(self, a, b):
        return (a+b) % self.q if self.poly is None else a ^ b

    def sub(self, a, b):
        return (a-b) % self.q if self.poly is None else a ^ b

    def mul(self, *args):
        a = 1
        for b in args:
            if self.poly is None:
                a = a*b % self.q
            else:
                c = 0
                while b:
                    if b & 1:
                        c ^= a
                    b >>= 1
                    a <<= 1
                    if a & self.q:
                        a ^= self.poly
                a = c
        return a

    def project(self, vector):
        d = next(x for x in vector if x)
        return tuple(self.mul(x, self.inverse[d]) for x in vector)


def cubic(k):
    # Trial w^3 = a+bw+cw^2, checking projective order of w.
    q = k.q
    m = q*q+q+1
    for a, b, c in product(range(1, q), range(q), range(q)):
        if any(k.mul(t,t,t) == k.add(a, k.add(k.mul(b,t), k.mul(c,t,t)))
               for t in range(q)):
            continue
        def times_w(v):
            x, y, z = v
            return k.mul(a,z), k.add(x, k.mul(b,z)), k.add(y, k.mul(c,z))
        v = (1, 0, 0)
        points = []
        for _ in range(m):
            points.append(v)
            v = times_w(v)
            if v[1:] == (0, 0):
                break
        if len(points) == m:
            check(len({k.project(v) for v in points}) == m, "projective order")
            return m, points, times_w
    raise ArithmeticError("no projective generator")


def coefficients(k, x, y):
    # Discriminant of the binary quadratic represented by x+t y.
    mul, sub, add = k.mul, k.sub, k.add
    two = add(1, 1)
    four = add(two, two)

    def delta(v):
        return sub(mul(v[1],v[1]), mul(four,v[0],v[2]))
    mid = sub(mul(two,x[1],y[1]), mul(four,add(mul(x[0],y[2]), mul(x[2],y[0]))))
    return delta(x), mid, delta(y)


def disjoint(k, f, g):
    # Homogeneous resultant by a Sylvester rank test including infinity.
    rows = [list(f)+[0], [0]+list(f), list(g)+[0], [0]+list(g)]
    for i in range(4):
        pivot = next((j for j in range(i, 4) if rows[j][i]), None)
        if pivot is None:
            return False
        rows[i], rows[pivot] = rows[pivot], rows[i]
        for j in range(i+1, 4):
            factor = k.mul(rows[j][i], k.inverse[rows[i][i]])
            rows[j] = [k.sub(u, k.mul(v, factor)) for u, v in zip(rows[j], rows[i])]
    return True


def paths(m, d, a, partners, start):
    # Work with fixed a and choose the lift of every point relative to start.
    lift = {x: start + (x-start) % m for x in d}
    valid = {x for x in d if lift[x] > a}
    initial = [0, 0, 0]
    for x in valid:
        term = x
        mult = 1 if partners[x][0] == x else 2
        for j in range(3):
            y, z = partners[term]
            if y not in valid or z not in valid or lift[term]+lift[y] != lift[z]+a:
                break
            initial[j] += Fraction(1, mult)
            term = z
    vertices = sorted(lift[x] for x in valid)
    edges = []
    for i, x in enumerate(vertices):
        for y in vertices[i:]:
            if x+y-a in vertices:
                edges.append((x, y, x+y-a))
    arrows = [(u,v) for u,v in product(edges, repeat=2) if u[2] in v[:2]]
    length_two = sum(u[1] == v[0] for u,v in product(arrows, repeat=2))
    check(initial == [len(edges),len(arrows),length_two], "ordered path counts")
    # Independent computation of a maximum matching by leaf removal.
    remaining = set(edges)
    size = 0
    while remaining:
        for e in sorted(remaining):
            neighbors = {f for f in remaining if f != e and set(e) & set(f)}
            if len(neighbors) <= 1:
                remaining.remove(e)
                remaining -= neighbors
                size += len(neighbors)
                break
        else:
            raise ValueError("cycle in test forest")
    check(4*size >= 2*len(arrows)-length_two, "matching estimate")
    return length_two


def test(q):
    k = Field(q)
    m, points, times_w = cubic(k)
    d = [i for i, v in enumerate(points) if not v[2]]
    check(len(d) == q+1, "line size")
    pair = {(y-z) % m: (y,z) for y, z in product(d, repeat=2) if y != z}
    check(len(pair) == m-1, "perfect differences")
    good = {}
    path_count = 0
    for a, v in enumerate(points):
        if a in d:
            continue
        form = coefficients(k, v, times_w(v))
        # A nonzero form excludes the purely inseparable map.
        if not any(form):
            continue
        partners = {x: pair[(a-x) % m] for x in d}
        for start in (1, m//10, m//2):
            path_count += paths(m, d, a, partners, start)
        counts = {z: 0 for z in d}
        for x, (y,z) in partners.items():
            check(partners[y] == (x,z) and (x+y-z-a) % m == 0, "involution")
            counts[z] += 1
        for z in d:
            x, y, _ = points[z]
            disc = k.add(k.mul(form[0], x,x),
                         k.add(k.mul(form[1], x,y), k.mul(form[2], y,y)))
            check((counts[z] == 1) == (disc == 0), "ramification")
            check(0 <= counts[z] <= 2, "degree")
        good[a] = (form, counts)
        if len(good) >= 36:
            break
    num = 0
    worst = 0
    for (f, x), (g, y) in combinations(good.values(), 2):
        if disjoint(k, f, g):
            num += 1
            count = sum(x[z]*y[z] for z in d)
            err = abs(count-(q+1))
            check(err*err <= 4*q, "genus one Hasse bound")
            worst = max(worst, err)
    check(num > 0, "no test pairs")
    print("q", q, "maps", len(good), "disjoint branch pairs", num, "max error", worst, "two-step paths", path_count)


if __name__ == "__main__":
    for base in (5, 7, 8, 11, 16, 17, 31, 32):
        test(base)
    check(1-Fraction(1,4)+Fraction(1,24)-Fraction(1,192) == Fraction(151,192), "four marks")
    print("CURVE_CHECK=PASS")
