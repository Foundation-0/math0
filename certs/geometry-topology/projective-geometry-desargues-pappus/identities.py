"""Small sparse polynomial certificates over Z. No evaluation at random points."""

from itertools import permutations


class Polynomial:
    """Sorted tuples of variable names index the nonzero coefficients."""

    def __init__(self, terms):
        self.terms = {m: v for m, v in terms.items() if v}

    def __add__(self, other):
        terms = self.terms.copy()
        for m, c in polynomial(other).terms.items():
            terms[m] = terms.get(m, 0) + c
        return Polynomial(terms)

    __radd__ = __add__

    def __neg__(self):
        return Polynomial({m: -c for m, c in self.terms.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        terms = {}
        right = polynomial(other)
        for a, x in self.terms.items():
            for b, y in right.terms.items():
                key = tuple(sorted(a+b))
                terms[key] = terms.get(key, 0) + x*y
        return Polynomial(terms)

    __rmul__ = __mul__

    def __eq__(self, other):
        return self.terms == polynomial(other).terms


def polynomial(x):
    return x if isinstance(x, Polynomial) else Polynomial({(): x})


def variables(prefix, count):
    return tuple(Polynomial({(prefix + str(i),): 1}) for i in range(count))


def check(condition, name):
    if not condition:
        raise ArithmeticError("identity failed: " + name)


def wedge(a, b):
    return tuple(a[i-2]*b[i-1] - a[i-1]*b[i-2] for i in range(3))


def dot(u, v):
    return sum(x*y for x, y in zip(u, v))


def apply(matrix, vector):
    return tuple(dot(row, vector) for row in matrix)


def det(a, b, c):
    return dot(a, wedge(b, c))


def cofactors(rows):
    return tuple(wedge(rows[i-2], rows[i-1]) for i in range(3))


def duality():
    h = tuple(variables(i, 3) for i in "hjk")
    a, b, c = (variables(i, 3) for i in "abc")
    u, v, w = (apply(h, p) for p in (a, b, c))
    co = cofactors(h)
    check(wedge(u, v) == apply(co, wedge(a, b)), "join covariance")
    check(dot(u, apply(co, c)) == det(*h)*dot(a, c), "incidence covariance")
    check(det(u, v, w) == det(*h)*det(a, b, c), "determinant covariance")
    check(wedge(wedge(a, b), wedge(a, c)) == tuple(det(a, b, c)*x for x in a),
          "join-meet duality")


def bracket(u, v):
    return u[0]*v[1] - u[1]*v[0]


def pair(a, b, c, d):
    return bracket(a, c)*bracket(b, d), bracket(b, c)*bracket(a, d)


def cross_ratios():
    g = variables("u", 2), variables("v", 2)
    points = [variables(i, 2) for i in "abcd"]
    transformed = pair(*(apply(g, p) for p in points))
    delta = bracket(*g)
    check(transformed == tuple(delta*delta*q for q in pair(*points)), "basis invariance")

    # Identify the six rational functions by cross multiplication in Z[t].
    t, = variables("t", 1)
    forms = [(t, 1), (1-t, 1), (1, t), (1, 1-t), (t-1, t), (t, t-1)]
    standard = [(1, 0), (0, 1), (1, 1), (t, 1)]
    fibers = [set() for _ in forms]
    for p in permutations(range(4)):
        n, d = pair(*(standard[i] for i in p))
        matches = [i for i, (u, v) in enumerate(forms) if n*v == d*u]
        check(d != 0 and len(matches) == 1, "unique rational function")
        fibers[matches[0]].add(p)
    klein = {(0,1,2,3), (1,0,3,2), (2,3,0,1), (3,2,1,0)}
    check(fibers[0] == klein, "Klein four kernel")
    for fiber in fibers:
        p = min(fiber)
        check(fiber == {tuple(p[i] for i in k) for k in klein}, "Klein four coset")


def harmonic():
    s, t = variables("s", 2)
    a, b, e = (1, 0, 0), (0, 1, 0), (0, 0, 1)
    c, f = (s, t, 0), (s, t, 1)
    m = wedge(wedge(a, e), wedge(b, f))
    n = wedge(wedge(a, f), wedge(b, e))
    d = wedge(wedge(a, b), wedge(m, n))
    top, bottom = pair(a, b, c, d)
    check(top == -bottom and bottom != 0, "harmonic conjugate")
    third = wedge(wedge(e, f), wedge(m, n))
    check(det(a, b, third) in (2*s*t, -2*s*t), "quadrangle determinant")


def desargues():
    first = tuple(variables(i, 3) for i in "abc")
    second = tuple(variables(i, 3) for i in "def")
    rays = [wedge(p, q) for p, q in zip(first, second)]
    meets = [wedge(l, m) for l, m in zip(cofactors(first), cofactors(second))]
    lhs = det(*meets)
    rhs = det(*first)*det(*second)*det(*rays)
    check(lhs != 0 and lhs == rhs, "Desargues in both directions")
    return len(lhs.terms)


def pappus():
    x, y = variables("x", 3), variables("y", 3)
    first, second = [(1, 0, t) for t in x], [(0, 1, t) for t in y]
    points = []
    for i, j in ((0, 1), (1, 2), (2, 0)):
        p = wedge(wedge(first[i], second[j]), wedge(second[i], first[j]))
        check(p == (y[j]-y[i], x[j]-x[i], x[j]*y[j]-x[i]*y[i]), "Pappus meet")
        points.append(p)
    check(all(sum(row) == 0 for row in zip(*points)), "Pappus telescoping")
    check(det(*points) == 0, "Pappus collinearity")


if __name__ == "__main__":
    duality()
    cross_ratios()
    harmonic()
    pappus()
    terms = desargues()
    print(f"Polynomial identities PASS Desargues_terms={terms} S4_cosets=6")
