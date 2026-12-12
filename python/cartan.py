"""Named diagrams, exact inertia and a common-denominator inverse."""

from dataclasses import dataclass
from fractions import Fraction
from math import gcd, lcm


CATALOG = tuple(
    f"{family}{n}"
    for family, first, last in (("A", 1, 8), ("B", 2, 6), ("C", 2, 6), ("D", 4, 8))
    for n in range(first, last + 1)
) + ("G2", "F4", "E6", "E7", "E8", "AffA2", "AffE8", "E10")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def eye(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def dot(u, v):
    return sum(x * y for x, y in zip(u, v, strict=True))


def matvec(a, v):
    return tuple(dot(row, v) for row in a)


def product(a, b):
    cols = tuple(zip(*b, strict=True))
    return tuple(matvec(cols, row) for row in a)


def flat(a):
    return (x for row in a for x in row)


def diagram(name):
    """Return A with the coroot in the row. Node indices here start at zero."""
    n = {"AffA2": 3, "AffE8": 9}.get(name)
    if n is None:
        n = int(name[1:])
    a = [list(row) for row in eye(n)]
    for i in range(n):
        a[i][i] = 2
    if name == "AffA2":
        path, extra = [0, 1, 2, 0], []
    elif name in ("AffE8", "E10"):
        path, extra = [*range(n - 2), n - 1], [(n - 4, n - 2)]
    elif name[0] == "E":
        path, extra = [0, *range(2, n)], [(1, 3)]
    elif name[0] == "D":
        path, extra = list(range(n - 1)), [(n - 3, n - 1)]
    else:
        path, extra = list(range(n)), []
    for i, j in [*zip(path, path[1:]), *extra]:
        a[i][j] = a[j][i] = -1
    if name[0] == "B":
        a[-1][-2] = -2
    elif name[0] == "C":
        a[-2][-1] = -2
    elif name == "F4":
        a[2][1] = -2
    elif name == "G2":
        a[0][1] = -3
    return tuple(map(tuple, a))


def symmetrizer(a):
    n = len(a)
    weights = {0: Fraction(1)}
    todo = [0]
    while todo:
        i = todo.pop()
        require(a[i][i] == 2, "Cartan diagonal")
        for j, edge in enumerate(a[i]):
            if i == j:
                continue
            require(edge <= 0 and (edge == 0) == (a[j][i] == 0), "Cartan edge")
            if edge:
                ratio = weights[i] * edge / a[j][i]
                if j in weights:
                    require(ratio == weights[j], "inconsistent symmetrizer")
                else:
                    weights[j] = ratio
                    todo.append(j)
    require(len(weights) == n, "disconnected diagram")
    scale = lcm(*(v.denominator for v in weights.values()))
    d = tuple((weights[i] * scale).numerator for i in range(n))
    require(min(d) > 0 and gcd(*d) == 1, "nonprimitive scale")
    gram = tuple(tuple(t * x for x in row) for t, row in zip(d, a, strict=True))
    require(gram == tuple(zip(*gram)), "asymmetric Gram matrix")
    return d, gram


def leading_minors(gram):
    # Symmetric Schur complements give the pivots of a unit-lower LDL^T.
    m = [list(map(Fraction, row)) for row in gram]
    det = Fraction(1)
    minors = []
    for i, row in enumerate(m):
        pivot = row[i]
        det *= pivot
        require(det.denominator == 1, "nonintegral minor")
        minors.append(det.numerator)
        if i + 1 < len(m):
            require(pivot > 0, "nonpositive proper pivot")
            for j in range(i + 1, len(m)):
                factor = m[j][i] / pivot
                for k in range(i + 1, len(m)):
                    m[j][k] -= factor * row[k]
    return tuple(minors), pivot


def adjugate(a, det):
    n = len(a)
    rows = [list(map(Fraction, x + y)) for x, y in zip(a, eye(n), strict=True)]
    for i in range(n):
        pivot = rows[i][i]
        require(pivot != 0, "inverse pivot")
        rows[i] = [v / pivot for v in rows[i]]
        for j in range(n):
            if j != i:
                t = rows[j][i]
                rows[j] = [x - t * y for x, y in zip(rows[j], rows[i], strict=True)]
    scaled = tuple(tuple(x * det for x in row[n:]) for row in rows)
    require(all(x.denominator == 1 for x in flat(scaled)), "inverse denominator")
    adj = tuple(tuple(x.numerator for x in row) for row in scaled)
    require(product(a, adj) == tuple(tuple(det * x for x in row) for row in eye(n)),
            "incorrect inverse")
    return adj


@dataclass
class System:
    name: str
    n: int
    a: tuple
    d: tuple
    gram: tuple
    det: int
    adj: tuple
    roots: tuple = ()
    theta: tuple = ()
    h: int = 0
    dual: int = 0


def classification(name, row):
    a = diagram(name)
    n = len(a)
    d, gram = symmetrizer(a)
    minors, pivot = leading_minors(gram)
    det = minors[-1]
    for t in d:
        det, rem = divmod(det, t)
        require(rem == 0, "Cartan determinant")
    row("TYPE", name, n, det)
    row("CARTAN", *flat(a))
    row("SCALE", *d)
    row("MINORS", *minors)
    if name.startswith("Aff"):
        marks = (1, 1, 1) if name == "AffA2" else (1, 2, 3, 4, 5, 6, 4, 3, 2)
        require(det == 0 and pivot == 0 and matvec(a, marks) == (0,) * n,
                "affine null root")
        row("NULL", *marks)
        return None
    if name == "E10":
        require(det == -1 and pivot < 0, "indefinite inertia")
        row("PIVOT", pivot.numerator, pivot.denominator)
        deletions = []
        for i in range(n):
            minor = tuple(r[:i] + r[i+1:] for r in gram[:i] + gram[i+1:])
            sequence, last = leading_minors(minor)
            require(last >= 0 and (last == 0) == (i == 0), "hyperbolic deletion")
            deletions.append(sequence[-1])
        row("DELETIONS", *deletions)
        return None
    expected = {"A": n + 1, "B": 2, "C": 2, "D": 4, "E": 9 - n, "F": 1, "G": 1}
    require(pivot > 0 and det == expected[name[0]], "finite classification")
    adj = adjugate(a, det)
    row("ADJ", *flat(adj))
    return System(name, n, a, d, gram, det, adj)
