"""Independent numerical anchors and identities between certificate families."""

from fractions import Fraction as Q

from spectral_flow import bochner
from spectral_flow.core import Reader, require


# Face counts and Euler characteristic, two Betti vectors, defect in turns,
# and the common Forman value on the edges of each triangulation.
SPHERE = (1, 0, 1)
TORUS = (1, 2, 1)
SURFACES = {
    "tetra": ((4, 6, 4, 2), SPHERE, SPHERE, Q(1, 2), 4),
    "octa": ((6, 12, 8, 2), SPHERE, SPHERE, Q(1, 3), 2),
    "icosa": ((12, 30, 20, 2), SPHERE, SPHERE, Q(1, 6), 0),
    "torus": ((7, 21, 14, 0), TORUS, TORUS, Q(0), -2),
    "rp2": ((6, 15, 10, 1), (1, 0, 0), (1, 1, 1), Q(1, 6), 0),
}


def _ints(line):
    return tuple(map(int, line.split()))


def _surface(name, text):
    counts, betti, binary, angle, curvature = SURFACES[name]
    n, m, f, _ = counts
    lines = text.splitlines()
    require(_ints(lines[0])[1:] == (n, m, f), "triangulation size")
    dec = lines[7 + 3*m:]
    require(_ints(dec[0]) == counts, "Euler example")
    require(_ints(dec[1]) == betti and _ints(dec[2]) == binary, "Betti example")
    require(tuple(map(Q, dec[3].split())) == (angle,)*n, "defect example")

    # The edge table is obtained by counting incident triangles. Recover
    # the same curvature from the absolute off-diagonal row sums of L1.
    lap = _ints(dec[8])
    require(len(lap) == m*m, "edge Laplacian size")
    for i in range(m):
        row = lap[i*m:(i+1)*m]
        residual = row[i] - sum(abs(x) for j, x in enumerate(row) if i != j)
        _, _, triangles, forman = _ints(lines[3 + 3*i])
        require(triangles == 2 and residual == forman == curvature,
                "Hodge and Forman disagree")


# Each dictionary maps a squarefree radicand to its rational coefficient.
CURVATURES = {
    "square": [{1: 2}] * 4,
    "weighted_square": [{1: x} for x in (Q(9, 8), 10, Q(-433, 8), Q(2671, 192))],
    "weighted_solid": [
        {1: Q(71, 14), 3: Q(-12, 7), 6: Q(-1, 21), 10: Q(-13, 70)},
        {1: Q(37, 7), 2: Q(-19, 14), 6: Q(-1, 14), 15: Q(-8, 35)},
        {1: Q(289, 28), 2: Q(-19, 28), 3: Q(-9, 7), 30: Q(-11, 28)},
        {1: Q(141, 14), 10: Q(-13, 28), 15: Q(-8, 21), 30: Q(-55, 42)},
    ],
}


def _weighted(name, text, down, up, weights):
    rows = text.splitlines()[4:]
    n = len(up)
    for i, expected in enumerate(CURVATURES[name]):
        terms = rows[3*i + 2].split()
        values = dict(zip(map(int, terms[1::2]), map(Q, terms[2::2])))
        require(values == expected and int(terms[0]) == len(expected), "weighted example")

    # Reverse one middle cell in both boundary maps. Conjugating by the
    # same sign matrix changes individual entries but preserves curvature.
    for pivot in range(n):
        sign = [-1 if j == pivot else 1 for j in range(n)]
        lower = [[s*x for s, x in zip(sign, row)] for row in down]
        upper = [[s*x for x in row] for s, row in zip(sign, up)]
        changed = bochner.generate(lower, upper, weights)
        r = Reader(changed)
        require(r.integer() == 3, "weighted kind")
        a, k, b = (r.integer() for _ in range(3))
        bochner.verify(a, k, b, r)
        r.finish()
        new = changed.splitlines()[4:]
        for i in range(n):
            old_row = list(map(Q, rows[3*i].split()))
            expected_row = [sign[i]*sign[j]*old_row[j] for j in range(n)]
            require(list(map(Q, new[3*i].split())) == expected_row, "signed conjugation")
            require(new[3*i+1:3*i+3] == rows[3*i+1:3*i+3], "orientation invariance")


def check(catalogue):
    for name in SURFACES:
        _surface(name, catalogue[name])
    for name, data in bochner.examples().items():
        _weighted(name, catalogue[name], *data)
