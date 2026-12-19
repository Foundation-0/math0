"""Independent checks of basis invariance and the finite Poisson phase."""

from fractions import Fraction as Q
from itertools import product
from math import comb

from lattice_certs.certificate import decode, make_witness
from lattice_certs.gram import bareiss, gram
from lattice_certs.harmonics import gegenbauer
from lattice_certs.lattices import check_lattice_witnesses
from lattice_certs.modular import gauss_sum


def run_tests():
    rows = decode(make_witness())
    data, _, _ = check_lattice_witnesses(rows[0] + rows[1] + rows[2])
    for entry in data.values():
        # A shear, sign and permutation give a second basis for the same module.
        b = [row.copy() for row in entry["basis"]]
        b[0] = [x + 3*y for x, y in zip(b[0], b[1], strict=True)]
        b[-1] = [-x for x in b[-1]]
        b.reverse()
        g = gram(b, entry["scale"])
        if bareiss(g) != entry["det"]:
            raise RuntimeError("determinant changed under unimodular substitution")
        if len(g) in (8, 24) and gauss_sum(g) != gauss_sum(entry["gram"]):
            raise RuntimeError("Gauss phase changed under unimodular substitution")

    g = data["E8"]["gram"]
    phase = sum((-1)**(sum(v[i]*v[j]*g[i][j] for i, j in product(range(8), repeat=2)) // 2)
                for v in product((0, 1), repeat=8))
    if gauss_sum(g) != phase:
        raise RuntimeError("Gauss phase disagrees with exhaustive sum")
    for d, degree in ((4, 9), (8, 6), (24, 10)):
        for k, p in enumerate(gegenbauer(d, degree)):
            if sum(p) != comb(d - 3 + k, k):
                raise RuntimeError("Gegenbauer convention")
            # Test the spherical mean for all positive degrees.
            moment = Q(1)
            mean = p[0]
            for j in range(2, k + 1, 2):
                moment *= Q(j - 1, d + j - 2)
                mean += p[j] * moment
            if mean != int(k == 0):
                raise RuntimeError("nonconstant Gegenbauer mean")
