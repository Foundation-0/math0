#!/usr/bin/env python3
"""Check every cell of the finite algebra table using exact rational arithmetic."""
import os
import sys
from fractions import Fraction as F

sys.path.append(os.path.dirname(os.path.abspath(__file__)))
from tannakian_core import GradedAlgebra
from verify_hg_frontier import build_good, build_w1_mine, build_w1_phi, build_w2_mine


def examples():
    good, phi, q, _, _ = build_good()
    yield good, phi, q, [(k, str(i)) for i, k in enumerate(good.degs)], "GOOD"
    w1, mons, _, _, _, _ = build_w1_mine()
    basis = [(k, "l" * a + "x" * b or "1") for k, (a, b) in mons]
    phi, _ = build_w1_phi(w1, {name: i for i, (_, name) in enumerate(basis)})
    yield w1, phi, F(2), basis, "W1"
    w2, phi, q, _, _, idx = build_w2_mine()
    yield w2, phi, q, [(w2.degs[i], name) for name, i in idx.items()], "W2"


def truth_row(algebra, q):
    a = algebra
    hodge = tuple(a.check_HR(k)[0] if 2 * k <= a.d else None for k in range(3))
    enriched, c = a.check_C()
    if not (enriched and c["lowering"] and c["ld_ok"] and not c["pure"]):
        raise ValueError("correspondence calculation differs for " + a.name)
    one, = a.indices_of_degree(0)
    lam = a.compute_lambda()
    if sum(c * lam.get(j, {}).get(one, 0) for j, c in a.L[one].items()) != a.d:
        raise ValueError("lowering normalization differs for " + a.name)
    holds_w, (mult, scales_l, sim, _), _ = a.check_W(q)
    return (a.check_associativity()[0], a.check_poincare_duality()[0],
            a.check_hard_lefschetz()[0], *hodge, enriched, a.check_D()[0],
            mult, scales_l, sim, holds_w)


COLUMNS = ("assoc", "PD", "B", "Hdg0", "Hdg1", "Hdg2", "C", "D", "mult", "Phi(L)=qL", "sim", "W")
EXPECTED = {
    "GOOD": (True, True, True, True, True, True, True, True, True, True, True, True),
    "W1": (True, True, True, True, True, False, True, True, False, False, True, False),
    "W2": (True, True, True, True, False, None, True, True, True, True, True, False),
}


def main():
    for g, phi, q, basis, name in examples():
        a = GradedAlgebra(g.d, basis, g.mult, g.L, g.pair, Phi=phi, name=name)
        row = truth_row(a, q)
        if row != EXPECTED[name]:
            raise ValueError("%s: %s" % (name, dict(zip(COLUMNS, row))))
        a.Phi = {i: {i: q ** k} for i, k in enumerate(a.deg)}
        if not a.check_W(q)[0]:
            raise ValueError("scalar Frobenius fails for " + name)
        print(name + " " + " ".join("-" if v is None else str(int(v)) for v in row))
    print("VECTOR3 TABLE PASS")


if __name__ == "__main__":
    main()
