"""Cross-check small univariate pairs and changes of ideal generators."""

import runpy
from fractions import Fraction
from itertools import product
from pathlib import Path
from types import SimpleNamespace


def variants(module, inputs):
    yield "reverse", inputs[::-1]
    yield "rescale", [f * Fraction((-1)**i * (i + 2), i + 3)
                      for i, f in enumerate(inputs, 1)]
    # An elementary row operation over Q[x,y,z], inverted by subtraction.
    h = inputs[0] + (module.z + 1) * inputs[-1] / 3
    yield "shear", [h, *inputs[1:]]
    yield "redundancy", [module.polynomial(0), *inputs, inputs[0], h]


def run(module):
    count = 0
    for family, inputs, _ in module.families():
        for name, order in module.ORDERS.items():
            reference, _ = module.buchberger(inputs, order)
            for change, generators in variants(module, inputs):
                basis, lifts = module.buchberger(generators, order)
                case = f"{family}/{name}/{change}"
                if basis != reference:
                    raise ValueError(f"{case} changed the reduced basis")
                if len(lifts) != len(basis):
                    raise ValueError(f"{case} missing transformation rows")
                for g, row in zip(basis, lifts):
                    if len(row) != len(generators) or module.combine(row, generators) != g:
                        raise ValueError(f"{case} invalid transformation")
                for f in generators:
                    q, r = module.divide(f, basis, order)
                    if r or module.combine(q, basis) != f:
                        raise ValueError(f"{case} failed ideal membership")
                count += 1
    return count


def sweep(producer, checker):
    """All ordered pairs of nonzero ternary coefficient vectors through degree 3."""
    polys = [list(coefficients) for d in range(4)
             for coefficients in product((-1, 0, 1), repeat=d + 1) if coefficients[-1]]
    for f, g in product(polys, repeat=2):
        r = producer.bareiss(producer.sylvester(f, g))
        if r != checker.resultant(f, g):
            raise ValueError(f"resultant disagreement for {f}, {g}")
    # Clear denominators in the producer, retain fractions in the checker.
    for i, p in enumerate(polys):
        q = polys[(i * 13) % len(polys)]
        f = [Fraction(2*c, j + 3) for j, c in enumerate(p)]
        g = [Fraction(3*c, j + 5) for j, c in enumerate(q)]
        r, u, v = producer.rational_certificate(f, g)
        if r != checker.resultant(f, g):
            raise ValueError("rational determinant mismatch")
        residual = [-r] + [0] * (len(f) + len(g))
        for a, b in ((f, u), (g, v)):
            if b:
                for k, c in enumerate(checker.multiply(a, b)):
                    residual[k] += c
        if any(residual):
            raise ValueError("rational cofactor mismatch")
    return len(polys)**2, len(polys)


def load(stem):
    source = Path(__file__).resolve().with_name(stem + ".py")
    return SimpleNamespace(**runpy.run_path(str(source)))


if __name__ == "__main__":
    print(f"generator transformations={run(load('multi_generate'))}")
    pairs, rational = sweep(load("uni_generate"), load("uni_verify"))
    print(f"small integer pairs={pairs} rational pairs={rational}")
