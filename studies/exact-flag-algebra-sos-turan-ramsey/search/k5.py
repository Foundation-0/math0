"""Rational tuning on the known Pinho / nütz / Kawane 512-part family.
This search uses the published polynomial. The independent verifier recovers
it from the coloured matrix before checking the evaluation.
"""

from fractions import Fraction as F
from pathlib import Path
import json


def optimize():
    P = [112279, -10500, 16680, 600, 335, -60, 10]
    a, b = F(0), F(1)
    for _ in range(160):
        mid = (a + b) / 2
        if sum(i * P[i] * mid ** (i - 1) for i in range(1, 7)) < 0:
            a = mid
        else:
            b = mid
    q = mid.limit_denominator(10**12)
    val = sum(t * q**i for i, t in enumerate(P)) / 2**26
    ref = F(15673714979759994163603416177079938391, 9506253325201064188052898478602128982016)
    print("q", q, "density", val, "drop", ref - val, float(ref - val))
    # Bits in the first two masks describe Pinho's round-4 base.
    obj = dict(
        kind="weighted_k5",
        H="173e5ee876e8e880167c7ae06ec8a801173e5ee876e8e880e88181178117177e",
        F="0040200008000001010204081020408000402000080000010000000000000000",
        cut=73,
        sign=[[142, 135], [9, 9]],
        q=str(q),
        poly=P,
        divisor=2**26,
        density=str(val),
    )
    Path("witnesses/k5_512.json").write_text(json.dumps(obj, indent=2) + "\n")


if __name__ == "__main__":
    optimize()
