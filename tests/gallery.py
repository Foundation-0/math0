"""Deterministic instances and their independently checkable proofs."""

from fractions import Fraction as Q
from itertools import chain, product

from tropical import prove


def instances():
    yield "period-six", (
        "GRAPH max 6 8 0 1 3/2 1 0 -3/2 1 2 -1/2 2 3 -1/3 3 4 5/6 "
        "4 2 -1/2 4 5 1/7 5 5 -1/4"
    )
    yield "shortest", "GRAPH min 3 4 0 1 7/6 1 0 -5/6 1 2 2/3 2 0 2/7"
    yield "dag", "GRAPH max 4 4 0 1 4 0 2 1/2 1 3 -1/3 2 3 5"
    yield "positive", "GRAPH max 4 5 0 1 5/3 1 2 -1/2 2 0 2 2 3 -1 3 2 1"
    yield "negative", "GRAPH min 4 5 0 1 -5/3 1 2 1/2 2 0 -2 2 3 1 3 2 -1"
    yield "unique", "ASSIGN 3 3 8/3 0 5/2 2 1/2 1/3 -3 7/4"
    yield "singular", "ASSIGN 3 3 5/2 0 5/2 2 1/2 1/3 -3 7/4"
    yield "singleton", "ASSIGN 1 -2/7"

    grid = [(i, j, -i*i - j*j - Q(i*j, 2)) for i, j in product(range(3), repeat=2)]
    yield "grid", "NEWTON 2 9 " + " ".join(map(str, chain(*grid)))
    yield "coarse", "NEWTON 2 5 0 0 0 2 0 0 2 2 0 0 2 0 1 1 -1"
    yield "index-six", "NEWTON 2 3 0 0 0 3 0 1/2 0 2 -1/3"
    yield "mixed", (
        "NEWTON 3 6 0 0 0 0 1 0 0 0 0 1 0 0 0 0 1 0 1 0 1 -1 0 1 1 -2"
    )
    yield "canceled", "RELU 2 1 0 0 1 -1 0 0 -1"
    yield "concurrent", "RELU 4 1 0 0 1 0 1 0 1 1 1 0 -1 1 -1 0 3/2"
    for name in ("coincident", "tangents"):
        units = []
        for k in range(8):
            t = 0 if name == "coincident" else k
            units.extend((Q(1-t*t, 1+t*t), Q(2*t, 1+t*t), -1, 2 if k % 2 == 0 else -1))
        yield name, "RELU 8 " + " ".join(map(str, units))


def proofs():
    return {name: prove(text + "\n") for name, text in instances()}
