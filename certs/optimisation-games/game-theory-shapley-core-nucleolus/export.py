"""Write bounded integer cases for the independently compiled native checker."""

import json
import sys
from fractions import Fraction as Q
from math import factorial
from pathlib import Path

ROOT = Path(__file__).resolve().parent
if __name__ == "__main__":
    sys.path.insert(0, str(ROOT))

import core
import permutations


def exact_int(value):
    if value.denominator != 1:
        raise ValueError("nonintegral scaling")
    return value.numerator


def case(v, point, weights):
    n = core.dimension(v)
    scaled, scale = core.integers(v + point)
    w, d = core.integers(weights)
    if max(map(abs, scaled)) > 10**8 or max(d, *map(abs, w)) > 10**6:
        raise ValueError("native input exceeds arithmetic bounds")
    e = [exact_int(a * scale) for a in core.excesses(v, point)]
    phi = [exact_int(a * scale * factorial(n)) for a in permutations.average(v)]
    balanced = (len(w) == len(v) and w[0] == w[-1] == 0 and min(w) >= 0
                and all(sum(a for s, a in enumerate(w) if s >> i & 1) == d for i in range(n)))
    violation = balanced and sum(a * b for a, b in zip(w, v)) > d * v[-1]
    return (n, *scaled, *e, *phi, *w, d, int(core.member(v, point)),
            int(core.violations(v) == 0), int(violation))


def rows(name):
    for line in (ROOT / "data" / (name + ".jsonl")).read_text(encoding="ascii").splitlines():
        yield json.loads(line)


def cases():
    solutions = {r["name"]: r["certificate"]["x"] for r in rows("nucleoli")}
    for row in rows("games"):
        v = tuple(map(Q, row["v"]))
        b = row["balance"]
        weights = tuple(map(Q, b["weights"]))
        for x in (row["phi"], b["core"], solutions.get(row["name"])):
            if x is not None:
                yield case(v, tuple(map(Q, x)), weights)
    for row in rows("drift"):
        yield case(tuple(map(Q, row["v"])), tuple(map(Q, row["x"])),
                   (0, 0, 0, 1, 1, 0, 0, 0))

    # Adversarial lanes: valid arithmetic at the input limits, negative
    # weights, grand support, unbalanced incidence and overpayment.
    for n in range(3, 7):
        size = 1 << n
        v = (0,) + (10**8,) * (size - 2) + (-10**8,)
        x = (-10**8,) + (0,) * (n - 1)
        singles = tuple(int(s.bit_count() == 1) for s in range(size))
        yield case(v, x, singles)
        yield case(v, x, (0,) + (10**6,) * (size - 2) + (0,))
        yield case(v, x, (0,) * size)
        neg = list(singles)
        neg[1], neg[2], neg[3] = 2, 2, -1
        yield case(v, x, tuple(neg))
        yield case(v, x, tuple(Q(a, 2) for a in singles[:-1]) + (Q(1, 2),))
        yield case(v, x, (1, *singles[1:]))
        yield case((0,) * size, (10**8,) * n, singles)


if __name__ == "__main__":
    table = sorted(cases(), key=lambda t: t[0])
    print(len(table))
    for line in table:
        print(*line)
