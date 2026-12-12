"""Named, deterministic challenges for both verifiers, independent of their code."""

import json
from copy import deepcopy


def encode(row):
    return json.dumps(row, separators=(",", ":")).encode() + b"\n"


def singleton(r):
    return encode([1, 1, [[r[0], 1]]]) + encode(r)


def challenges(raw):
    rows = [json.loads(line) for line in raw.splitlines()[1:]]
    out = {}

    def pick(tag, test=lambda r: True):
        return next(r for r in rows if r[0] == tag and test(r))

    def change(label, base, path, value):
        r = deepcopy(base)
        target = r
        for i in path[:-1]:
            target = target[i]
        key = path[-1]
        target[key] = value(target[key]) if callable(value) else value
        if r == base or label in out:
            raise ValueError(label)
        out[label] = singleton(r)

    def inc(x):
        return x+1

    def negate(x):
        return -x

    def flip(x):
        return 1-x

    def omit(x):
        return x[:-1]

    valuation = pick(10, lambda r: r[3] == -1)
    change("valuation", valuation, [3], inc)
    change("zero valuation", pick(10, lambda r: r[3] == []), [3], 0)
    change("denominator zero", valuation, [2, 1], 0)
    change("unreduced", valuation, [2], lambda q: [2*x for x in q])
    change("composite place", pick(10, lambda r: r[2] == [1, 1]), [1], 341550071728321)
    change("pseudoprime", pick(14, lambda r: r[1] == 3825123056546413051), [2], 1)
    change("tied sides", pick(11), [6], 0)
    change("triangle", pick(11), [5, 0], 619)
    for code in range(4):
        change(f"balls {code}", pick(12, lambda r: r[-1] == code), [-1], inc)
    prod = pick(13, lambda r: len(r[2]) >= 3)
    change("missing factor", prod, [2], omit)
    change("valuation sign", prod, [2, 0, 1], negate)
    change("support order", prod, [2], lambda x: x[::-1])
    change("forged factor", pick(13, lambda r: r[1] == [64, 1]), [2], [[4, 3]])

    poly = pick(20, lambda r: r[5] >= 2)
    for label, path in (("shift", [3]), ("translation", [4, 0]), ("cyclotomic", [5]),
                        ("multiplicity", [6]), ("length", [7, 0, 4]), ("slope", [7, 0, 5]),
                        ("denominator", [7, 0, 6]), ("root valuation", [7, 0, 7])):
        change(label, poly, path, inc)
    change("Eisenstein", poly, [8], flip)
    change("Dumas", pick(20, lambda r: r[2] == [-4, 0, 0, 0, 1]), [9], 1)
    change("split collinear", pick(20, lambda r: r[2] == [4, 2, 1]), [7],
           [[0, 2, 1, 1, 1, -1, 1, 1, 1], [1, 1, 2, 0, 1, -1, 1, 1, 1]])
    change("chord above point", pick(20, lambda r: r[2] == [4, 1, 1]), [7],
           [[0, 2, 2, 0, 2, -1, 1, 1, 1]])
    tail = pick(21, lambda r: r[1:4] == [2, [1], 1])
    change("tail tie", tail, [5], 0)
    change("minimum", tail, [4], inc)
    change("false zero", tail, [6, 0], inc)
    change("repeated zero", pick(21, lambda r: r[6] == [-1, 1]), [6], [1, 1])
    change("zero series", pick(21, lambda r: r[2:4] == [[1], 0]), [2], [0])

    root = pick(30, lambda r: r[1:3] == [2, [-17, 0, 1]])
    change("derivative order", root, [3], inc)
    change("Hensel digit", root, [4, -1, 1], inc)
    change("skipped precision", root, [4], lambda t: t[0:1] + t[2:])
    change("seed precision", root, [4, 0, 0], 1)
    change("huge exponent", root, [4, 0, 0], 2**62 - 1)
    failure = pick(31, lambda r: r[1:3] == [2, [-5, 0, 1]])
    change("insufficient obstruction", failure, [6], 2)
    change("boundary order", failure, [4], 1)
    unit = pick(32, lambda r: r[1:3] == [5, 5])
    change("unit lift", unit, [3, 0], 6)
    change("unit swap", unit, [3], lambda v: v[::-1])
    change("modulus limit", pick(32, lambda r: r[1] == 2), [2], 62)

    pair = pick(40, lambda r: r[1:3] == [2, 3])
    change("dyadic sign", pair, [5, 1, 8], negate)
    change("odd sign", pair, [5, 2, 8], negate)
    change("real sign", pick(40, lambda r: r[1:3] == [-1, -1]), [5, 0, 8], negate)
    change("reciprocity-preserving forgery", pair, [5],
           lambda rows: [rows[0]] + [r[:-1] + [-r[-1]] for r in rows[1:]])
    for k in range(5, 8):
        change(f"dyadic parity {k}", pair, [5, 1, k], flip)
    change("squarefree", pair, [3], negate)
    change("missing 2", pair, [5], lambda x: x[:1] + x[2:])
    change("missing odd", pair, [5], omit)
    change("missing trivial place", pick(40, lambda r: r[1:3] == [4, 9]), [5], omit)
    form = pick(41, lambda r: r[1] == [1, 1, -5])
    change("forged solution", form, [2, 0], inc)
    change("nonprimitive", form, [2], lambda x: [2*y for y in x])
    change("modular zero vector", form, [3, 1, 5], [0, 0, 0])
    change("Hasse", form, [3, 1, 1], negate)
    change("ternary sign", form, [3, 1, 3], negate)
    four = pick(41, lambda r: r[1] == [1, 1, -7, -7])
    change("determinant", four, [3, 1, 2], flip)
    change("isotropy", four, [3, 1, 4], flip)
    change("missing obstruction", four, [4], omit)
    change("Meyer point", pick(41, lambda r: len(r[1]) == 5 and r[2]), [2], [])

    system = pick(50, lambda r: r[1] == 5)
    change("inverse", system, [4, 0, 0], inc)
    change("Dixon digit", system, [5, 2, 0], inc)
    change("modular residual only", system, [3, 0], lambda x: x + system[1]**len(system[5]))
    change("numerator", system, [6, 0], inc)
    change("Dixon denominator", system, [7], inc)
    change("too few digits", system, [5], lambda x: x[:1])
    scaled = deepcopy(system)
    scaled[6] = [x*2 for x in scaled[6]]
    scaled[7] *= 2
    out["unreduced reconstruction"] = singleton(scaled)
    hilbert = pick(51, lambda r: len(r[2]) == 13)
    change("Hilbert inverse", hilbert, [9, 0, 0], inc)
    change("Hilbert scale", hilbert, [8], inc)
    return out


def malformed():
    line = singleton([10, 2, [1, 1], 0])
    return {
        "empty": b"", "missing row": line.splitlines(keepends=True)[0],
        "surplus row": line + b"[]\n", "blank line": line + b"\n",
        "unterminated": line[:-1], "negative zero": line[:-3]+b"-0]\n",
        "space": line.replace(b",", b", ", 1), "leading zero": line[:-3]+b"00]\n",
        "decimal": line[:-3]+b"0.0]\n", "exponent": line[:-3]+b"0e0]\n",
        "nonfinite": line[:-3]+b"NaN]\n", "boolean": line[:-3]+b"false]\n",
        "type": singleton([10, 2, [[1], 1], 0]),
        "overflow": singleton([10, 2, [2**62, 1], 62]),
        "integer bomb": line[:-3]+b"9"*5000+b"]\n",
        "depth": b"["*18 + b"0" + b"]"*18+b"\n",
        "size": b"[" + b"1,"*65536 + b"1]\n",
        "line limit": b"["*1048576 + b"]\n",
        "NUL": line[:-1]+b"\0\n", "unknown": singleton([60, 2]),
        "duplicate": encode([1, 1, [[14, 2]]]) + encode([14, 2, 1])*2,
        "order": encode([1, 1, [[14, 2]]]) + encode([14, 3, 1])+encode([14, 2, 1]),
    }
