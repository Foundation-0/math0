"""Exact sparse Gram identities and two certificates for the Motzkin polynomial."""

from fractions import Fraction as F
from math import comb, gcd

if __name__ == "__main__":
    import sys
    from pathlib import Path

    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from src.exact import check, decode, encode, ldl, square, verify_ldl


# The public claims are fixed independently of the factors used to produce Q.
_MOTZKIN = {(0, 0): 1, (2, 2): -3, (4, 2): 1, (2, 4): 1}
_MULTIPLIER = {(0, 2): 1, (2, 0): 1}
_TARGETS = {
    "quartic-one": {(0,): F(7, 3), (1,): F(-2, 3), (2,): F(10, 3), (3,): -2, (4,): 1},
    "sextic-one": {(0,): F(16, 5), (1,): F(-18, 5), (2,): F(1, 5),
                   (3,): 2, (4,): -2, (6,): 1},
    "quartic-two": {(0, 0): 1, (2, 0): F(-3, 2), (0, 2): F(-3, 2), (1, 1): -1,
                    (4, 0): 1, (0, 4): 1, (2, 2): F(5, 2), (2, 1): -1, (1, 2): 1},
    "quartic-three": {(4, 0, 0): 1, (0, 4, 0): 1, (0, 0, 4): 3, (2, 2, 0): 4,
                      (2, 0, 2): F(-5, 3), (0, 2, 2): F(-5, 3), (1, 1, 2): F(-10, 3)},
    "quartic-cyclic": {(2, 2, 0): 1, (0, 2, 2): 1, (2, 0, 2): 1,
                       (2, 1, 1): -1, (1, 2, 1): -1, (1, 1, 2): -1},
    "motzkin-positive": _MOTZKIN,
    "motzkin-obstruction": _MOTZKIN,
}

# Each pair is a weight and the sparse polynomial to square. Generator only.
_SQUARES = {
    "quartic-one": [(1, {(2,): 1, (1,): -1, (0,): 1}),
                    (F(1, 3), {(1,): 1, (0,): 2})],
    "sextic-one": [(1, {(3,): 1, (1,): -2, (0,): 1}),
                   (2, {(2,): 1, (0,): -1}), (F(1, 5), {(1,): 1, (0,): 1})],
    "quartic-two": [(1, {(2, 0): 1, (0, 2): 1, (0, 0): -1}),
                    (F(1, 2), {(1, 1): 1, (1, 0): -1, (0, 1): 1})],
    "quartic-three": [(1, {(2, 0, 0): 1, (0, 2, 0): 1, (0, 0, 2): -1}),
                      (2, {(1, 1, 0): 1, (0, 0, 2): -1}),
                      (F(1, 3), {(0, 1, 1): 1, (1, 0, 1): 1})],
    "quartic-cyclic": [(F(1, 2), {(1, 1, 0): 1, (0, 1, 1): -1}),
                       (F(1, 2), {(0, 1, 1): 1, (1, 0, 1): -1}),
                       (F(1, 2), {(1, 0, 1): 1, (1, 1, 0): -1})],
    "motzkin-positive": [(1, {(3, 1): 1, (1, 3): 1, (1, 1): -2}),
                         (1, {(1, 2): 1, (1, 0): -1}),
                         (1, {(2, 1): 1, (0, 1): -1})],
}


def _order(power):
    return sum(power), tuple(-e for e in power)


def _terms(poly):
    return [[list(power), encode(c)] for power, c in sorted(poly.items())]


def _add(a, b):
    return tuple(x + y for x, y in zip(a, b, strict=True))


def _xy_basis(degree):
    return [(k - j, j) for k in range(degree + 1) for j in range(k + 1)]


def _factor(matrix):
    lower, d = ldl(matrix)
    return {"L": [list(map(encode, row)) for row in lower], "d": list(map(encode, d))}


def _separator():
    # An integer functional on all polynomials up through degree six.
    m = {(0, 0): 3, (2, 0): 5, (0, 2): 5, (4, 0): 15, (0, 4): 15,
         (2, 2): 2, (4, 2): 1, (2, 4): 1, (6, 0): 171, (0, 6): 171}
    basis = _xy_basis(3)
    hankel = [[m.get(_add(a, b), 0) for b in basis] for a in basis]
    return {"moments": [encode(m.get(a, 0)) for a in _xy_basis(6)],
            "separator": _factor(hankel), "pairing": "-1"}


def examples():
    records = []
    for name, poly in _TARGETS.items():
        record = {"kind": "sos", "id": name, "polynomial": _terms(poly)}
        if name == "motzkin-obstruction":
            record.update(basis=[[0, 0], [1, 1], [2, 1], [1, 2]],
                          planes=[[-2, 1, 0], [1, -2, 0], [1, 1, 3]],
                          forced_zero=[[3, 0], [0, 3], [2, 0], [0, 2], [1, 0], [0, 1]],
                          diagonal="-3", **_separator())
        else:
            if name == "motzkin-positive":
                record["multiplier"] = _terms(_MULTIPLIER)
            squares = _SQUARES[name]
            basis = sorted({a for _, p in squares for a in p}, key=_order)
            q = [[sum(w * p.get(a, 0) * p.get(b, 0) for w, p in squares)
                  for b in basis] for a in basis]
            record.update(basis=list(map(list, basis)), Q=[list(map(encode, r)) for r in q],
                          **_factor(q))
        records.append(record)
    return records


def _read_target(terms, target):
    check(type(terms) is list and len(terms) == len(target), "term count")
    for term, (power, c) in zip(terms, sorted(target.items())):
        check(type(term) is list and len(term) == 2, "expected exponent and coefficient")
        check(type(term[0]) is list and term[0] == list(power) and
              all(type(x) is int for x in term[0]), "wrong polynomial support")
        check(decode(term[1]) == c, "wrong polynomial coefficient")


def _powers(items, n, degree):
    check(type(items) is list and 0 < len(items) <= comb(n + degree, n), "support size")
    for a in items:
        check(type(a) is list and len(a) == n and all(type(e) is int and e >= 0 for e in a)
              and sum(a) <= degree, "malformed exponent")
    powers = list(map(tuple, items))
    check(len(set(powers)) == len(powers), "repeated exponent")
    return powers


def _check_factor(record, matrix):
    n = len(matrix)
    square(record["L"], n)
    check(type(record["d"]) is list and len(record["d"]) == n, "diagonal size")
    lower = [list(map(decode, row)) for row in record["L"]]
    verify_ldl(matrix, lower, list(map(decode, record["d"])))


def _verify_gram(record, target, basis):
    n = len(basis)
    square(record["Q"], n)
    q = [list(map(decode, row)) for row in record["Q"]]
    _check_factor(record, q)
    check(all(q[i][i] > 0 for i in range(n)), "unused monomial")

    # Accumulate the full residual, including powers absent from the target.
    residual = {power: -c for power, c in target.items()}
    for i, a in enumerate(basis):
        for j, b in enumerate(basis):
            power = _add(a, b)
            residual[power] = residual.get(power, 0) + q[i][j]
    check(all(c == 0 for c in residual.values()), "nonzero Gram residual")


def _verify_separator(record):
    powers = _xy_basis(6)
    values = record["moments"]
    check(type(values) is list and len(values) == len(powers), "wrong moment count")
    m = dict(zip(powers, map(decode, values)))
    factor = record["separator"]
    check(type(factor) is dict and factor.keys() == {"L", "d"}, "bad separator fields")
    # Include every cubic, independently of the Newton restriction.
    full = _xy_basis(3)
    _check_factor(factor, [[m[_add(a, b)] for b in full] for a in full])
    pairing = sum(m[a] * c for a, c in _MOTZKIN.items())
    check(decode(record["pairing"]) == pairing < 0, "failed separation")


def _verify_obstruction(record, basis):
    # The top homogeneous part of a real SOS cannot cancel. The same argument
    # for weighted degrees places each possible monomial inside all three planes.
    live = set(_xy_basis(3))
    planes = record["planes"]
    check(type(planes) is list and len(planes) == 3, "expected three supporting planes")
    allowed = live.copy()
    for plane in planes:
        check(type(plane) is list and len(plane) == 3 and
              all(type(k) is int for k in plane), "malformed supporting plane")
        u, v, h = plane
        weights = [u * i + v * j for i, j in _MOTZKIN]
        check(gcd(u, v) == 1 and max(weights) == 2 * h and weights.count(2 * h) >= 2,
              "invalid Newton face")
        allowed = {(i, j) for i, j in allowed if u * i + v * j <= h}
    check(planes == sorted(planes) and len(set(map(tuple, planes))) == 3,
          "unsorted or repeated Newton face")
    check(allowed == set(basis), "incorrect half Newton support")

    # Independently remove rows of a hypothetical PSD Gram on all cubics.
    # A zero diagonal implies a zero row by the two-by-two principal minors.
    for a in _powers(record["forced_zero"], 2, 3):
        power = _add(a, a)
        check(a in live and power not in _MOTZKIN, "no zero coefficient")
        check([(b, c) for b in live for c in live if _add(b, c) == power] == [(a, a)],
              "diagonal has other contributors")
        live.remove(a)
    check(live == allowed, "incomplete diagonal elimination")
    pairs = [(a, b) for a in live for b in live if _add(a, b) == (2, 2)]
    check(pairs == [((1, 1), (1, 1))], "diagonal is not forced")
    check(decode(record["diagonal"]) == _MOTZKIN[2, 2] < 0, "missing PSD contradiction")


def verify(record):
    """Check a named claim. Any valid Gram in a sorted, reduced basis suffices."""
    check(type(record) is dict and record.get("kind") == "sos", "wrong certificate kind")
    name = record.get("id")
    check(type(name) is str and name in _TARGETS, "unknown SOS certificate")
    fields = {"kind", "id", "polynomial", "basis"}
    fields |= ({"planes", "forced_zero", "diagonal", "moments", "separator", "pairing"}
               if name == "motzkin-obstruction"
               else {"Q", "L", "d"})
    if name == "motzkin-positive":
        fields.add("multiplier")
    check(record.keys() == fields, "unexpected SOS fields")
    target = _TARGETS[name]
    _read_target(record["polynomial"], target)
    if name == "motzkin-positive":
        _read_target(record["multiplier"], _MULTIPLIER)
        # x² + y² is strictly positive off the origin. Check the remaining point.
        check(target[0, 0] > 0, "uncovered multiplier zero")
        product = {}
        for a, c in target.items():
            for b, w in _MULTIPLIER.items():
                power = _add(a, b)
                product[power] = product.get(power, 0) + c * w
        target = product
    basis = _powers(record["basis"], len(next(iter(target))), max(map(sum, target)) // 2)
    check(basis == sorted(basis, key=_order), "unsorted basis")
    if name == "motzkin-obstruction":
        _verify_obstruction(record, basis)
        _verify_separator(record)
    else:
        _verify_gram(record, target, basis)


if __name__ == "__main__":
    for example in examples():
        verify(example)
        print(example["id"], "verified")
