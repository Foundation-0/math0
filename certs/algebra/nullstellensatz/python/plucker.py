"""Plücker relations, maximal minors, a Pfaffian syzygy and exterior obstructions."""

from fractions import Fraction
from itertools import combinations, permutations

from core import (check, const, fmt, fraction_text, modulus, nat, nvars, parse,
                  rational, ring, var)


# Counts of distinct nonzero relations, after removing duplicate signs.
CASES = {"gr24": (2, 4, 1), "gr25": (2, 5, 5), "gr36": (3, 6, 45)}


def _quadrics(k, m, indices):
    """Alternating shuffle over a (k-1)-tuple and (k+1)-tuple."""
    coords = {cols: var(i) for i, cols in enumerate(indices)}
    relations = []
    for a in combinations(range(m), k-1):
        for b in combinations(range(m), k+1):
            q = const(0)
            for j, v in enumerate(b):
                if v in a:
                    continue
                sign = (-1)**(j + sum(i > v for i in a))
                c = tuple(sorted((*a, v)))
                q = q + sign * coords[c] * coords[b[:j] + b[j+1:]]
            if q and q[max(q)] < 0:
                q = -q
            if q and q not in relations:
                relations.append(q)
    return relations


def _minors(matrix, indices):
    """Leibniz expansion works for both numerical and generic matrices."""
    k = len(matrix)
    result = []
    for cols in indices:
        det = 0
        for perm in permutations(cols):
            inversions = sum(i > j for i, j in combinations(perm, 2))
            term = (-1)**inversions
            for row, col in enumerate(perm):
                term = term * matrix[row][col]
            det = det + term
        result.append(det)
    return result


def _evaluate(q, minors):
    total = 0
    for e, c in q.items():
        i, j = [i for i, power in enumerate(e) for _ in range(power)]
        total = total + c * minors[i] * minors[j]
    return total


def _syzygy(indices):
    # The alternating vector of submaximal Pfaffians is killed by the
    # skew matrix P. Sum its rows to get coefficients involving all five.
    coords = {cols: var(i) for i, cols in enumerate(indices)}
    for omitted in reversed(range(5)):
        coefficient = const(0)
        for j in range(5):
            if j < omitted:
                coefficient = coefficient + coords[j, omitted]
            elif j > omitted:
                coefficient = coefficient - coords[omitted, j]
        yield (-1)**omitted * coefficient


def _witness(indices, k):
    return [Fraction(int(cols in (tuple(range(k)), tuple(range(k, 2*k)))))
            for cols in indices]


def _values(tag, values):
    return tag + " " + " ".join(map(fraction_text, values))


def generate():
    for name, (k, m, count) in CASES.items():
        indices = list(combinations(range(m), k))
        size = max(len(indices), k*m)
        ring(size)
        matrix = [[Fraction(j+1, j+2) * (j-2)**i for j in range(m)]
                  for i in range(k)]
        quadrics = _quadrics(k, m, indices)
        check(len(quadrics) == count, "unexpected relation count")
        lines = [f"space {k} {m}"]
        lines.extend(_values("row", row) for row in matrix)
        lines.append(_values("minors", _minors(matrix, indices)))
        lines.append(f"quadrics {count}")
        lines.extend("quad " + fmt(q) for q in quadrics)
        if name == "gr25":
            lines.append("syzygy " + " ".join(map(fmt, _syzygy(indices))))
        witness = _witness(indices, k)
        lines.append(_values("obstruction", witness))
        lines.append(_values("values", [_evaluate(q, witness) for q in quadrics]))
        yield "plucker", name, size, 0, lines


def verify(name, reader):
    check(name in CASES and modulus() == 0, "unknown Grassmannian")
    k, m, count = CASES[name]
    check([nat(s, 6) for s in reader.next("space", 2)] == [k, m], "wrong space")
    indices = list(combinations(range(m), k))
    d = len(indices)
    # Source coordinates occupy variables 0..d-1. The substitution target
    # reuses the same ring for k*m independent generic matrix entries.
    check(nvars() == max(d, k*m), "wrong Plucker ring")
    matrix = [[rational(s) for s in reader.next("row", m)] for _ in range(k)]
    minors = [rational(s) for s in reader.next("minors", d)]
    check(any(minors) and minors == _minors(matrix, indices), "invalid maximal minors")
    symbolic = [[var(i*m + j) for j in range(m)] for i in range(k)]
    universal = _minors(symbolic, indices)
    quadrics = _quadrics(k, m, indices)
    check(nat(reader.next("quadrics", 1)[0], 45) == count == len(quadrics),
          "wrong Plucker relation count")
    for q in quadrics:
        check(parse(reader.next("quad", 1)[0]) == q, "wrong Plucker quadric")
        check(not _evaluate(q, minors), "minor relation failed")
        check(not _evaluate(q, universal), "polynomial identity failed")
    if name == "gr25":
        relation = const(0)
        for q, token in zip(quadrics, reader.next("syzygy", count)):
            c = parse(token)
            check(c and all(sum(e) == 1 for e in c), "expected nonzero linear form")
            relation = relation + c*q
        check(not relation, "invalid Plucker syzygy")
    witness = [rational(s) for s in reader.next("obstruction", d)]
    check(witness == _witness(indices, k), "wrong exterior form")
    values = [rational(s) for s in reader.next("values", count)]
    check(any(values) and values == [_evaluate(q, witness) for q in quadrics],
          "missing or incorrect obstruction")
