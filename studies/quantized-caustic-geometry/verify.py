"""Check the certificate independently. No study imports or floating point."""

import json
import sys
from fractions import Fraction as Q
from math import comb
from pathlib import Path


def require(ok, message):
    if not ok:
        raise ValueError(message)


def count_by_projection():
    result = []
    for m in range(1, 9):
        square = (m+1)**2
        odd = square // 2
        even = square - odd
        strict = even + 2*odd
        # Two reflected tetrahedral tails. Fix y, then count the triangular layer.
        tail = sum(comb(m+1-2*y, 2) for y in range((m+1)//2))
        dilated = (m+1)**3 - 2*tail
        numerator = 10*m**3 + 27*m**2 + 26*m + (9 if m%2 else 12)
        require(12*dilated == numerator, "Ehrhart coefficients")
        result.append([m, even, strict, strict + 2*(even-1), dilated,
                       str(Q(5*m**3, 6)), str(Q(square, 2))])
    return result


def contacts():
    # Forms 0, 1, 2 of max(0, x, y) as (slope, constant). Replay Theorem 1 at each point:
    # radius = min over competitors of gap / l1 slope difference, then list tied sets.
    forms = [((0, 0), 0), ((1, 0), 0), ((0, 1), 0)]
    answer = []
    for point in [(-1, -2), (-1, -1)]:
        values = [sum(s*t for s, t in zip(slope, point)) + c for slope, c in forms]
        top = max(values)
        winners = [k for k, v in enumerate(values) if v == top]
        require(winners == [0], "unique winner")
        radii = []
        for j in range(1, len(forms)):
            diff = [u - v for u, v in zip(forms[0][0], forms[j][0])]
            if any(diff):
                radii.append(Q(values[0] - values[j], sum(abs(d) for d in diff)))
        radius = min(radii)
        require(radius > 0, "positive radius")
        ties = set()
        # The maximisers of affine forms on the closed box sit at its vertices.
        for dx in (-radius, radius):
            for dy in (-radius, radius):
                moved = (point[0] + dx, point[1] + dy)
                at = [sum(s*t for s, t in zip(slope, moved)) + c for slope, c in forms]
                tied = "".join(str(k) for k, v in enumerate(at) if v == max(at))
                if len(tied) > 1:
                    ties.add(tied)
        answer.append([point[0], point[1], int(radius), sorted(ties)])
    return answer


def binomial_means():
    records = []
    for n in [2, 4, 8]:
        rows = [[(-1)**((i & j).bit_count()) for j in range(n)] for i in range(n)]
        for i, v in enumerate(rows):
            for j, w in enumerate(rows):
                require(sum(x*y for x, y in zip(v, w)) == n * (i == j), "orthogonality")
        for a, b in [(1, 0), (1, 1), (2, 1), (2*n, 1)]:
            direct = a + (n-1)*b
            transformed = sum(abs(a*row[0] + b*sum(row[1:])) for row in rows)
            # Fix the first sign by global symmetry. Count minus signs in the tail.
            mean = Q(sum(comb(n-1, k) * abs(a + b*(n-1-2*k)) for k in range(n)), 2**(n-1))
            require(n * mean**2 != direct**2, "unexpected equality")
            require((n * mean**2 < direct**2) == (b == 1 and a <= 2), "direction of change")
            records.append([n, a, b, direct, transformed, str(mean)])
    return records


def determinant_at(x, n, epsilon):
    matrix = [[Q(x * (i == j) - (j == i+1)) for j in range(n)] for i in range(n)]
    matrix[-1][0] -= epsilon
    det = Q(1)
    for k in range(n):
        pivot = next((i for i in range(k, n) if matrix[i][k]), None)
        if pivot is None:
            return Q(0)
        if pivot != k:
            matrix[k], matrix[pivot] = matrix[pivot], matrix[k]
            det = -det
        det *= matrix[k][k]
        for i in range(k+1, n):
            ratio = matrix[i][k] / matrix[k][k]
            matrix[i] = [v - ratio*w for v, w in zip(matrix[i], matrix[k])]
    return det


def evaluate(p, x):
    value = Q(0)
    for c in reversed(p):
        value = x*value + c
    return value


def sturm(p):
    chain = [p, [i*p[i] for i in range(1, len(p))]]
    while len(chain[-1]) > 1:
        rem, divisor = chain[-2][:], chain[-1]
        while len(rem) >= len(divisor):
            q = rem[-1] / divisor[-1]
            offset = len(rem) - len(divisor)
            for j, c in enumerate(divisor):
                rem[offset + j] -= q*c
            while rem and not rem[-1]:
                rem.pop()
        require(bool(rem), "multiple root")
        chain.append([-c for c in rem])
    return chain


def variations(chain, x):
    values = [evaluate(p, x) for p in chain]
    signs = [v > 0 for v in values if v]
    return sum(a != b for a, b in zip(signs, signs[1:]))


def check_roots(data):
    cases = [(n, b, s) for n in range(1, 5) for b, s in [(12, 0), (13, 0), (13, 1)]]
    require(len(data) == len(cases), "root case count")
    checked = []
    for record, (n, bits, slope) in zip(data, cases):
        _, _, _, lo, hi, _ = record
        require(type(lo) is int and type(hi) is int and 0 < lo < hi < 65536, "endpoints")
        eps = Q(1, 1 << bits)
        p = [-eps] + [Q(0)] * (n-1) + [Q(1)]
        characteristic = None
        if slope == 0:
            for x in range(n + 1):
                require(determinant_at(x, n, eps) == evaluate(p, x), "spectral identity")
            characteristic = list(map(str, p))
        p[1] -= slope * eps
        left, right = Q(lo, 65536), Q(hi, 65536)
        require(evaluate(p, left) < 0 < evaluate(p, right), "root signs")
        chain = sturm(p)
        require(variations(chain, left) - variations(chain, right) == 1, "isolation")
        if hi - lo != 1:
            require(hi - lo == 2 and evaluate(p, (left+right)/2) == 0, "dyadic root")
        if bits == 12:
            require((left+right)/2 == Q(1, 2**(12//n)), "bit count")
        checked.append([n, bits, slope, lo, hi, characteristic])
    return checked


def exponential(x):
    # Positive series and a geometric majorant beginning at term 13.
    if x < 0:
        low, high = exponential(-x)
        return 1/high, 1/low
    require(x <= 1, "series domain")
    term = partial = Q(1)
    for j in range(1, 13):
        term *= x/j
        partial += term
    return partial, partial + term*x/13 / (1 - x/14)


def locate(bounds):
    a, b = bounds
    i = (a*1024) // 1
    require(i <= 1024*a <= 1024*b < i+1, "exponential enclosure")
    return i


def distortion():
    h = Q(1, 8)
    ratios = []
    for y in map(Q, ("1/4", "7/16", "1")):
        ratios.append(["cayley", str(y), str(2/(1+y)**2), str(2/((1+y)*(1+y-h)))])
    for r in map(Q, ("1/4", "15/32", "1")):
        ratios.append(["square", str(r), str(2*r), str(2*r+h)])
    bounds = []
    a, b = exponential(h)
    for t in map(Q, ("-1", "-1/32", "0", "1")):
        c, d = exponential(t)
        bounds.append([str(t), locate((c, d)), locate((c*(a-1)/h, d*(b-1)/h))])
    return {"exponential": bounds, "rational": ratios}


def lattice_examples():
    # Test membership of the claimed open nearest-neighbour cells.
    def inside(x, centre, step=1):
        require((centre / Q(step)).denominator == 1, "off lattice")
        require(2*abs(x-centre) < step, "outside cell")
        return centre

    step = Q(3, 8)
    inside(Q(1, 64), 0, step)
    direct = inside(Q(63, 65), Q(9, 8), step)
    leading = inside(Q(2, 5), 0)
    a, b = inside(Q(4, 25), 0), inside(Q(4, 5), 1)
    phase = []
    for x in [Q(1, 4), Q(1, 16)]:
        phase.append(int((x-Q(1, 8)) * (inside(x, 0)-Q(1, 8)) < 0))
    r = Q(7, 5)
    before = r*r - inside(r, 1)**2
    after = inside(r*r, 2) - r*r
    return {"cayley": ["1", str(direct)], "square_loss": str(before / after),
            "gram_det": [str(leading**2), str(5*a - b*b)],
            "exp_direct": [str(inside(v, 0)) for v in exponential(Q(-1))],
            "phase": phase}


def verify(path):
    raw = path.read_bytes()
    radius = (Q(1, 2) + Q(3, 4)) / 2
    distance2 = radius**2 / Q(13, 16)
    target = {"support": [str(-radius), str(radius), str(distance2)],
              "cells": count_by_projection(), "charts": distortion(),
              "fan": contacts(), "roots": check_roots(json.loads(raw)["roots"]),
              "rounding": lattice_examples(), "walsh": binomial_means()}
    # Canonical byte equality also rejects duplicate keys, extra fields and type changes.
    expected = json.dumps(target, separators=(",", ":"), sort_keys=True) + "\n"
    require(expected.encode("ascii") == raw, "certificate mismatch")
    print("PASS: mixed normal, 8 grids, 2 fan contacts, 12 Walsh means, 12 Sturm intervals,"
          " 10 chart comparisons and 5 rounding examples")


if __name__ == "__main__":
    verify(Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("CERT.json"))
