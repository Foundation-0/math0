#!/usr/bin/env python3
"""Recompute integer contractions and dual restrictions from coordinate arrays."""

import argparse
from collections import Counter
from itertools import product
import json
from pathlib import Path


def require(ok, message):
    if not ok:
        raise ValueError(message)


def invalid_number(token):
    raise ValueError(f"expected integers, found {token}")


def check_explicit(record, seed):
    dimensions = (16, 20, 20)
    terms = record["terms"]
    require(record["shape"] == [4, 4, 5], "explicit shape")
    require(record["order"] == ["A[i,j] i*4+j", "B[j,h] j*5+h", "C[i,h] h*4+i"],
            "explicit coordinate order")
    require(len(terms) == 63, "explicit term count")
    check_vectors(terms, dimensions)
    # Evaluate on each pair of matrix units. Bilinearity then gives the identity
    # for arbitrary matrices over the integers.
    for i, j, l, h in product(range(4), range(4), range(4), range(5)):
        output = [sum(u[4 * i + j] * v[5 * l + h] * w[c] for u, v, w in terms)
                  for c in range(20)]
        correct = [0] * 20
        correct[4 * h + i] = int(j == l)
        require(output == correct, "matrix-unit contraction")
    pairs = record["flip_pairs_mode_2_zero_based"]
    require(pairs == [[57, 52], [59, 57], [59, 58], [60, 56]], "explicit flip sequence")
    bits = [[[(mask >> k) % 2 for k in range(n)] for mask, n in zip(t, dimensions)]
            for t in seed]
    for i, j in pairs:
        x, y, z = bits[i]
        u, v, w = bits[j]
        require(z == w, "common output factor")
        bits[i] = [[(a + b) % 2 for a, b in zip(x, u)], y, z]
        bits[j] = [u, [(a + b) % 2 for a, b in zip(y, v)], w]
    require([[[x % 2 for x in g] for g in t] for t in terms] == bits,
            "explicit flip endpoint")
    weights = Counter(x for t in terms for g in t for x in g)
    require(weights == {-2: 34, -1: 199, 0: 2927, 1: 347, 2: 21}, "explicit alphabet")
    return binary_reduction(terms)


def check_vectors(terms, dimensions):
    for t in terms:
        require(tuple(map(len, t)) == dimensions, "factor dimensions")
        for g in t:
            require(any(g) and all(type(x) is int and -2 <= x <= 2 for x in g),
                    "factor entries")


def binary_reduction(terms):
    return tuple(sorted(tuple(tuple(x % 2 for x in g) for g in t) for t in terms))


def ring_tensor(terms, modulus):
    entries = [0] * 6400
    for u, v, w in terms:
        a = [(i, x % modulus) for i, x in enumerate(u) if x % modulus]
        b = [(j, y % modulus) for j, y in enumerate(v) if y % modulus]
        c = [(k, z % modulus) for k, z in enumerate(w) if z % modulus]
        for i, x in a:
            for j, y in b:
                prefix = 400 * i + 20 * j
                for k, z in c:
                    entries[prefix + k] = (entries[prefix + k] + x * y * z) % modulus
    return entries


def check_rings(terms, expected):
    for modulus in (4, 8, 16):
        require(ring_tensor(terms, modulus) == expected, f"contraction modulo {modulus}")


def row_rank(rows):
    """Binary elimination using the least available pivot coordinate."""
    pivots = {}
    for row in rows:
        while row:
            pivot = row & -row
            if pivot not in pivots:
                pivots[pivot] = row
                break
            row ^= pivots[pivot]
    return len(pivots)


def check_dual(shape, factors, support, expected):
    m, n, k = shape
    dims = (m * n, n * k, k * m)
    count, weight, carry_weight, flattening_ranks = expected
    require(len(factors) == count, "seed term count")
    require(len(set(support)) == len(support) == weight and
            all(type(q) is int and 0 <= q < dims[0] * dims[1] * dims[2] for q in support),
            "dual support weight and coordinates")
    coordinates = [(q // (dims[1] * dims[2]), q // dims[2] % dims[1], q % dims[2])
                   for q in support]
    seed_supports = [
        tuple({i for i in range(n) if mask >> i & 1}
              for mask, n in zip(t, dims, strict=True)) for t in factors
    ]
    counts = Counter(coord for t in seed_supports for coord in product(*t))
    target = {(i * n + j, j * k + h, h * m + i)
              for i, j, h in product(range(m), range(n), range(k))}
    require({q for q, multiplicity in counts.items() if multiplicity % 2} == target,
            "binary seed contraction")
    carry = {q for q, multiplicity in counts.items() if multiplicity // 2 % 2}
    require(len(carry) == carry_weight and len(carry.intersection(coordinates)) % 2 == 1,
            "dual carry weight and pairing")
    restricted = []
    for a, b, c in coordinates:
        row = 0
        for term, (u, v, w) in enumerate(seed_supports):
            offset = term * sum(dims)
            if b in v and c in w:
                row |= 1 << (offset + a)
            if a in u and c in w:
                row |= 1 << (offset + dims[0] + b)
            if a in u and b in v:
                row |= 1 << (offset + dims[0] + dims[1] + c)
        restricted.append(row)
    total = 0
    for row in restricted:
        total ^= row
    require(total == 0 and row_rank(restricted) == weight - 1, "dual restricted equations")
    for mode in range(3):
        j, k = [i for i in range(3) if i != mode]
        rows = [0] * dims[mode]
        for q in coordinates:
            rows[q[mode]] |= 1 << (q[j] * dims[k] + q[k])
        require(row_rank(rows) == flattening_ranks[mode], "dual flattening rank")
    return weight


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    records = json.loads((args.root.joinpath("CERTIFICATES.json")).read_bytes(),
                         parse_float=invalid_number, parse_constant=invalid_number)
    explicit = records["integer_445"]
    schemes = records["binary_schemes"]
    explicit_key = check_explicit(explicit, schemes["445"])
    expected = [0] * 6400
    for i, j, h in product(range(4), range(4), range(5)):
        expected[(4 * i + j) * 400 + (5 * j + h) * 20 + 4 * h + i] = 1
    check_rings(explicit["terms"], expected)
    lifts = records["orbit_lifts_445"]
    require(len(lifts) == 127, "lift census")
    reductions = set()
    for terms in lifts:
        require(len(terms) == 63, "orbit lift length")
        check_vectors(terms, (16, 20, 20))
        check_rings(terms, expected)
        reductions.add(binary_reduction(terms))
    require(len(reductions) == 127 and explicit_key in reductions, "distinct orbit lift reductions")
    diagnostics = {
        "444": (47, 148, 396, (13, 14, 13)),
        "445": (63, 181, 477, (16, 18, 17)),
        "555": (96, 235, 980, (23, 21, 21)),
    }
    weights = [check_dual(tuple(map(int, tag)), schemes[tag],
                          records["dual_supports"][tag], info)
               for tag, info in diagnostics.items()]
    print("Independent oracle: 6400 integer coefficients, 128 contractions per modulus (4, 8, 16)")
    print("Independent dual weights:", *weights)


if __name__ == "__main__":
    main()
