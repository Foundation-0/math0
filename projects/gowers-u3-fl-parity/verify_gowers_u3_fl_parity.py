"""Rebuild the exact certificate with integer sums and rational averages."""

import json
from fractions import Fraction
from itertools import permutations, product
from math import factorial, prod
from pathlib import Path


def check(condition, label):
    if not condition:
        raise ValueError(label)


def matrix(n, entry):
    return tuple(tuple(entry(i, j) for j in range(n)) for i in range(n))


def combine(a, b, x=1, y=1):
    return matrix(len(a), lambda i, j: x * a[i][j] + y * b[i][j])


def mul(a, b):
    n = len(a)
    return matrix(n, lambda i, j: sum(a[i][k] * b[k][j] for k in range(n)))


def expansion(a):
    n = len(a)
    terms = [0, 0]
    for perm in permutations(range(n)):
        inversions = sum(perm[i] > perm[j] for i in range(n) for j in range(i + 1, n))
        terms[inversions % 2] += prod(a[i][j] for i, j in enumerate(perm))
    even, odd = terms
    return even + odd, even - odd, odd


def identity(n):
    return matrix(n, lambda i, j: int(i == j))


def pencil_checks(a):
    n = len(a)
    unit = identity(n)
    power = unit
    trace, e, rev, std = [n], [1], [unit], [unit]
    for k in range(1, n + 1):
        power = mul(a, power)
        trace.append(sum(power[i][i] for i in range(n)))
        value = sum((-1) ** (j - 1) * e[k - j] * trace[j] for j in range(1, k + 1))
        q, r = divmod(value, k)
        check(r == 0, "Newton divisibility")
        e.append(q)
        rev.append(combine(unit, mul(a, rev[-1]), q, -1))
        std.append(combine(mul(a, std[-1]), unit, 1, (-1) ** k * q))
        check(std[k] == combine(rev[k], unit, (-1) ** k, 0), "alternating signs")
    check(e[n] == expansion(a)[1], "leading coefficient")
    zero = matrix(n, lambda i, j: 0)
    check(rev[n] == std[n] == zero, "Cayley-Hamilton")
    for t in range(-n, n + 1):
        for pencil, coeff, weights in (
            (combine(unit, a, 1, t), rev, [t**k for k in range(n)]),
            (combine(unit, a, t, -1), std, [t ** (n - 1 - k) for k in range(n)]),
        ):
            adj = zero
            for k, weight in enumerate(weights):
                adj = combine(adj, coeff[k], 1, weight)
            det = expansion(pencil)[1]
            check(mul(pencil, adj) == combine(unit, zero, det), "resolvent")
    return {
        "traces": trace[1:],
        "factorial_coefficients": [factorial(k) * q for k, q in enumerate(e)],
    }


def parity_checks(a):
    per, det, odd = expansion(a)
    check(per - det == 2 * odd and per % 2 == det % 2, "odd permutations")
    return {"permanent": per, "determinant": det, "odd_sum": odd}


def character(a, x):
    return (-1) ** ((a & x).bit_count())


def walsh(f):
    return [sum(character(a, x) * v for x, v in enumerate(f)) for a in range(len(f))]


def derivative(f, h):
    return [v * f[x ^ h] for x, v in enumerate(f)]


def u2(f):
    # Sum out the last direction by translation.
    return sum(sum(derivative(f, h)) ** 2 for h in range(len(f)))


def moments(f):
    n = len(f)
    spectrum = walsh(f)
    two = u2(f)
    check(sum(w * w for w in spectrum) == n * sum(x * x for x in f), "Parseval")
    check(sum(w**4 for w in spectrum) == n * two, "fourth moment")
    three, spectral = 0, 0
    for h in range(n):
        df = derivative(f, h)
        three += u2(df)
        spectral += sum(w**4 for w in walsh(df))
    check(spectral == n * three, "derivative average")
    if n <= 16:
        direct = sum(
            prod(f[x ^ i ^ j ^ k] for i in (0, h) for j in (0, t) for k in (0, l))
            for x, h, t, l in product(range(n), repeat=4)
        )
        check(direct == three, "eight vertices")
    return Fraction(two, n**3), Fraction(three, n**4), Fraction(sum(w**8 for w in spectrum), n**8)


def bent_case(m):
    n = 4**m
    f = [(-1) ** sum(((x >> (2 * i)) & 3) == 3 for i in range(m)) for x in range(n)]
    check(walsh(f) == [2**m * v for v in f], "signed bent spectrum")
    for h in range(n):
        df = derivative(f, h)
        for k in range(n):
            check(len(set(derivative(df, k))) == 1, "constant second derivative")
    two, three, eight = moments(f)
    check((two, three, eight) == (Fraction(1, n), 1, Fraction(1, n**3)), "bent moments")
    for a in range(n):
        row = [character(a, x) for x in range(n)]
        check(walsh(row) == [n * int(s == a) for s in range(n)], "character spectrum")
        check(all(derivative(row, h) == [row[h]] * n for h in range(n)), "character derivative")
    return {
        "dimension": 2 * m,
        "walsh_magnitude": 2**m,
        "u2_fourth": str(two),
        "u3_eighth": str(three),
        "walsh_eighth": str(eight),
        "factor": int(three / eight),
    }


def gram(n):
    h = matrix(n, character)
    ht = matrix(n, lambda i, j: h[j][i])
    g = mul(h, ht)
    check(g == matrix(n, lambda i, j: n * int(i == j)), "Hadamard Gram")
    check(all(v % 2 == 0 for row in g for v in row), "Gram collapse")
    return n


def negative_controls():
    unit = identity(2)
    bad = combine(unit, unit, 1, -2)
    f = [1, 1, 1, -1]
    two, three, eight = moments(f)
    per, det, odd = expansion(matrix(2, character))
    tests = {
        "reversed_first_sign": combine(bad, unit) != combine(unit, unit),
        "subtract_every_coefficient": combine(mul(unit, bad), unit, 1, -1)
        != matrix(2, lambda i, j: 0),
        "extra_domain_factor": sum(w**4 for w in walsh(f)) != 16 * u2(f),
        "extra_derivative_factor": sum(w**4 for h in range(4) for w in walsh(derivative(f, h)))
        != 16 * three * 4**4,
        "replace_cube_by_spectrum": three != eight,
        "replace_square_by_cube": two != three,
        "omit_factor_two": per - det != odd,
        "lift_parity_to_integers": per != det,
        "lift_parity_mod_four": per % 4 != det % 4,
    }
    for name, rejected in tests.items():
        check(rejected, name)
    return sorted(tests)


def certificate():
    examples = [
        matrix(2, character),
        matrix(2, lambda i, j: 1),
        matrix(3, lambda i, j: 1 + int(i == j)),
    ]
    parity = [parity_checks(a) for a in examples]
    check([expansion(a)[:2] for a in examples] == [(0, -2), (2, 0), (16, 4)], "witnesses")
    pencils = []
    for n in (2, 3, 4):
        for seed in range(8):
            a = matrix(
                n, lambda i, j, seed=seed: ((i + 2) * (j + 3) + seed * (i - j) + j * j) % 11 - 5
            )
            pencils.append({"matrix": a, **pencil_checks(a), **parity_checks(a)})
    for f in product((-1, 0, 2), repeat=4):
        moments(f)
    return {
        "pencils": pencils,
        "parity_examples": parity,
        "hadamard_orders": [gram(2**k) for k in (1, 2, 3)],
        "bent": [bent_case(m) for m in (1, 2, 3)],
        "rejected_mutations": negative_controls(),
        "all_checks_passed": True,
    }


if __name__ == "__main__":
    output = Path(__file__).with_name("GOWERS_U3_FL_PARITY_CERT.json")
    output.write_bytes((json.dumps(certificate(), sort_keys=True, indent=2) + "\n").encode("utf-8"))
