#!/usr/bin/env python3
"""Recompute the certificate in consecutive recurrence coordinates."""
import sys

if sys.version_info < (3, 10):
    sys.exit("Python 3.10 or newer is required")

import argparse
from fractions import Fraction as Q
from functools import cache
import json
from pathlib import Path

ROOT_GRID = 1 << 28
OUTPUT_GRID = 10000
STOP = 520
POINTS = (8, 32, 128, 512)


class Refused(Exception):
    """The supplied evidence conflicts with an independent check."""


class Audit:
    def __init__(self):
        self.count = 0

    def verify(self, condition, description):
        if not condition:
            raise Refused(description)
        self.count += 1


def reject_number(_):
    raise Refused("noninteger JSON number")


def decode(raw):
    try:
        data = json.loads(raw, parse_float=reject_number, parse_constant=reject_number)
    except (UnicodeError, json.JSONDecodeError) as error:
        raise Refused("invalid JSON") from error
    canonical = (json.dumps(data, indent=2, sort_keys=True) + "\n").encode()
    if raw != canonical:
        raise Refused("noncanonical JSON")
    return data


class Form:
    """Polynomial with exponent vectors packed into base-16 integer keys.

    All products in the identity checks have degree below 16 per variable.
    """

    def __init__(self, terms):
        self.terms = {key: value for key, value in terms.items() if value}

    def __add__(self, other):
        result = self.terms.copy()
        for key, coefficient in form(other).terms.items():
            result[key] = result.get(key, 0) + coefficient
        return Form(result)

    __radd__ = __add__

    def __neg__(self):
        return -1*self

    def __sub__(self, other):
        return self + -1*form(other)

    def __rsub__(self, other):
        return form(other) + -1*self

    def __mul__(self, other):
        result = {}
        for left, value in self.terms.items():
            for right, coefficient in form(other).terms.items():
                key = left + right
                result[key] = result.get(key, 0) + value*coefficient
        return Form(result)

    __rmul__ = __mul__


def form(value):
    return value if isinstance(value, Form) else Form({0: value})


def matrix_product(left, right):
    return [[sum(u*v for u, v in zip(row, column)) for column in zip(*right)]
            for row in left]


def companion_symbolics(audit):
    a, b, next_b, h, x, y, z = (Form({1 << (4*i): 1}) for i in range(7))
    c = 1 - b - a
    recurrence = [[0, 1, 0], [0, 0, 1], [c, next_b-3, 3]]
    to_next_cone = [[1, 0, 0], [1, -1, 0], [1-next_b, -2, 1]]
    from_cone = [[1, 0, 0], [1, -1, 0], [1+b, -2, 1]]
    matrix = matrix_product(to_next_cone, matrix_product(recurrence, from_cone))
    transition = [[1, -1, 0], [-b, 1, -1], [-a, 0, 1]]
    for row, target in zip(matrix, transition):
        for actual, expected in zip(row, target):
            audit.verify(not (form(actual)-expected).terms, "companion conjugation")

    def minor(row, column):
        i, j = (k for k in range(3) if k != row)
        p, q = (k for k in range(3) if k != column)
        return (-1 if (row+column)%2 else 1)*(matrix[i][p]*matrix[j][q]-matrix[i][q]*matrix[j][p])

    adjugate = [[minor(column, row) for column in range(3)] for row in range(3)]
    claimed = [[1, 1, 1], [a+b, 1, 1], [a, a, 1-b]]
    for i in range(3):
        for j in range(3):
            audit.verify(not (form(adjugate[i][j])-claimed[i][j]).terms, "cofactor inverse")
    for product in (matrix_product(adjugate, matrix), matrix_product(matrix, adjugate)):
        for i in range(3):
            for j in range(3):
                audit.verify(not (form(product[i][j])-(c if i == j else 0)).terms,
                             "fraction free inverse")

    after = matrix_product([[h*h, h, 1]], matrix_product(matrix, [[x], [y], [z]]))[0][0]
    before = h*h*x+h*y+z
    defect = after-(1-h)*before
    audit.verify(not (defect-(h*h*h-a-h*b)*x).terms, "weighted defect")
    cube_matrix = [[1, -1, 0], [-b, 1, -1], [-h*h*h, 0, 1]]
    cube_after = matrix_product([[h*h, h, 1]], matrix_product(cube_matrix, [[x], [y], [z]]))[0][0]
    audit.verify(not (cube_after-(1-h)*before+h*b*x).terms, "fixed cube identity")


def power_m(j, n):
    m = n+2
    return m if j == 1 else m*m


def shifted_b(j, n):
    return Q(1, 2*power_m(j, n))


def companion_coefficients(j, n):
    m = power_m(j, n)
    return shifted_b(j, n+1)-3, Q(2*m-3, 2*m)


def to_differences(values, b):
    head, middle, end = values
    left = middle-head
    right = end-middle
    return head, -left, right-left-b*head


def from_differences(values, b):
    g, y, v = values
    delta = -y
    next_delta = delta+v+b*g
    return g, g+delta, g+delta+next_delta


def advance(values, coefficient, constant):
    g, u, v = values
    return u, v, constant*g+coefficient*u+3*v


def retreat(values, coefficient, constant):
    u, v, w = values
    return Q(w-3*v-coefficient*u, constant), u, v


def dyadic_cube(q):
    numerator, denominator = q.as_integer_ratio()
    integer = (numerator << 84)//denominator
    if integer == 0:
        return Q(0), Q(1, ROOT_GRID)
    guess = 1 << ((integer.bit_length()+2)//3)
    while True:
        next_guess = (2*guess+integer//(guess*guess))//3
        if next_guess >= guess:
            return Q(guess, ROOT_GRID), Q(guess+1, ROOT_GRID)
        guess = next_guess


def down(value, grid):
    return (value.numerator*grid)//value.denominator


@cache
def logarithm_unit(value):
    u = 1-Q(1, value)
    total = Q(0)
    power = u
    for k in range(1, 57):
        total += Q(power, k)
        power *= u
    return total, total+Q(power, 57*(1-u))


def log_reciprocal(value):
    mantissa = value
    exponent = 0
    while mantissa < 1:
        mantissa *= 2
        exponent += 1
    resolution = 1 << 60
    tick = down(mantissa, resolution)
    lower = logarithm_unit(Q(tick, resolution))[0]
    upper = logarithm_unit(min(Q(2), Q(tick+1, resolution)))[1]
    ln2 = logarithm_unit(Q(2))
    return exponent*ln2[0]-upper, exponent*ln2[1]-lower


def check_log_identity(audit):
    # Both enclosures must contain -log(value**2).
    for value in (Q(1, 2), Q(2, 3), Q(5, 64)):
        lo, hi = log_reciprocal(value)
        square_lo, square_hi = log_reciprocal(value*value)
        audit.verify(max(2*lo, square_lo) <= min(2*hi, square_hi), "logarithm doubling")


def check_probe(audit, observed):
    def compare(key, expected):
        normalized = [str(x) if isinstance(x, Q) else x for x in expected]
        audit.verify(observed.get(key) == normalized, "probe " + key)

    def scalar(key, expected):
        audit.verify(observed.get(key) == str(expected), "probe " + key)

    b = shifted_b(2, 3)
    coefficient, c = companion_coefficients(2, 3)
    next_b = coefficient+3
    a = 1-c-b
    audit.verify(observed.get("coefficients") == [
        [str(1-companion_coefficients(1, 4)[1]-shifted_b(1, 4)),
         str(shifted_b(1, 4)), str(companion_coefficients(1, 4)[1])],
        [str(a), str(b), str(c)],
    ], "probe coefficients")
    scalar("scaled", advance((2, 3, 5), Q(-18, 7), Q(9, 13))[-1])
    compare("coordinates", to_differences((2, 3, 5), b))
    state = (Q(2), Q(3), Q(5))
    g = from_differences(state, b)
    compare("consecutive", g)
    after = to_differences(advance(g, coefficient, c), next_b)
    compare("forward", after)
    compare("inverse", to_differences(retreat(from_differences(state, next_b), coefficient, c), b))
    scalar("kernel", sum(b-t*a for t in range(5)))
    compare("weights", [len(range(3, 9)), sum(len(range(i, 9)) for i in range(3, 9))])
    scalar("weighted", sum(v*k for v, k in zip(state, (1, 3, 9))))
    scalar("fixed", sum(v*k for v, k in zip(after, (Q(1, 9), Q(1, 3), 1))))
    compare("update", (Q(4, 5)*Q(4, 5), Q(5, 4)*Q(5, 4)))
    scalar("comparison", sum((1, 3, 9)))
    compare("factor", [Q(1, Q(2, 3)), Q(1, Q(1, 3))])
    compare("cube", dyadic_cube(Q(1, 8)))
    lo, hi = log_reciprocal(Q(5, 64))
    pair = observed.get("log")
    audit.verify(isinstance(pair, list) and len(pair) == 2
                 and all(isinstance(item, str) for item in pair), "probe log shape")
    try:
        claimed_low, claimed_high = map(Q, pair)
    except (ValueError, ZeroDivisionError) as error:
        raise Refused("probe log syntax") from error
    audit.verify(claimed_low <= lo <= hi <= claimed_high
                 and claimed_high-claimed_low < Q(1, 1 << 40), "probe log bracket")
    audit.verify(len(observed) == 15, "probe inventory")


def check_boundary(audit, reported):
    coef, c = companion_coefficients(1, 1)
    first = (1, 32, 64)
    second = advance(first, coef, c)
    current_b = shifted_b(1, 1)
    next_b = shifted_b(1, 2)
    last_b = shifted_b(1, 3)
    shift = to_differences(second, next_b)[2]-to_differences(first, current_b)[2]
    unshifted = to_differences(second, last_b)[2]-to_differences(first, next_b)[2]
    negative = to_differences(retreat((1, 1, 1), -3, -1), 0)
    negative_next = advance((1, 1, 1), -3, -1)[2]
    audit.verify(min(second) > 0 and shift < 0 < unshifted, "shift example")
    audit.verify(negative == (-1, -2, -2) and negative_next < 0, "negative Q example")
    audit.verify(reported == {
        "shifted_increment": str(shift), "unshifted_increment": str(unshifted),
        "negative_inverse": [str(v) if isinstance(v, Q) else v for v in negative],
        "negative_next": negative_next,
    }, "boundary certificate")


def finite_sums(audit):
    # Test the sums directly in consecutive recurrence coordinates.
    start = 2
    triples = {start: (Q(2), Q(17, 7), Q(161, 56))}
    terms = {}
    for n in range(start, 12):
        coefficient, c = companion_coefficients(2, n)
        b = shifted_b(2, n)
        a = 1-c-b
        terms[n] = a, b
        triples[n+1] = advance(triples[n], coefficient, c)
    x, y, z = to_differences(triples[start], shifted_b(2, start))
    for last in range(start+2, 13):
        offsets = range(start, last-1)
        forward_sum = x-(last-start)*y
        for i in offsets:
            v = z-sum(terms[k][0]*triples[k][0] for k in range(start, i))
            forward_sum += sum(v+terms[i][1]*triples[i][0] for _ in range(i+1, last))
        audit.verify(forward_sum == triples[last][0], "finite forward summation")
        end, end_y, end_z = to_differences(triples[last], shifted_b(2, last))
        backward_sum = end
        for i in range(start, last):
            backward_sum += end_y
            for j in range(i, last):
                backward_sum += end_z + terms[j][1]*triples[j][0]
                backward_sum += sum(terms[k][0]*triples[k][0] for k in range(j, last))
        audit.verify(backward_sum == x, "finite backward summation")


def cone_rays(j, audit):
    b_stop = shifted_b(j, STOP)
    # Lift independently to integer triples for the consecutive recurrence.
    for terminal in ((1, 0, 0), (0, 1, 0), (0, 0, 1)):
        g = from_differences(terminal, b_stop)
        trip = tuple(int(v*b_stop.denominator) for v in g)
        multiplier = 1
        table = {STOP: (trip, multiplier)}
        for n in range(STOP-1, 0, -1):
            m = power_m(j, n)
            twice_next = 2*power_m(j, n+1)
            u, v, w = trip
            factor = (2*m-3)*twice_next
            head = 2*m*(twice_next*(w-3*v+3*u)-u)
            triple = head, factor*u, factor*v
            multiplier *= factor
            b = shifted_b(j, n)
            current = to_differences(triple, b)
            audit.verify(min(current) > 0, "strict pullback")
            coefficient, c = companion_coefficients(j, n)
            # Compute the new consecutive values by the original recurrence.
            audit.verify(advance(triple, coefficient, c) == tuple(factor*t for t in trip),
                         "scaled companion recurrence")
            a = 1-b-c
            audit.verify(a == 2*b and a >= Q(1, 9*n*n) and c > 0, "family coefficients")
            table[n] = (triple, multiplier)
            trip = triple
        yield table


def positive_weight(values, root):
    x, y, z = values
    return Q(root*(root*x+y)+z, root*root)


def summarize(j, audit):
    samples = {n: {"rate": [], "weighted": []} for n in POINTS}
    for table in cone_rays(j, audit):
        first_g, first_factor = table[1]
        for n in POINTS:
            g, factor = table[n]
            next_g, next_factor = table[n+1]
            a = 2*shifted_b(j, n)
            next_a = 2*shifted_b(j, n+1)
            root_low, root_high = dyadic_cube(a)
            next_low, next_high = dyadic_cube(next_a)
            for base, lo, hi in ((a, root_low, root_high), (next_a, next_low, next_high)):
                audit.verify(0 < lo and lo*lo*lo <= base < hi*hi*hi, "dyadic roots")
            state = to_differences(g, shifted_b(j, n))
            after = to_differences(next_g, shifted_b(j, n+1))
            audit.verify(0 < state[2] < state[1] < state[0], "coordinate squeeze")
            weight_low = Q(factor*positive_weight(after, next_high),
                           next_factor*positive_weight(state, root_low))
            weight_high = Q(factor*positive_weight(after, next_low),
                            next_factor*positive_weight(state, root_high))
            r_lo, r_hi = Q(root_low, next_high), Q(root_high, next_low)
            lower = min(1, r_lo*r_lo, r_lo)*(1-root_high-Q(a, 2*root_low))
            upper = max(1, r_hi*r_hi, r_hi)*(1-root_low)
            audit.verify(0 < lower <= weight_low <= weight_high <= upper, "weighted interval")
            samples[n]["weighted"].append((weight_low, weight_high))
            x = Q(g[0]*first_factor, first_g[0]*factor)
            audit.verify(0 < x < 1, "normalised recurrence sample")
            ell, high = log_reciprocal(x)
            base = n*n if j == 1 else n
            u, v = dyadic_cube(Q(base))
            audit.verify(u*u*u <= base < v*v*v, "normalising power")
            exponent = Q(3-j, 3)
            samples[n]["rate"].append((Q(exponent*ell, v), Q(exponent*high, u)))
    result = []
    previous = None
    for n, data in samples.items():
        row = {"n": n}
        for key, intervals in data.items():
            row[key] = [down(min(lo for lo, _ in intervals), OUTPUT_GRID),
                        -down(-max(hi for _, hi in intervals), OUTPUT_GRID)]
        lo, hi = row["rate"]
        audit.verify(0 < lo <= hi, "positive rate")
        distance = max(abs(lo-OUTPUT_GRID), abs(hi-OUTPUT_GRID))
        if n >= 32:
            audit.verify(previous is None or distance < previous, "convergence samples")
            previous = distance
        result.append(row)
    return result


def check_certificate(audit, raw):
    data = decode(raw)
    audit.verify(type(data) is dict and set(data) == {
        "format", "grid", "horizon", "start", "samples", "boundaries", "probe",
    }, "certificate inventory")
    for key, value in (("format", 1), ("grid", OUTPUT_GRID), ("horizon", STOP), ("start", 1)):
        audit.verify(type(data[key]) is int and data[key] == value, "certificate " + key)
    audit.verify(type(data["probe"]) is dict, "probe object")
    companion_symbolics(audit)
    finite_sums(audit)
    check_log_identity(audit)
    check_boundary(audit, data["boundaries"])
    expected = {str(j): summarize(j, audit) for j in (1, 2)}
    audit.verify(json.dumps(data["samples"], sort_keys=True) == json.dumps(expected, sort_keys=True),
                 "sample certificates")
    check_probe(audit, data["probe"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    files = parser.add_mutually_exclusive_group()
    files.add_argument("--certificate", type=Path)
    files.add_argument("--probe-file", type=Path)
    args = parser.parse_args()
    audit = Audit()
    try:
        if args.probe_file is not None:
            report = decode(args.probe_file.read_bytes())
            audit.verify(type(report) is dict, "probe object")
            check_probe(audit, report)
        else:
            path = args.certificate or Path(__file__).parent.joinpath("CERTIFICATES.json")
            check_certificate(audit, path.read_bytes())
    except Refused as error:
        print(f"REFUSED oracle {error}")
        return 2
    print(f"PASS oracle checks={audit.count}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
