"""Independent exact finite checks for the two public statements.

No input files. The finite models test consequences of the arguments.
Neither the infinite sums nor integral closure are inferred by sampling.
"""

import itertools
import math
from fractions import Fraction
from unittest import TestCase


def require(condition, message):
    if not condition:
        raise ValueError(message)


def reject(check, reason):
    with TestCase().assertRaises(ValueError) as raised:
        check()
    require(str(raised.exception) == reason, "unexpected mutation diagnostic")
    return 1


def preimages(bound):
    # Invert sum_{d|n} phi(d) = n by removing proper divisors in order.
    # phi(n)^2 >= n/2 makes the search complete up to the given value.
    end = 2 * bound**2
    remainder = list(range(end + 1))
    least = {}
    for n in range(1, end + 1):
        value = remainder[n]
        require(value > 0 and 2 * value**2 >= n, "totient envelope")
        if n <= 100 or n % 197 == 0:
            require(value == sum(math.gcd(j, n) == 1 for j in range(n)), "gcd")
        if value <= bound:
            least.setdefault(value, n)
        for multiple in range(2*n, end+1, n):
            remainder[multiple] -= value
    require(least.get(1) == 1 and least.get(2) == 3 and 0 not in least, "small values")
    return least


def divided(a, b):
    return Fraction(a) / b if b else Fraction(0)


def weight(k, ratio):
    return min(1, divided(k+1, ratio)) - min(1, divided(k, ratio))


def check_weight(k, d, t, observed):
    # Independent piecewise expression, including the formal source's inverse of zero.
    expected = Fraction(0)
    if d and t > k*d:
        expected = Fraction(min(d, t-k*d), t)
    require(observed == expected, "weight")


def profile(table, k, x):
    return {d for d, t in table.items() if 1 <= d <= x.__floor__()
            and k*x < t <= (k+1)*x}


def check_profile(table, k, x, observed):
    intervals = {d for d, t in table.items()
                 if max(d, Fraction(t, k+1)) <= x < Fraction(t, k)}
    require(observed == intervals, "endpoints")
    if all(t <= k*d for d, t in table.items()):
        require(not observed, "zero count")


def arithmetic():
    cap = 64
    table = preimages(cap)
    tests = windows = vanishing = controls = 0
    for k in range(1, 8):
        for d, t in itertools.product(range(24), range(179)):
            check_weight(k, d, t, weight(k, divided(t, d)))
            tests += 1
        # Partition the entire real interval [0,65) at every possible change.
        cuts = {Fraction(j) for j in range(cap+2)}
        cuts.update(Fraction(t, v) for t in table.values() for v in (k, k+1)
                    if Fraction(t, v) < cap+1)
        ordered = sorted(cuts)
        probes = cuts | {(x+y)/2 for x, y in zip(ordered, ordered[1:])}
        for x in sorted(probes - {0, cap+1}):
            observed = profile(table, k, x)
            check_profile(table, k, x, observed)
            windows += 1
            controls += bool(observed)
        if all(t <= k*d for d, t in table.items()):
            vanishing += 1
            # Each coefficient must vanish before any cancellation can occur.
            for d, t in table.items():
                require(divided(weight(k, divided(t, d)), d) == 0, "outer coefficient")
    require(vanishing and controls and profile(table, 1, Fraction(2)) == {2}, "non-vacuity")
    faults = reject(lambda: check_weight(2, 0, 1, 1), "weight")
    faults += reject(lambda: check_weight(1, 2, 3, 0), "weight")
    faults += reject(lambda: check_profile(table, 1, Fraction(1), {1}), "endpoints")
    faults += reject(lambda: check_profile(table, 1, Fraction(2), set()), "endpoints")
    print(f"Totients through {cap} | {len(table)} values | {tests} weights | "
          f"{windows} count probes | {controls} non-empty | {vanishing} bounded zero cases")
    return faults


# Sparse polynomials over Q[i]. Integers encode exponent triples in base 13.
# Every product has input degrees <= 6, so no digit can carry.
DEPTH = 6
BASE = 2*DEPTH + 1
AXES = (1, BASE, BASE**2)
ZERO = (Fraction(0), Fraction(0))
ONE = (Fraction(1), Fraction(0))
IDENTITY = {0: ONE}


def digits(key):
    return tuple((key // a) % BASE for a in AXES)


def order(key):
    return sum(digits(key))


def truncate(poly, degree):
    return {e: c for e, c in poly.items() if order(e) <= degree and c != ZERO}


def times(x, y):
    a, b = x
    c, d = y
    return a*c - b*d, a*d + b*c


def add_to(poly, key, value):
    a, b = poly.get(key, ZERO)
    c, d = value
    poly[key] = a+c, b+d


def multiply(p, q, degree):
    result: dict[int, tuple[Fraction, Fraction]] = {}
    for e, u in p.items():
        for f, v in q.items():
            if order(e+f) <= degree:
                add_to(result, e+f, times(u, v))
    return truncate(result, degree)


def inverse(p):
    # Recursively solve for coefficients of a right inverse by degree.
    a, b = p[0]
    norm = a*a + b*b
    result = {0: (a/norm, -b/norm)}
    for degree in range(1, DEPTH+1):
        for key, c in multiply(p, result, degree).items():
            if order(key) == degree:
                result[key] = times(c, (-a/norm, b/norm))
    return result


def check_unit(p, q):
    require(multiply(p, q, DEPTH) == IDENTITY, "unit")


def check_tower(levels):
    for r in range(1, len(levels)):
        require(truncate(levels[r], r-1) == levels[r-1], "projection")


def check_residue(poly, scalar):
    require(poly.get(0, ZERO) == scalar, "residue")


def check_ideal(basis, generators):
    # Span by the degree-one parameters in the truncated monomial basis.
    layer = basis
    for power in range(1, DEPTH+2):
        layer = {e+a for a in generators for e in layer if order(e+a) <= DEPTH}
        require(layer == {e for e in basis if order(e) >= power}, "ideal power")
        require(len(basis-layer) == math.comb(power+2, 3), "quotient length")


def check_power_series():
    basis = {i+j*BASE+k*BASE**2 for i, j, k in itertools.product(range(DEPTH+1), repeat=3)
             if i+j+k <= DEPTH}
    require(len(basis) == math.comb(DEPTH+3, 3), "dimension count")
    check_ideal(basis, AXES)
    samples = untruncated = 0
    for seed in range(1, 6):
        p = {e: (Fraction(e % 7 - seed, seed), Fraction(seed + e % 3, 2)) for e in basis}
        q = inverse(p)
        check_unit(p, q)
        check_residue(multiply(p, q, DEPTH), times(p[0], q[0]))
        levels = [truncate(p, r) for r in range(DEPTH+1)]
        check_tower(levels)
        recovered = {e: c for r, level in enumerate(levels)
                     for e, c in level.items() if order(e) == r}
        require(recovered == p, "recovery")
        for r, level in enumerate(levels):
            require(multiply(level, truncate(q, r), r) == IDENTITY, "unit projection")
            samples += 1
        tail = dict(p)
        del tail[0]
        parts = [{} for _ in AXES]
        for e, c in tail.items():
            j = next(j for j, x in enumerate(digits(e)) if x)
            parts[j][e-AXES[j]] = c
        rebuilt = {}
        for a, part in zip(AXES, parts):
            for e, c in multiply({a: ONE}, part, DEPTH).items():
                add_to(rebuilt, e, c)
        require(rebuilt == tail, "kernel generators")
        # Only test additivity of order when no term can be truncated.
        # Set the first 0, 1 or 2 variables to zero before multiplication.
        for eliminated in range(3):
            face = {e: c for e, c in p.items() if not any(digits(e)[:eliminated])}
            forms = [{e: c for e, c in face.items() if order(e) == r}
                     for r in range(DEPTH+1)]
            for i, j in itertools.product(range(DEPTH+1), repeat=2):
                if i+j <= DEPTH:
                    result = multiply(forms[i], forms[j], DEPTH)
                    require(result and {order(e) for e in result} == {i+j}, "initial form")
                    untruncated += 1
    faults = reject(lambda: check_ideal(basis, AXES[:2]), "ideal power")
    faults += reject(lambda: check_unit(p, {**q, 0: ZERO}), "unit")
    faults += reject(lambda: check_tower([{}] + levels[1:]), "projection")
    faults += reject(lambda: check_residue(tail, ONE), "residue")
    print(f"Three variables over Q[i] | {len(basis)} monomials | {DEPTH+1} ideal powers | "
          f"{samples} unit projections | {untruncated} homogeneous products")
    return faults


def printed_examples():
    # The manuscript also gives examples indexed by argument, not value.
    # Use inclusion-exclusion in the form of a prime sieve.
    phi = list(range(257))
    for p in range(2, 257):
        if phi[p] == p:
            for i in range(p, 257, p):
                phi[i] -= phi[i] // p
    first = {phi[n]: n for n in range(256, 0, -1)}
    small = (1, 2, 4, 6, 8, 10, 12)
    require(len(first) == 80 and tuple(first[d] for d in small) == (1, 3, 5, 7, 15, 11, 13),
            "argument example")
    require(max(Fraction(first[d], d) for d in small) == Fraction(15, 8) and
            max(Fraction(t, d) for d, t in first.items()) == Fraction(255, 128), "sample maxima")
    for k in range(0, 6):
        # Compare aggregate counts at quarter points to a difference array
        # over 4*x. A zero slope has no finite right endpoint.
        changes = [0]*1026
        for d, t in first.items():
            left = max(4*d, (4*t+k)//(k+1))
            right = min((4*t+k-1)//k if k else 1025, 1025)
            if left < right:
                changes[left] += 1
                changes[right] -= 1
            require((left < right) == (t > k*d), "seed support")
            check_weight(k, d, t, weight(k, Fraction(t, d)))
        running = 0
        for i in range(1025):
            running += changes[i]
            require(len(profile(first, k, Fraction(i, 4))) == running, "quarter window")

    # Test the stated multinomial coefficients by the local inverse equation.
    scale = (Fraction(1, 2), Fraction(-2, 3), Fraction(3, 5))
    inverse_terms = {}
    for i, j, k in itertools.product(range(8), repeat=3):
        n = i+j+k
        if n <= 7:
            inverse_terms[i, j, k] = (math.comb(n, i)*math.comb(n-i, j)
                                      * scale[0]**i * scale[1]**j * scale[2]**k)
    require(len(inverse_terms) == 120, "degree seven")
    for e, coefficient in inverse_terms.items():
        correction = Fraction(0)
        for index, slope in enumerate(scale):
            parent = list(e)
            parent[index] -= 1
            correction += slope * inverse_terms.get(tuple(parent), 0)
        require(coefficient - correction == int(sum(e) == 0), "linear inverse")

    # Enumerate words contributing to the quotient without iterating the
    # polynomial equation. Each letter increases the (X,Y)-order by one.
    # The shift kills a word as soon as a prefix has negative T-exponent.
    quot = {}
    for length in range(8):
        for word in itertools.product((-2, -1, 1), repeat=length):
            if all(h >= 0 for h in itertools.accumulate(word)):
                height = sum(word)
                y = word.count(-1)
                label = (length-y, y, height)
                quot[label] = quot.get(label, 0) + 1
    require(quot[0, 0, 0] == 1, "quotient unit")
    for precision in range(1, 9):
        coefficients = {}
        for (x, y, t), c in quot.items():
            for dx, dy, dt, sign in ((0, 0, 2, 1), (1, 0, 0, -1),
                                     (0, 1, 1, -1), (1, 0, 3, -1)):
                if x+y+dx+dy < precision:
                    label = (x+dx, y+dy, t+dt)
                    coefficients[label] = coefficients.get(label, 0) + sign*c
        high = {e: v for e, v in coefficients.items() if v and (e[2] >= 2 or e[:2] == (0, 0))}
        require(high == {(0, 0, 2): 1}, "prepared quadratic")
    print("Examples | 80 first occurrences | 6150 quarter points | "
          "120 inverse coefficients | 8 quadratic precisions")


if __name__ == '__main__':
    printed_examples()
    count = arithmetic() + check_power_series()
    require(count == 8, "mutation count")
    print(f"PASS | {count} mutations rejected | finite checks only")
