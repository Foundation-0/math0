"""Independent exact check for the #311 finite certificate. Read one JSON file."""

from bisect import bisect_left
from fractions import Fraction
from math import comb, gcd, isqrt, prod
import json
import sys


def demand(ok, why):
    if not ok:
        raise ValueError(why)


def object_without_repetition(pairs):
    obj = {}
    for key, value in pairs:
        demand(key not in obj, "duplicate object key")
        obj[key] = value
    return obj


def noninteger(token):
    raise ValueError("non-integer numeric literal")


def array(value, size=None):
    demand(type(value) is list, "array required")
    if size is not None:
        demand(len(value) == size, "incorrect array length")
    return value


def naturals(value, size=None):
    for entry in array(value, size):
        demand(type(entry) is int and entry >= 0, "nonnegative integer required")
    return value


def rational(pair):
    a, b = naturals(pair, 2)
    demand(a > 0 and b > 0 and gcd(a, b) == 1, "positive reduced fraction required")
    return Fraction(a, b)


def increasing(values):
    return all(a < b for a, b in zip(values, values[1:]))


def prime(p):
    return p >= 2 and all(p % n for n in range(2, isqrt(p) + 1))


def check_lift(witness):
    k, primes, m, denominators = array(witness, 4)
    naturals([k, m])
    demand(k >= 2, "cofactor cutoff too small")
    demand(increasing(naturals(primes)), "unsorted or repeated primes")
    demand(all(p > k and prime(p) for p in primes), "bad prime")
    D = prod(primes)
    demand(0 < m < D, "invalid numerator for lift")
    demand(increasing(naturals(denominators)), "denominators must be strictly increasing")
    labels = {p: 0 for p in primes}
    target = Fraction(D - m, D)
    for n in denominators:
        demand(n > 0, "zero denominator")
        odd = n // (n & -n)
        if odd <= k:
            demand(n <= 4 * k**3, "core denominator too large")
        else:
            p = gcd(n, D)
            demand(p in labels and n // p <= k, "invalid prime block")
            labels[p] += pow(n // p, -1, p)
        target -= Fraction(1, n)
    for p, z in labels.items():
        demand((z * (D // p) + m) % p == 0, "incompatible residue")
    demand(target == 0, "incorrect lifted sum")


def maximum(rows, levels):
    # Once z arrives the entire row in x,y,z can be scored. Two trailing
    # zeroes close the last rows, whose absent coefficients are all zero.
    recent = {(0, 0): 0}
    alphabet = ((0,), (0, 2), (0, 1, 2, 3))
    for i, level in enumerate(levels + [0, 0]):
        # Distinct powers of ten dominate the sum of up to two earlier
        # labels. This realizes the upper relaxation for all rows at once.
        choices = (10**(i + 1),) if level == 3 else alphabet[level]
        updated = {}
        for (x, y), value in recent.items():
            for z in choices:
                score = value
                if i >= 2:
                    forms = (x, x - y, x - z, x - y - z, x - y + z, x + y - z)
                    score += sum(w for w, v in zip(rows[i - 2], forms) if v != 0)
                key = (y, z)
                if score > updated.get(key, -1):
                    updated[key] = score
        recent = updated
    return recent[0, 0]


def positive_on_interval(coeff, lo, hi):
    # Horner's rule, homogenized by 1+t at each step. Coefficients are
    # stored in ascending order starting with the constant term.
    h = [coeff[-1]]
    for degree, c in enumerate(reversed(coeff[:-1]), 1):
        new = [c * comb(degree, j) for j in range(degree + 1)]
        for j, a in enumerate(h):
            new[j] += lo * a
            new[j + 1] += hi * a
        h = new
    demand(all(x > 0 for x in h), "interval positivity test failed")


def check_records(rows, steps, rate):
    c = rational(rate)
    demand(c == Fraction(2031811, 2500000), "wrong rate")
    lo, cap = Fraction(43, 40), Fraction(1077, 1000)
    hi = Fraction(5, 2) / c - 2
    demand(1 < lo < hi < cap, "invalid record range")
    quadratic = 2 * c * lo**2 + (4 * c - Fraction(34, 3)) * lo + 9 * c - Fraction(1, 2)
    demand(quadratic > 0, "quadratic check failed")
    size = 15
    oldest = [0] * size
    for i, row in enumerate(array(rows, size)):
        for w, lag in zip(naturals(row, 6), (0, 1, 2, 2, 2, 2)):
            if w:
                demand(i + lag < size, "term involves an absent variable")
                oldest[i + lag] += w
    demand(sum(oldest) == 376, "weight total mismatch")
    heights = [0] * size
    costs = [Fraction()] * size
    last = [Fraction(2), Fraction(2)]
    previous = 0
    for event in array(steps, 3 * size):
        i, j, bound = naturals(event, 3)
        demand(i < size and heights[i] + 1 == j <= 3, "invalid alphabet change")
        heights[i] = j
        for end, q in enumerate((lo, cap)):
            t = q**(-i) / j
            demand(t < last[end], "incorrect step order")
            last[end] = t
        demand(bound == maximum(rows, heights), "incorrect relaxed optimum")
        demand(previous <= bound, "decreasing optimum")
        costs[i] += Fraction(bound - previous, j)
        previous = bound
    demand(heights == [3] * size and previous == 376, "incomplete schedule")
    poly = [Fraction()] * (size + 1)
    for i in range(size):
        poly[size - i] += c * oldest[i]
        poly[size - i - 1] -= costs[i]
    positive_on_interval(poly, lo, hi)
    # Repeat at the tighter endpoint without estimating the root or derivative.
    finer = Fraction(81272439812448, 10**14)
    demand(Fraction(3,4) < finer < c and
           2*finer*lo**2+(4*finer-Fraction(34,3))*lo+9*finer-Fraction(1,2) > 0,
           "finer bootstrap failed")
    for i in range(size):
        poly[size-i] += (finer-c)*oldest[i]
    top = Fraction(5,2)/finer-2
    demand(lo < top < cap, "finer interval failed")
    positive_on_interval(poly, lo, top)


def check_gaps(claims):
    targets = [rational(pair) for pair in array(claims, 32)]
    # Enumerate exact complements from denominators 1..16. For the larger
    # heights add right sums incrementally and compare in a common lattice.
    left = {Fraction(1)}
    for n in range(1, 17):
        d = Fraction(1, n)
        left |= {a - d for a in left}
        actual = min(abs(a) for a in left if a)
        demand(actual == targets[n - 1], f"gap at {n}")
    unit = prod(range(1, 33))

    def encode(z):
        return z.numerator * (unit // z.denominator)

    marks = sorted(encode(x) for x in left)
    best = encode(actual)
    right = {Fraction()}
    for n in range(17, 33):
        d = Fraction(1, n)
        fresh = {a + d for a in right} - right
        for y in fresh:
            b = encode(y)
            pos = bisect_left(marks, b)
            # A duplicate of b itself has zero distance and must be skipped.
            for t in marks[max(0, pos - 1):pos + 2]:
                if t != b:
                    best = min(best, abs(t - b))
        right.update(fresh)
        demand(Fraction(best, unit) == targets[n - 1], f"gap at {n}")


def main():
    demand(len(sys.argv) == 2, "expected one certificate file")
    with open(sys.argv[1], encoding="utf-8") as stream:
        cert = json.load(stream, parse_float=noninteger, parse_constant=noninteger,
                         object_pairs_hook=object_without_repetition)
    demand(type(cert) is dict and set(cert) == {"rows", "steps", "rate", "gaps", "lifts"},
           "invalid root schema")
    for witness in array(cert["lifts"], 4):
        check_lift(witness)
    check_records(cert["rows"], cert["steps"], cert["rate"])
    check_gaps(cert["gaps"])
    print("PASS")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, RecursionError) as exc:
        print("REJECT", exc, file=sys.stderr)
        sys.exit(1)
