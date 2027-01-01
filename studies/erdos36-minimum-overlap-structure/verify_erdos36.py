#!/usr/bin/env python3
"""Exact verification for the minimum overlap constant mu (Erdos problem 36).

Conventions: f: [-1,1] -> [0,1] has integral 1, f = 0 outside, g = 1 - f on [-1,1] and g = 0 outside,
M_f(x) = int f(t) g(x+t) dt, and mu = inf_f max_x M_f(x).
All arithmetic uses int and Fraction. Trigonometric numbers are integer enclosures with a proved error.
The certificates are read from erdos36_certificates.json.

Usage: verify_erdos36.py [--jobs N]     1 <= N <= 4
Exit codes: 0 every check holds, 1 a check fails, 2 usage error.
"""
import json
import os
import random
import sys
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, isqrt

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = "erdos36_certificates.json"
HALF = Q(1, 2)

# claimed values, quoted in the paper
LOWER = Q(3806, 10000)
ANTI = Q(41, 100)
LOCAL = Q(38089, 100000)
UPPER_CLAIM = Q(380882362, 10 ** 9)
EVEN_CLAIM = Q(380907440, 10 ** 9)
WALL = Q(38072, 100000)
PIN = (Q(0), Q(3898434, 10 ** 7), Q(0))
WHITE = Q(379005, 10 ** 6)
MOSER = Q(356393, 10 ** 6)
WETCH = Q(380627425, 10 ** 9)  # lower bound of J. Wetch, as recorded by MathWorld
TABLE_LOWER, TABLE_UPPER = Q(38076031, 10 ** 8), Q(380854836204745776345931, 10 ** 24)  # entries of the public table
# reported upper bounds of other authors, as printed in the sources; the source of 1996 prints 0.382002 followed by dots
GEORGIEV, HAUGLAND = Q(380924, 10 ** 6), Q(3809268534330870, 10 ** 16)
PREFIX_1996 = (Q(382002, 10 ** 6), Q(382003, 10 ** 6))  # the number lies in this interval, the right end excluded
# exact maxima of the two witnesses and of the averaged overlap, as printed in the paper
UPPER_EXACT = Q(8633597276311755431699483, 22667359117774297025740800)
EVEN_EXACT = Q(4604888387070102497298769, 12089258196146291747061760)
WALL_EXACT = Q(214325472665603890063, 562949953421312000000)
BOX = {"E": (Q(0), Q(6, 1000)), "c1": (Q(375, 1000), Q(403, 1000)), "d1": (Q(-75, 10000), Q(15, 1000))}


class DataError(ValueError):
    """the data file is malformed"""


def strict_json(text):
    """JSON with integers only; duplicate keys, inexact numbers and non-finite constants are refused"""
    def pairs(items):
        if len({k for k, _ in items}) != len(items):
            raise DataError("duplicate key")
        return dict(items)

    def refuse(token):
        raise DataError(f"number {token[:20]} is not an integer")

    return json.loads(text, object_pairs_hook=pairs, parse_float=refuse, parse_constant=refuse)


def load():
    with open(os.path.join(HERE, DATA), encoding="ascii") as handle:
        return strict_json(handle.read())


# ---------------------------------------------------------------- shape of the data

# part: number of frequencies, branched modes, certificates, resolved leaves, retained leaves
SHAPE = {"lower": (24, [2, 16], 45, 203, 0), "antisymmetric": (20, [2], 5, 6, 0), "localisation": (24, [2], 19, 118, 92)}
STEPS = {"upper": (1200, 1 << 40), "even": (160, 1 << 40)}
SECTIONS = {"lower", "antisymmetric", "localisation", "upper", "even", "mixtures", "pairs", "psd_pair", "wall"}
PAIR_KEYS = [(n, t) for n in (4, 5, 6) for t in (False, True)]
MAGNITUDE = 1 << 32  # every certificate number is below this in absolute value; used in the error budget of linear_part
ARITY = {"b": 2, "s": 3, "a": 3, "m": 1}  # rows of the triple dual: bound, sum facet, difference facet, overlap
UNRESOLVED = 10 ** 6


def whole(x, low, high):
    return type(x) is int and low <= x <= high


def wholes(xs, length, low, high):
    return type(xs) is list and len(xs) == length and all(whole(x, low, high) for x in xs)


def ratio(z):
    """a reduced fraction [p, q] with q > 0"""
    return type(z) is list and len(z) == 2 and type(z[0]) is int and type(z[1]) is int and z[1] > 0 and gcd(*z) == 1


def ratios(zs, length):
    return type(zs) is list and len(zs) == length and all(ratio(z) for z in zs)


def keys_ok(d, *names):
    return type(d) is dict and set(d) == set(names)


def certificate_ok(ce, count, modes):
    top, few = MAGNITUDE - 1, 1 + 2 * len(modes)
    return (keys_ok(ce, "u", "p", "q", "z", "g", "c")
            and all(wholes(ce[k], size, -top, top) for k, size in (("u", 4), ("p", count), ("q", count), ("g", few), ("c", few)))
            and type(ce["z"]) is list and len(ce["z"]) == count and all(wholes(z, 2, -top, top) for z in ce["z"]))


def part_ok(part, shape):
    count, modes, number, _, _ = shape
    return (keys_ok(part, "ms", "S", "certs", "tree") and part["ms"] == list(range(1, count + 1)) and part["S"] == modes
            and wholes(part["ms"], count, 1, count) and wholes(part["S"], len(modes), 1, count)
            and type(part["certs"]) is list and len(part["certs"]) == number and all(certificate_ok(ce, count, modes) for ce in part["certs"]))


def tree_ok(part, shape):
    """legal codes, every certificate used, no certificate stored twice, prescribed numbers of leaves"""
    _, modes, number, resolved, retained = shape
    tree, certs = part["tree"], part["certs"]
    if type(tree) is not list or not all(whole(c, -1 - 2 * len(modes), number - 1) or type(c) is int and c == UNRESOLVED for c in tree):
        return False
    used = [c for c in tree if 0 <= c < UNRESOLVED]
    return (set(used) == set(range(len(certs))) and (len(used), tree.count(UNRESOLVED)) == (resolved, retained)
            and all(a != b for a, b in combinations(certs, 2)))


def steps_ok(entry, shape):
    n, d = shape
    return keys_ok(entry, "a", "D") and whole(entry["D"], d, d) and wholes(entry["a"], n, 0, d)


def wall_ok(part):
    return (keys_ok(part, "N", "D", "weights", "f") and whole(part["N"], 64, 64) and whole(part["D"], 1 << 22, 1 << 22)
            and wholes(part["weights"], 30, 1, 10 ** 7) and type(part["f"]) is list and len(part["f"]) == 30
            and all(wholes(f, 64, 0, 1 << 22) for f in part["f"]) and all(a != b for a, b in combinations(part["f"], 2)))


def set_ok(s, n):
    """n distinct elements of {0,...,2n-1} in increasing order, so that the bit mask of s has exactly n bits"""
    return wholes(s, n, 0, 2 * n - 1) and all(a < b for a, b in zip(s, s[1:]))


def mixtures_ok(entries):
    if type(entries) is not list or not all(keys_ok(e, "n", "value", "support", "dual") for e in entries):
        return False
    if [e["n"] for e in entries] != list(range(2, 9)) or not all(type(e["n"]) is int for e in entries):
        return False
    return all(ratio(e["value"]) and ratios(e["dual"], 2 * e["n"] - 1) and type(e["support"]) is list and e["support"]
               and all(type(z) is list and len(z) == 2 and set_ok(z[0], e["n"]) and ratio(z[1]) for z in e["support"])
               and all(a[0] != b[0] for a, b in combinations(e["support"], 2)) for e in entries)


def orbit_of(i, j, size):
    """representative of the pair {i,j} under reversal"""
    return min(tuple(sorted((i, j))), tuple(sorted((size - 1 - i, size - 1 - j))))


def diagonal_free(rows):
    """the diagonal is 1/2 by definition, so an entry (i,i) in the data is an error"""
    return all(z[0] != z[1] for z in rows)


def orbits_ok(rows, size):
    """exactly one entry [i, j, value] with i < j for each orbit of pairs under reversal"""
    if type(rows) is not list or not all(type(z) is list and len(z) == 3 and wholes(z[:2], 2, 0, size - 1) and ratio(z[2]) for z in rows):
        return False
    return (diagonal_free(rows) and all(i < j for i, j, _ in rows)
            and sorted(orbit_of(i, j, size) for i, j, _ in rows) == sorted({orbit_of(i, j, size) for i, j in combinations(range(size), 2)}))


def dual_rows_ok(rows, size):
    """known kind, prescribed number of distinct indices in range, one multiplier, no row twice"""
    if type(rows) is not list or not all(type(z) is list and len(z) >= 3 and type(z[0]) is str and z[0] in ARITY for z in rows):
        return False
    return (all(wholes(z[1:-1], ARITY[z[0]], 1 if z[0] == "m" else 0, size - 1) and len(set(z[1:-1])) == ARITY[z[0]] and ratio(z[-1]) for z in rows)
            and len({tuple(z[:-1]) for z in rows}) == len(rows))


def pairs_ok(entries):
    if type(entries) is not list or not all(type(e) is dict and "n" in e and "triple" in e for e in entries):
        return False
    if [(e["n"], e["triple"]) for e in entries] != PAIR_KEYS or not all(type(e["n"]) is int and type(e["triple"]) is bool for e in entries):
        return False
    for e in entries:
        size, extra = 2 * e["n"], ("dual", "mu") if (e["n"], e["triple"]) == (5, True) else ()
        if not (keys_ok(e, "n", "triple", "value", "x", *extra) and ratio(e["value"]) and orbits_ok(e["x"], size)):
            return False
        if extra and not (dual_rows_ok(e["dual"], size) and ratios(e["mu"], size)):
            return False
    return True


def input_faults(data):
    """names of the sections that do not have the prescribed shape"""
    if not keys_ok(data, *SECTIONS):
        return ["sections"]
    out = [name for name, shape in SHAPE.items() if not (part_ok(data[name], shape) and tree_ok(data[name], shape))]
    out += [name for name, shape in STEPS.items() if not steps_ok(data[name], shape)]
    out += [name for name, test in (("wall", wall_ok), ("mixtures", mixtures_ok), ("pairs", pairs_ok)) if not test(data[name])]
    return out + ([] if orbits_ok(data["psd_pair"], 10) else ["psd_pair"])


# ---------------------------------------------------------------- decimals


def rounded_up(value, text):
    """text is the least decimal with its number of digits that is strictly above value"""
    return Q(text) - Q(1, 10 ** len(text.partition(".")[2])) <= value < Q(text)


def begins(value, text):
    """long division of integers: the decimal expansion of value in (0,1) begins with text"""
    digits = text.partition(".")[2]
    return text == "0." + str(value.numerator * 10 ** len(digits) // value.denominator).zfill(len(digits))


# ---------------------------------------------------------------- step functions


def step_value(cuts, vals, t):
    for i, v in enumerate(vals):
        if cuts[i] < t < cuts[i + 1]:
            return v
    return Q(0)


def correlate(cuts1, vals1, cuts2, vals2, x):
    """int a(t) b(x+t) dt for two step functions, by merging the break points"""
    pts = sorted(set(cuts1) | {c - x for c in cuts2})
    total = Q(0)
    for p, q in zip(pts, pts[1:]):
        mid = (p + q) * HALF
        total += (q - p) * step_value(cuts1, vals1, mid) * step_value(cuts2, vals2, mid + x)
    return total


def overlap(cuts, vals, x):
    return correlate(cuts, vals, cuts, [1 - v for v in vals], x)


def random_step(rng, pieces, uniform=False):
    """a step function on [-1,1] with values in [0,1] and integral 1"""
    while True:
        cuts = [Q(-1) + Q(2 * i, pieces) for i in range(pieces + 1)]
        if not uniform:
            cuts = [Q(-1)] + sorted(Q(k, 60) for k in rng.sample(range(-59, 60), pieces - 1)) + [Q(1)]
        vals = [Q(rng.randint(0, 12), 12) for _ in range(pieces)]
        mass = sum(v * (b - a) for v, a, b in zip(vals, cuts, cuts[1:]))
        if mass == 0:
            continue
        vals = [v * Q(1) * Q(mass.denominator, mass.numerator) for v in vals]
        if max(vals) <= 1:
            return cuts, vals


def knots(cuts):
    return sorted({b - a for a in cuts for b in cuts})


def uniform_overlaps(a, d):
    """N equal steps on [-1,1], heights a_i/d; returns {k: N*d*d/2 * M(2k/N)} by one product of large integers"""
    n = len(a)
    width = 2 * d.bit_length() + n.bit_length() + 2
    size = (width + 7) // 8
    pack = lambda v: int.from_bytes(b"".join(z.to_bytes(size, "little") for z in v), "little")
    product = pack(a[::-1]) * pack([d - z for z in a])
    raw = product.to_bytes(2 * n * size, "little")
    return {j - (n - 1): int.from_bytes(raw[j * size:(j + 1) * size], "little") for j in range(2 * n - 1)}


def uniform_max(a, d):
    m = uniform_overlaps(a, d)
    top = max(m.values())
    return Q(2 * top, len(a) * d * d), min(k for k, v in m.items() if v == top)


# ---------------------------------------------------------------- trigonometric tables

BITS = 80
GUARD = BITS + 20
LEVEL = 13  # x = j / 2^LEVEL


def pi_scaled(bits):
    """pi * 2^bits, error below 2^8, by Machin's formula"""
    one = 1 << (bits + 16)

    def arctan_inverse(k):
        term = one // k
        total, n, sign = term, 1, -1
        while term:
            term //= k * k
            n += 2
            total += sign * (term // n)
            sign = -sign
        return total

    return (16 * arctan_inverse(5) - 4 * arctan_inverse(239)) >> 16


PI = pi_scaled(GUARD)
PI_LOW, PI_HIGH = Q(PI - 256, 1 << GUARD), Q(PI + 256, 1 << GUARD)


def cosine_table():
    """entry i is cos(pi i / 2^(LEVEL+1)) * 2^BITS with an error below 4"""
    turn = 1 << (LEVEL + 1)
    half = turn // 2
    first = [0] * (half + 1)
    for i in range(half // 2 + 1):
        x = PI * i // turn
        square = x * x >> GUARD
        for start, slot in ((0, i), (1, half - i)):
            term = total = x if start else 1 << GUARD
            k = start
            while abs(term) > 1:
                term = -(term * square >> GUARD) // ((k + 1) * (k + 2))
                k += 2
                total += term
            first[slot] = total >> 20
    table = [0] * (2 * turn)
    for i, c in enumerate(first):
        table[i] = c
        table[turn - i] = -c
        table[turn + i] = -c
        table[(2 * turn - i) % (2 * turn)] = c
    return table


COS = cosine_table()
MASK = len(COS) - 1
QUARTER = len(COS) // 4


def cos_at(m, j):
    """cos(pi m x / 2) * 2^BITS at x = j / 2^LEVEL"""
    return COS[(m * j) & MASK]


def sin_at(m, j):
    return COS[(m * j - QUARTER) & MASK]


def turn_cos(r):
    """cos(pi r) * 2^GUARD for rational r, error below 2^12: exact reduction to [0, 1/2], then the Taylor series"""
    r = r % 2
    r = min(r, 2 - r)
    sign = 1
    if r > HALF:
        r, sign = 1 - r, -1
    x = PI * r.numerator // r.denominator
    square = x * x >> GUARD
    term = total = 1 << GUARD
    j = 0
    while abs(term) > 1:
        term = -(term * square >> GUARD) // ((j + 1) * (j + 2))
        j += 2
        total += term
    return sign * total


# Each number returned by cell_moments has an error below this. The two cosines contribute 2 * 2 * 2^12 / (m pi 2^GUARD)
# < 2^-87, and the error 2^8 of PI changes a value of size at most 4/(m pi) by less than 2^-91.
MOMENT_ERROR = Q(1, 1 << 86)


def moment_radius(n):
    """error of a sum of n tabulated cell moments with factors in [0,1]"""
    return n * MOMENT_ERROR


def cell_moments(m, n):
    """integrals of cos(pi m x/2) and sin(pi m x/2) over the n equal cells of [-1,1], error below MOMENT_ERROR"""
    at = [Q(m, 2) * (Q(2 * i, n) - 1) for i in range(n + 1)]
    c, s = [turn_cos(r) for r in at], [turn_cos(r - HALF) for r in at]
    return [Q(2 * (v - u), m * PI) for u, v in zip(s, s[1:])], [Q(2 * (u - v), m * PI) for u, v in zip(c, c[1:])]


def moments(modes, a, d):
    """E (exact) and the pairs int f cos(pi m x/2), int f sin(pi m x/2) for equal steps with heights a_i/d in [0,1];
    the error of each integral is below moment_radius(len(a))"""
    n = len(a)
    out = [Q(sum(v * (2 * i + 1 - n) for i, v in enumerate(a)) * 2, d * n * n)]
    for m in modes:
        out += [sum(v * w for v, w in zip(a, row, strict=True)) * Q(1, d) for row in cell_moments(m, n)]
    return out


# ---------------------------------------------------------------- independent trigonometry, used only to test the tables

FINE = 160


def arctan_enclosure(k, terms):
    """arctan(1/k) between two consecutive partial sums of its alternating series, exact"""
    total = sum(Q((-1) ** i, (2 * i + 1) * k ** (2 * i + 1)) for i in range(2 * terms))
    return total, total + Q(1, (4 * terms + 1) * k ** (4 * terms + 1))


def fine_pi():
    """integer P with P <= pi 2^FINE < P + 2, from pi/4 = arctan(1/2) + arctan(1/3)"""
    low, high = [4 * (a + b) * (1 << FINE) for a, b in zip(arctan_enclosure(2, 50), arctan_enclosure(3, 50))]
    if not high < low.__floor__() + 2:
        raise ArithmeticError("series too short")
    return low.__floor__()


FINE_PI = fine_pi()


def fine_cos(top, bottom):
    """cos(pi top/bottom) * 2^FINE, error below 2^8: reduction to [0, pi/4], then at most 40 Taylor terms, each with at
    most 4 units of rounding"""
    top %= 2 * bottom
    top = min(top, 2 * bottom - top)
    sign = 1
    if 2 * top > bottom:
        top, sign = bottom - top, -1
    odd = 4 * top > bottom
    x = FINE_PI * (bottom - 2 * top) // (2 * bottom) if odd else FINE_PI * top // bottom
    square = x * x >> FINE
    term = total = x if odd else 1 << FINE
    k = int(odd)
    while abs(term) > 1:
        term = -((term * square >> FINE) // ((k + 1) * (k + 2)))
        total += term
        k += 2
    return sign * total


def fine_sin(top, bottom):
    """sin(pi top/bottom) * 2^FINE = cos(pi (top/bottom - 1/2)) * 2^FINE, same error"""
    return fine_cos(2 * top - bottom, 2 * bottom)


def reference_pi_ok(p):
    """p <= pi 2^FINE < p + 2, with rational bounds for pi from another formula, pi = 16 arctan(1/5) - 4 arctan(1/239)"""
    (a, b), (c, d) = arctan_enclosure(5, 20), arctan_enclosure(239, 8)
    low, high = (16 * a - 4 * d) * (1 << FINE), (16 * b - 4 * c) * (1 << FINE)
    return p <= low <= high < p + 2


def algebraic_cosines_ok():
    """fine_cos and fine_sin at the full precision 2^FINE: exact at multiples of a quarter turn; elsewhere the exact value lies
    strictly within 256 units, because an integer polynomial changes its sign between the two ends"""
    one, ok = 1 << FINE, True
    for k, value in enumerate((one, 0, -one, 0, one)):
        ok = ok and fine_cos(k, 2) == value == fine_sin(k + 1, 2) and fine_cos(-k, 2) == value
    ok = ok and fine_cos(0, 1) == one and fine_cos(1, 1) == -one
    for top, bottom, half in ((1, 3, 1), (2, 3, -1), (4, 3, -1), (5, 3, 1)):  # the cosine is 1/2 or -1/2
        ok = ok and abs(2 * fine_cos(top, bottom) - half * one) < 512
    for top, bottom, half in ((1, 6, 1), (5, 6, 1), (7, 6, -1), (-1, 6, -1)):  # the sine is 1/2 or -1/2
        ok = ok and abs(2 * fine_sin(top, bottom) - half * one) < 512
    # (value, a, b, c): a root of a t^2 + b t + c near value
    roots = [(fine_cos(1, 4), 2, 0, -1), (fine_sin(1, 4), 2, 0, -1), (fine_cos(3, 4), 2, 0, -1), (fine_cos(1, 6), 4, 0, -3), (fine_sin(1, 3), 4, 0, -3),
             (fine_cos(1, 5), 4, -2, -1), (fine_cos(2, 5), 4, 2, -1), (fine_sin(1, 10), 4, 2, -1), (fine_sin(3, 10), 4, -2, -1)]
    near = (one * 7071 // 10000, one * 7071 // 10000, -one * 7071 // 10000, one * 866 // 1000, one * 866 // 1000,
            one * 809 // 1000, one * 309 // 1000, one * 309 // 1000, one * 809 // 1000)
    for (value, a, b, c), about in zip(roots, near, strict=True):
        left, right = [a * t * t + b * t * one + c * one * one for t in (value - 256, value + 256)]
        ok = ok and abs(value - about) < one >> 9 and left * right < 0
    return ok


def rotation_cosines():
    """cos(pi i / 2^(LEVEL+1)) * 2^FINE for i = 0..2^LEVEL without pi and without a series: half-angle formulas with integer
    square roots, then repeated rotation. With 40 more bits every step adds less than 8 units, so the error is below 1."""
    bits = FINE + 40
    one = 1 << bits
    c, s = 0, one
    for _ in range(LEVEL):
        c = isqrt((one + c) << (bits - 1))
        s = (s << (bits - 1)) // c
    x, y, out = one, 0, []
    for _ in range((1 << LEVEL) + 1):
        out.append(x >> 40)
        x, y = (x * c - y * s) >> bits, (y * c + x * s) >> bits
    return out


def fine_table():
    """the numbers cos(pi i / 2^(LEVEL+1)) again, from fine_cos"""
    if not FINE_COS:
        turn = 1 << (LEVEL + 1)
        first = [fine_cos(i, turn) for i in range(turn + 1)]
        FINE_COS.extend(first + first[-2:0:-1])
    return FINE_COS


FINE_COS = []


def run_enclosure(const, lin, quad, act, runs):
    """enclosure of the integral of F over the intervals [a,b]/2^LEVEL in runs, from the fine numbers only"""
    table = fine_table()
    poly = wave = Q(0)
    for a, b in runs:
        x, y = Q(a, 1 << LEVEL), Q(b, 1 << LEVEL)
        poly += const * (y - x) + lin * (y * y - x * x) * HALF + quad * (y ** 3 - x ** 3) * Q(1, 3)
    for m, u, v in act:
        total = 0
        for a, b in runs:
            total += u * (table[(m * b - QUARTER) & MASK] - table[(m * a - QUARTER) & MASK]) - v * (table[m * b & MASK] - table[m * a & MASK])
        wave += Q(2 * total, m)
    centre = poly + wave * Q(1, FINE_PI)
    # 2 end points per run with 2^8 units each and 2/(m pi) < 1; the error of FINE_PI adds less than 2 units per run
    error = Q(sum(abs(u) + abs(v) for _, u, v in act) * len(runs) * (2 * 256 + 2), 1 << FINE)
    return centre - error, centre + error


def integral_floor(const, lin, quad, act, lo, hi):
    """lower bound for the integral of F_+ over [lo,hi]: the integral of F over the union of those cells of width 1/256
    where F is positive at the midpoint. This is a lower bound for every choice of cells."""
    table, half = fine_table(), 1 << (LEVEL - 9)
    runs = []
    for left in range(lo << LEVEL, hi << LEVEL, 2 * half):
        j = left + half
        value = (const << FINE) + (lin * j << (FINE - LEVEL)) + (quad * j * j << (FINE - 2 * LEVEL))
        value += sum(a * table[m * j & MASK] + b * table[(m * j - QUARTER) & MASK] for m, a, b in act)
        if value > 0:
            if runs and runs[-1][1] == left:
                runs[-1][1] = left + 2 * half
            else:
                runs.append([left, left + 2 * half])
    return run_enclosure(const, lin, quad, act, runs)[0]


# ---------------------------------------------------------------- integrals of positive parts


def harmonics(p, q, ms):
    return [(m, a, b) for m, a, b in zip(ms, p, q, strict=True) if a or b]


def run_bound(const, lin, quad, act, runs):
    """upper bound, times 2^BITS, for the integral of F over the intervals [a,b]/2^LEVEL in runs. The primitive of
    a cos + b sin is (2/(pi m)) (a sin - b cos) with 2/(pi m) < 1. Each cosine has an error below 4 units, so one end point
    costs at most 4 (|a|+|b|) and one run at most 8 (|a|+|b|)."""
    size = sum(abs(a) + abs(b) for _, a, b in act)
    lcm = 1
    for m, _, _ in act:
        lcm = lcm * m // gcd(lcm, m)

    def primitive(j):
        x = Q(j, 1 << LEVEL)
        poly = x * (const + x * (lin * HALF + x * quad * Q(1, 3)))
        return poly * (1 << BITS), sum((a * sin_at(m, j) - b * cos_at(m, j)) * (lcm // m) for m, a, b in act)

    poly, trig = Q(0), 0
    for a, b in runs:
        (u, s), (v, t) = primitive(a), primitive(b)
        poly += v - u
        trig += t - s
    wave = Q(2 * trig, lcm)
    wave = max(wave * Q(PI_LOW.denominator, PI_LOW.numerator), wave * Q(PI_HIGH.denominator, PI_HIGH.numerator))
    return poly + wave + 8 * size * len(runs)


def positive_integral(shift, const, lin, quad, p, q, ms, lo, hi):
    """Upper bound for the integral over [lo,hi] of the positive part of
    F(x) = const + lin x + quad x^2 + sum_m p_m cos(pi m x/2) + q_m sin(pi m x/2),
    all coefficients being integers over 2^shift.

    On a cell of width h the function differs from its chord by at most D2 h^2/8, D2 >= max |F''|.
    Cells where F is certainly positive are integrated exactly, cells where F is certainly negative give 0,
    the others are halved down to width 2^-LEVEL and then bounded by the trapezium of the raised chord.
    Error budget in units of 2^-BITS: a value of F has an error below error = 4 size + 1 (table entries) and rise adds 1
    for its own floor; curve adds 1 per frequency for its floor and uses pi^2/4 < 2.4675.
    """
    act = harmonics(p, q, ms)
    size = sum(abs(a) + abs(b) for _, a, b in act)
    curve = 2 * abs(quad) + sum((abs(a) + abs(b)) * m * m * 24675 // 10000 + 1 for m, a, b in act)
    error = 4 * size + 1

    def value(j):
        s = (const << BITS) + (lin * j << (BITS - LEVEL)) + (quad * j * j << (BITS - 2 * LEVEL))
        for m, a, b in act:
            s += a * COS[(m * j) & MASK] + b * COS[(m * j - QUARTER) & MASK]
        return s

    step = 1 << (LEVEL - 4)
    ends = [(j, value(j)) for j in range(lo << LEVEL, (hi << LEVEL) + 1, step)]
    cells = [(a, b, u, v) for (a, u), (b, v) in zip(ends, ends[1:])][::-1]
    runs, edge = [], 0
    while cells:
        a, b, u, v = cells.pop()
        h = b - a
        rise = (curve * h * h << (BITS - 2 * LEVEL)) // 8 + 1 + error
        if min(u, v) >= rise:
            if runs and runs[-1][1] == a:
                runs[-1][1] = b
            else:
                runs.append([a, b])
        elif max(u, v) + rise <= 0:
            pass
        elif h > 1:
            c = (a + b) // 2
            w = value(c)
            cells.append((c, b, w, v))
            cells.append((a, c, u, w))
        else:
            edge += max(u + rise, 0) + max(v + rise, 0)
    return (run_bound(const, lin, quad, act, runs) + Q(edge, 2 << LEVEL)) * Q(1, 1 << (BITS + shift))


# ---------------------------------------------------------------- dual certificates

COEF = 30  # certificate numbers are integers over 2^COEF


def linear_part(ce, ms, modes):
    """(const, slope, cosines, sines, rounding) over 4^COEF: after linearisation the certificate reads
    const + int f Phi with Phi(x) = -(sum cosines cos + sines sin) + slope x.

    const, slope and the coefficients of even modes are exact. For odd m the numbers 4 p 2^COEF/(m pi) and
    4 q 2^COEF/(m pi) are rounded down. With |p|, |q| < MAGNITUDE = 2^32 they are below 2^63, and the relative error of PI is
    below 2^-93, so this error is below 2^-30 < 10^-8 of a unit. Each floor costs less than 1. An odd pair therefore changes
    Phi by less than 2 + 2^-29 units at every x. rounding counts 4 units per odd pair."""
    u0, u1, u2, _ = ce["u"]
    p, q, g, c = ce["p"], ce["q"], ce["g"], ce["c"]
    slot = {m: i for i, m in enumerate(modes)}
    one = 1 << COEF
    const = u0 * one + Q(2 * u2 * one, 3)
    cosines, sines, rounding = [], [], 0
    for i, m in enumerate(ms):
        a = b = 0  # exact for even m
        if m % 2:
            sign = 1 if m % 4 == 1 else -1
            a = sign * (4 * p[i] << (GUARD + COEF)) // (m * PI)
            b = -sign * (4 * q[i] << (GUARD + COEF)) // (m * PI)
            rounding += 4
        z = (c[1 + 2 * slot[m]], c[2 + 2 * slot[m]]) if m in slot else ce["z"][i]
        a -= 2 * p[i] * z[0]
        b -= 2 * p[i] * z[1]
        const += Q(p[i] * (z[0] ** 2 + z[1] ** 2), one)
        if m in slot:
            a += g[1 + 2 * slot[m]] * one
            b += g[2 + 2 * slot[m]] * one
        cosines.append(-a)
        sines.append(-b)
    slope = -2 * u1 * one + 4 * u2 * c[0] + g[0] * one
    const -= Q(2 * u2 * c[0] ** 2, one) + sum(x * y for x, y in zip(g, c, strict=True))
    return const, slope, cosines, sines, rounding


def bath_integral(ce, ms, linear):
    """upper bound for the integral of (lam - Phi)_+ over [-1,1]"""
    _, slope, cosines, sines, rounding = linear
    return positive_integral(2 * COEF, (ce["u"][3] << COEF) + rounding, -slope, 0, cosines, sines, ms, -1, 1)


def certificate_value(ce, ms, modes, omega):
    """Rigorous lower bound V such that for every admissible f with y = (E, F_m : m in modes)
        int M psi - omega int psi_+  >=  V - sum g_i (y_i - c_i) - sum w_i (y_i - c_i)^2,
    where w = -2 u2 for E and w = p_m for both parts of F_m. Returns V, the bound for int psi_+, and w."""
    u0, u1, u2, lam = ce["u"]
    p, one = ce["p"], 1 << COEF
    mass = positive_integral(COEF, u0, u1, u2, p, ce["q"], ms, -2, 2)
    linear = linear_part(ce, ms, modes)
    const, bath = linear[0], bath_integral(ce, ms, linear)
    value = (const + lam * one) * Q(1, one * one) - bath - omega * mass
    weights = [Q(-2 * u2, one)] + [Q(p[ms.index(m)], one) for m in modes for _ in (0, 1)]
    return value, mass, weights


def bath_floor(ce, ms, linear, table, n):
    """lower bound for the integral of (lam - Phi)_+: the integral of lam - Phi over those of the n equal cells where its
    value at the midpoint is positive, a bound for every choice of cells. Each chosen cell is charged with the error of
    its tabulated moments and with the rounding of the coefficients (rounding times the width 2/n). table[m] contains the
    moments times m PI, which are integers."""
    _, slope, cosines, sines, rounding = linear
    lam, chosen = ce["u"][3] << COEF, []
    charge = sum(abs(a) + abs(b) for a, b in zip(cosines, sines, strict=True)) * MOMENT_ERROR + Q(2 * rounding, n)
    for i in range(n):
        j = (2 * i + 1 - n) * (1 << LEVEL) // n
        mid = (lam << BITS) - (slope * j << (BITS - LEVEL)) + sum(a * cos_at(m, j) + b * sin_at(m, j) for m, a, b in zip(ms, cosines, sines, strict=True))
        if mid > 0:
            chosen.append(i)
    total = len(chosen) * (Q(2 * lam, n) - charge) - slope * Q(sum(2 * (2 * i + 1 - n) for i in chosen), n * n)
    for m, a, b in zip(ms, cosines, sines, strict=True):
        # the moments are integers over m PI, so they are added as integers
        total += Q(sum(a * table[m][0][i] + b * table[m][1][i] for i in chosen), m * PI)
    return total * Q(1, 1 << 2 * COEF)


def deviation(ce, weights, i, y):
    d = y - Q(ce["c"][i], 1 << COEF)
    return Q(ce["g"][i], 1 << COEF) * d + weights[i] * d * d


def box_minimum(value, ce, weights, box):
    """exact minimum over the box of the separable quadratic in certificate_value"""
    total = value
    for i, (lo, hi) in enumerate(box):
        worst = [deviation(ce, weights, i, lo), deviation(ce, weights, i, hi)]
        if weights[i] < 0:
            top = Q(ce["c"][i], 1 << COEF) - Q(ce["g"][i], 1 << COEF) * HALF * Q(weights[i].denominator, weights[i].numerator)
            if lo < top < hi:
                worst.append(deviation(ce, weights, i, top))
        total -= max(worst)
    return total


def clamped_minimum(value, ce, weights, box):
    """box_minimum again: on an interval a quadratic is largest at an end point or at its stationary point moved into
    the interval. No sign of the leading coefficient is used."""
    for (lo, hi), w, slope, centre in zip(box, weights, ce["g"], ce["c"], strict=True):
        slope, centre = Q(slope, 1 << COEF), Q(centre, 1 << COEF)
        points = [lo, hi] + ([min(max(centre - Q(slope, 2 * w), lo), hi)] if w else [])
        value -= max((slope + w * (t - centre)) * (t - centre) for t in points)
    return value


def moment_allowance(ce, weights, y, error):
    """If every coordinate of y has an error of at most error, the sum of the deviations at y has at most this error:
    (|g| + 2|w||d|) error + |w| error^2 for each coordinate, d being its computed distance from the centre"""
    total = Q(0)
    for g, w, c, t in zip(ce["g"], weights, ce["c"], y, strict=True):
        total += (abs(Q(g, 1 << COEF)) + 2 * abs(w) * abs(t - Q(c, 1 << COEF))) * error + abs(w) * error ** 2
    return total


def gap(ce, value, points, top, omega, n):
    """(max M - omega) int psi_+ minus the certified quadratic, averaged over points = [(share, y)]; nonnegative for every
    admissible function and for every average. The moments y belong to functions with n steps. Returns a lower and an
    upper bound, which contain the errors of these moments."""
    v, mass, w = value
    centre = (top - omega) * mass - v + sum(share * deviation(ce, w, i, t) for share, y in points for i, t in enumerate(y))
    error = sum(share * moment_allowance(ce, w, y, moment_radius(n)) for share, y in points)
    return centre - error, centre + error


def allowance_exact():
    """the allowance for the errors of the moments in cases that are calculated by hand, with centres at 0 and at 1/2"""
    unit, e = 1 << COEF, Q(7, 1 << 86)  # seven steps
    ok = moment_radius(7) == e
    for g, w, t in ((3, 2, 5), (-3, -2, 5), (3, -2, -5), (-3, 2, -5)):
        ce = {"g": [g * unit], "c": [0]}
        d = [deviation(ce, [Q(w)], 0, t + k * e) - deviation(ce, [Q(w)], 0, Q(t)) for k in (-1, 1)]
        ok = ok and moment_allowance(ce, [Q(w)], [Q(t)], e) == 23 * e + 2 * e * e >= max(abs(z) for z in d)
    # centre 1/2, slope 0, weight 1, computed moment 0: a true moment -e changes the deviation by e + e^2
    e = Q(1, 1 << 80)
    ce = {"g": [0], "c": [unit >> 1]}
    ok = ok and moment_allowance(ce, [Q(1)], [Q(0)], e) == e + e * e == deviation(ce, [Q(1)], 0, -e) - deviation(ce, [Q(1)], 0, Q(0))
    ce = {"g": [0, 0, 0], "c": [0, unit >> 1, 0]}
    ok = ok and moment_allowance(ce, [Q(0), Q(1), Q(1)], [Q(0)] * 3, e) == e + 2 * e * e
    # centre 1/2, slope 0, weight 1, computed moment -1/2: the distance from the centre is 1, so the allowance is 2e + e^2;
    # negating the centre would give only e^2
    ce = {"g": [0], "c": [unit >> 1]}
    ok = ok and moment_allowance(ce, [Q(1)], [Q(-1, 2)], e) == 2 * e + e * e == deviation(ce, [Q(1)], 0, Q(-1, 2) - e) - deviation(ce, [Q(1)], 0, Q(-1, 2))
    e, ce = Q(7, 1 << 86), {"g": [3 * unit, unit], "c": [0, 0]}
    points = [(Q(1, 4), [Q(5), Q(1)]), (Q(3, 4), [Q(0), Q(0)])]
    # deviations 65 + 1 and 0; allowances 23 e + 2 e^2 + e and 3 e + 2 e^2 + e
    middle, room = Q(66, 4) + 2, Q(24, 4) * e + Q(12, 4) * e + 2 * e * e
    return ok and gap(ce, (Q(1), Q(6), [Q(2), Q(0)]), points, Q(3, 4), Q(1, 4), 7) == (middle - room, middle + room)


def bath_floor_exact():
    """bath_floor on 256 cells in five cases with a known integral: it stays below it by exactly the full charge. In the first
    three there is one odd mode, so the rounding is 4 units, and the charge of a chosen cell is 8/256 units plus the coefficients
    times MOMENT_ERROR. In the last two there is one even mode without rounding; the fourth charges only the cosine, the fifth
    charges a cosine and a sine of opposite signs, which must not cancel."""
    unit, one, cells = Q(1, 1 << 2 * COEF), 1 << COEF, 256
    zero = {"u": [0, 0, 0, 0], "p": [0], "q": [0], "z": [[0, 0]], "g": [0], "c": [0]}
    empty = {1: [[0] * cells, [0] * cells]}
    flat, ramp = dict(zero, u=[0, 0, 0, one]), dict(zero, g=[one])
    ones = bath_floor(flat, [1], linear_part(flat, [1], []), empty, cells)  # the integral of 1 over [-1,1] is 2
    half = bath_floor(ramp, [1], linear_part(ramp, [1], []), empty, cells)  # the integral of (-x)_+ is 1/2, on 128 cells
    size, table = one * one >> 2, {1: [[int(v * PI) for v in row] for row in cell_moments(1, cells)]}
    wave = bath_floor(flat, [1], (Q(0), 0, [0], [size], 4), table, cells)  # 1 + sin(pi x/2)/4 has the integral 2; the tabulated sine moments cancel
    room = 256 * size * Q(1, 1 << 86)
    # lam - Phi = cos(pi x) is positive on the 128 cells of [-1/2,1/2], with the integral 2/pi > 2^(FINE+1)/(FINE_PI + 2)
    even = {"u": [0, 0, 0, 0], "p": [0], "q": [0], "z": [[0, 0]], "g": [0, -one, 0], "c": [0, 0, 0]}
    table = {2: [[int(v * 2 * PI) for v in row] for row in cell_moments(2, cells)]}
    arch = bath_floor(even, [2], linear_part(even, [2], [2]), table, cells)
    # lam - Phi = cos(pi x) - sin(pi x) - 1 is positive on the 64 cells of [-1/2,0], with the integral 2/pi - 1/2;
    # the cosine and sine coefficients are opposite and nonzero, so both must be charged
    mixed = {"u": [0, 0, 0, -one], "p": [0], "q": [0], "z": [[0, 0]], "g": [0, -one, one], "c": [0, 0, 0]}
    crossed = bath_floor(mixed, [2], linear_part(mixed, [2], [2]), table, cells)
    return (ones == 2 - 8 * unit < 2 and half == HALF - 4 * unit < HALF and wave == 2 - (8 + room) * unit < 2
            and arch == Q(1 << 101, PI) - Q(128, 1 << 86) < Q(2 << FINE, FINE_PI + 2)
            and crossed == Q(1 << 101, PI) - HALF - Q(128, 1 << 86) < Q(2 << FINE, FINE_PI + 2) - HALF)


def near_wall(points, error):
    """(every moment is within 10^-7 of PIN, every moment keeps the distance 9*10^-7 from the faces of B), both strictly and for
    all moments that differ from the computed ones by at most error. The faces are numbers and not computed from PIN."""
    faces = [(Q("-0.000001"), Q("0.000001")), (Q("0.3898424"), Q("0.3898444")), (Q("-0.000001"), Q("0.000001"))]
    centred = all(lo + hi == 2 * c for (lo, hi), c in zip(faces, PIN, strict=True))
    close = all(abs(y - c) + error < Q(1, 10 ** 7) for p in points for y, c in zip(p, PIN, strict=True))
    room = min(min(y - lo, hi - y) for p in points for y, (lo, hi) in zip(p, faces, strict=True)) - error
    return close, centred and room > Q(9, 10 ** 7)


def wall_radius_ok(error):
    """error is at least the accumulated error of 64 cells, which is positive, and near_wall adds it in the unfavourable direction:
    a moment at the distance 10^-7 - e/2 fails both comparisons, at 10^-7 - 2e it passes both, e = 64 * 2^-86"""
    e = Q(64, 1 << 86)
    ok = 0 < e <= error < 2 * e and moment_radius(64) >= e
    for i in range(3):
        for side in (-1, 1):
            out, inside = [[c + side * (Q(1, 10 ** 7) - k * e) * (i == j) for j, c in enumerate(PIN)] for k in (HALF, 2)]
            ok = ok and near_wall([PIN, out], error) == (False, False) and near_wall([PIN, inside], error) == (True, True)
    return ok


def leaves(tree, box):
    """boxes of the binary partition: a number j >= 0 is a leaf with certificate j, -(d+1) halves coordinate d"""
    out, stack, at = [], [box], 0
    while stack:
        b = stack.pop()
        if at == len(tree):
            return None
        code = tree[at]
        at += 1
        if code >= 0:
            out.append((b, code))
            continue
        d = -code - 1
        lo, hi = b[d]
        mid = (lo + hi) * HALF
        stack.append(b[:d] + [(mid, hi)] + b[d + 1:])
        stack.append(b[:d] + [(lo, mid)] + b[d + 1:])
    return out if at == len(tree) else None


def glue(tree, boxes):
    """Coverage test that does not use the end points computed in leaves. Reads the tree backwards and joins two
    neighbouring boxes only if they have a common face, exactly: equal intervals in the other coordinates, and the
    left interval ends where the right one begins. Returns the union of all boxes, or None."""
    stack, boxes = [], list(boxes)
    for code in reversed(tree):
        if code >= 0:
            if not boxes:
                return None
            stack.append(boxes.pop())
            continue
        d = -code - 1
        if len(stack) < 2 or d >= len(stack[-1]):
            return None
        left, right = stack.pop(), stack.pop()
        if left[:d] + left[d + 1:] != right[:d] + right[d + 1:] or not left[d][0] < left[d][1] == right[d][0] < right[d][1]:
            return None
        stack.append(left[:d] + [(left[d][0], right[d][1])] + left[d + 1:])
    return stack[0] if len(stack) == 1 and not boxes else None


ROOT = Q(6367, 10000)


def root_box(modes, zero_c1=False):
    box = [(Q(0), HALF)]
    for m in modes:
        first = (Q(0), Q(0) if zero_c1 else ROOT) if m == 2 else (-ROOT, ROOT)
        box += [first, (-ROOT, ROOT)]
    return box


def signs_ok(part):
    return all(p <= 0 or m in part["S"] for ce in part["certs"] for p, m in zip(ce["p"], part["ms"], strict=True))


def certified(part, omega, box):
    """(all resolved leaves hold, number of leaves, unresolved boxes, values, all leaves, minima on the resolved leaves)"""
    vals = [certificate_value(ce, part["ms"], part["S"], omega) for ce in part["certs"]]
    parts = leaves(part["tree"], box)
    if parts is None:
        return False, 0, [], vals, [], []
    rest = [b for b, j in parts if j == UNRESOLVED]
    least = [box_minimum(vals[j][0], part["certs"][j], vals[j][2], b) for b, j in parts if j != UNRESOLVED]
    return all(v > 0 for v in least), len(least), rest, vals, parts, least


def shape_of(part, count, rest):
    """(certificates, different ones, certificates used by the tree, resolved leaves, retained leaves)"""
    kinds = {json.dumps(ce, sort_keys=True) for ce in part["certs"]}
    return len(part["certs"]), len(kinds), len({c for c in part["tree"] if 0 <= c < UNRESOLVED}), count, len(rest)


def clamped_agree(part, vals, parts, least):
    """both computations of the minimum agree on every resolved leaf"""
    again = [clamped_minimum(vals[j][0], part["certs"][j], vals[j][2], b) for b, j in parts if j != UNRESOLVED]
    return bool(again) and again == least


# ---------------------------------------------------------------- finite problem


def shift_counts(mask, size):
    """M_k(A) = #{(a,b): a in A, b not in A, b - a = k} for k = 1..size-1 and k = -1..-(size-1)"""
    full = (1 << size) - 1
    comp = full & ~mask
    return ([(mask & (comp >> k)).bit_count() for k in range(1, size)],
            [(mask & (comp << k) & full).bit_count() for k in range(1, size)])


def masks(size):
    for s in combinations(range(size), size // 2):
        yield sum(1 << i for i in s)


def finite_minimum(n):
    return min(max(max(r) for r in shift_counts(a, 2 * n)) for a in masks(2 * n))


def mixture_top(entry):
    """largest expected overlap when the listed sets are averaged with their images under reversal and complement"""
    size = 2 * entry["n"]
    rows = []
    for s, w in entry["support"]:
        plus, minus = shift_counts(sum(1 << i for i in s), size)
        rows.append([Q(*w) * (a + b) * HALF for a, b in zip(plus, minus)])
    return max(sum(col) for col in zip(*rows, strict=True))


def mixture_floor(entry):
    """min over all sets A of sum_k nu_k (M_k + M_-k), with sum_k 2 nu_k = 1"""
    size = 2 * entry["n"]
    nu = [Q(*z) for z in entry["dual"]]
    if min(nu) < 0 or 2 * sum(nu) != 1:
        return None
    den = 1
    for z in nu:
        den = den * z.denominator // gcd(den, z.denominator)
    scaled = [int(z * den) for z in nu]
    least = min(sum(w * (a + b) for w, a, b in zip(scaled, *shift_counts(m, size), strict=True)) for m in masks(size))
    return Q(least, den)


def pair_table(size, triples):
    """full symmetric table from one representative per orbit of reversal"""
    x = [[None] * size for _ in range(size)]
    for i in range(size):
        x[i][i] = HALF
    for i, j, v in triples:
        if i == j or x[i][j] is not None:
            raise DataError(f"entry ({i},{j}) is on the diagonal or given twice")
        for a, b in ((i, j), (size - 1 - i, size - 1 - j)):
            x[a][b] = x[b][a] = Q(*v)
    return x


def pair_feasible(x):
    size = len(x)
    n = size // 2
    if any(v is None for r in x for v in r):
        return False
    if any(x[i][i] != HALF for i in range(size)) or any(x[i][j] != x[j][i] or x[i][j] != x[-1 - i][-1 - j] for i in range(size) for j in range(size)):
        return False
    return all(0 <= v <= HALF for r in x for v in r) and all(sum(r) == n * HALF for r in x)


def pair_top(x):
    size = len(x)
    return max(sum(HALF - x[i][i + k] for i in range(size - k)) for k in range(1, size))


def facet_slacks(x, i, j, k):
    """1 - (f_i+f_j+f_k-x_ij-x_ik-x_jk) and f_a - x_ab - x_ac + x_bc, for marginals 1/2"""
    a, b, c = x[i][j], x[i][k], x[j][k]
    return a + b + c - HALF, HALF - a - b + c, HALF - a - c + b, HALF - b - c + a


def least_facet(x):
    return min(min(facet_slacks(x, *t)) for t in combinations(range(len(x)), 3))


def positive_semidefinite(rows):
    """symmetric elimination without square roots, on rationals"""
    a = [[Q(v) for v in r] for r in rows]
    n = len(a)
    for k in range(n):
        d = a[k][k]
        if d < 0:
            return False
        if d == 0:
            if any(a[k][j] != 0 for j in range(k, n)):
                return False
            continue
        inv = Q(d.denominator, d.numerator)
        for i in range(k + 1, n):
            if a[i][k] != 0:
                t = a[i][k] * inv
                for j in range(k + 1, n):
                    a[i][j] -= t * a[k][j]
    return True


def leading_minors(rows):
    """leading principal minors of an integer matrix by fraction-free elimination; stops after a zero minor"""
    a, last, out = [list(r) for r in rows], 1, []
    for k in range(len(a)):
        out.append(a[k][k])
        if a[k][k] == 0:
            break
        for i in range(k + 1, len(a)):
            for j in range(k + 1, len(a)):
                a[i][j] = (a[i][j] * a[k][k] - a[i][k] * a[k][j]) // last
        last = a[k][k]
    return out


def triple_dual_bound(entry):
    """lower bound for the triple relaxation from its dual vector; None if a row is unknown or a multiplier not valid"""
    size = 2 * entry["n"]
    coef, const, omega = {}, Q(0), Q(0)
    if not dual_rows_ok(entry["dual"], size) or not ratios(entry["mu"], size):
        return None

    def add(i, j, v):
        coef[orbit_of(i, j, size)] = coef.get(orbit_of(i, j, size), Q(0)) + v

    # every row says: (linear in x) - [omega] <= rhs; their nonnegative combination is subtracted from omega
    for row in entry["dual"]:
        kind, idx, w = row[0], row[1:-1], Q(*row[-1])
        if w < 0:
            return None
        if kind == "b":
            add(*idx, w)
            const += w * HALF
        elif kind == "s":
            for i, j in combinations(idx, 2):
                add(i, j, -w)
            const -= w * HALF
        elif kind == "a":
            a, b, c = idx
            add(a, b, w)
            add(a, c, w)
            add(b, c, -w)
            const += w * HALF
        elif kind == "m":
            k = idx[0]
            for i in range(size - k):
                add(i, i + k, -w)
            const -= w * Q(size - k, 2)
            omega += w
        else:
            return None
    for i, mu in enumerate(entry["mu"]):
        for j in range(size):
            if j != i:
                add(i, j, Q(*mu))
        const += Q(*mu) * Q(size // 2 - 1, 2)
    if omega != 1 or min(coef.values()) < 0:
        return None
    return -const


# ---------------------------------------------------------------- checks


DAMAGE = [
    lambda d: d.update(extra=0),
    lambda d: d["lower"]["ms"].pop(),
    lambda d: d["lower"]["S"].reverse(),
    lambda d: d["lower"]["certs"][0]["p"].pop(),
    lambda d: d["lower"]["certs"][0]["q"].append(0),
    lambda d: d["localisation"]["certs"][3]["z"][5].append(0),
    lambda d: d["localisation"]["certs"][3]["u"].__setitem__(0, MAGNITUDE),
    lambda d: d["antisymmetric"]["certs"][1]["g"].__setitem__(0, True),
    lambda d: d["antisymmetric"]["certs"].append(d["antisymmetric"]["certs"][0]),
    lambda d: d["antisymmetric"]["certs"].__setitem__(1, d["antisymmetric"]["certs"][0]),
    lambda d: d["antisymmetric"]["tree"].__setitem__(0, -4),
    lambda d: d["localisation"]["tree"].append(UNRESOLVED),
    lambda d: d["upper"]["a"].append(0),
    lambda d: d["even"].update(D=0),
    lambda d: d["wall"]["weights"].pop(),
    lambda d: d["wall"]["f"].__setitem__(1, d["wall"]["f"][0]),
    lambda d: d["mixtures"].append(d["mixtures"][0]),
    lambda d: d["mixtures"][0]["support"][0][0].extend([1] * 8),
    lambda d: d["mixtures"][2]["support"].append(d["mixtures"][2]["support"][0]),
    lambda d: d["mixtures"][4]["dual"].pop(),
    lambda d: d["mixtures"][1]["support"][0][1].__setitem__(1, -2),
    lambda d: d["pairs"].append(d["pairs"][3]),
    lambda d: d["pairs"][2]["x"].append(d["pairs"][2]["x"][0]),
    lambda d: d["pairs"][3]["dual"][-1].__setitem__(0, "slope"),
    lambda d: d["pairs"][3]["dual"][-1].insert(1, 2),
    lambda d: d["pairs"][3]["dual"][3].__setitem__(2, 4),
    lambda d: d["pairs"][3]["mu"].pop(),
    lambda d: d["psd_pair"].append([0, 0, [1, 2]]),
    lambda d: d["psd_pair"].append([8, 9, [1, 2]]),
    lambda d: d["psd_pair"].pop(),
]


def group_input(data):
    def refused(text):
        try:
            strict_json(text)
        except DataError:
            return True
        return False

    faults = input_faults(data)
    if "sections" in faults:
        return [("input: the file has exactly the prescribed sections", False)]
    part = lambda *names: not set(names) & set(faults)
    tables = [data["psd_pair"]] + [e.get("x") for e in (data["pairs"] if type(data["pairs"]) is list else []) if type(e) is dict]
    rows = [z for t in tables if type(t) is list for z in t if type(z) is list and len(z) == 3]
    out = [("input: duplicate keys, inexact numbers and non-finite constants are refused",
             all(refused(t) for t in ('{"a": 1, "a": 1}', '[{"b": {"a": 1, "a": 2}}]', "[1.0]", "[1e3]", "[NaN]", "[-Infinity]"))
             and strict_json('{"a": [1, -2]}') == {"a": [1, -2]}),
            ("input: certificates have the prescribed modes and lengths and integers below 2^32, trees have legal codes", part(*SHAPE)),
            ("input: the step functions have the prescribed numbers of steps and denominators, and integer heights", part(*STEPS, "wall")),
            ("input: finite mixtures have one entry for each n = 2..8, strictly increasing sets and reduced fractions", part("mixtures")),
            ("input: pair tables have exactly one entry i < j for each orbit of reversal", part("pairs", "psd_pair")),
            ("input: no pair table contains a diagonal entry, and the diagonal is set to 1/2",
             diagonal_free(rows) and all(pair_table(10, [])[i][i] == HALF for i in range(10)))]
    if not faults:
        missed = 0
        for damage in DAMAGE:
            copy = strict_json(json.dumps(data))
            damage(copy)
            missed += not input_faults(copy)
        out.append((f"input: each of {len(DAMAGE)} damaged copies of the data is refused", missed == 0))
    return out


def group_norm(data):
    rng = random.Random(1)
    out = []
    ok = True
    for _ in range(4):
        cuts, vals = random_step(rng, 5)
        c01 = [(c + 1) * HALF for c in cuts]
        printed = lambda t: HALF - correlate(c01, vals, c01, vals, t)
        ok = ok and max(printed(t) for t in knots(c01)) == HALF and printed(Q(1)) == HALF
    out.append(("without a cut-off at the interval, 1 - f gives the value 1/2 for every f", ok))
    ok = True
    for _ in range(4):
        cuts, vals = random_step(rng, 5)
        c01 = [(c + 1) * HALF for c in cuts]
        ok = ok and all(2 * overlap(c01, vals, t * HALF) == overlap(cuts, vals, t) for t in knots(cuts))
    out.append(("on [0,1] with integral 1/2 the overlap is one half of the overlap on [-1,1]", ok))
    n, ok = 4, True
    grid = [Q(-1) + Q(i, n) for i in range(2 * n + 1)]
    for a in list(masks(2 * n))[::7]:
        vals = [Q(a >> i & 1) for i in range(2 * n)]
        plus, minus = shift_counts(a, 2 * n)
        for k in range(1, 2 * n):
            ok = ok and overlap(grid, vals, Q(k, n)) == Q(plus[k - 1], n) and overlap(grid, vals, Q(-k, n)) == Q(minus[k - 1], n)
    out.append(("M_k(A)/n is the overlap of the step function of A at k/n", ok))
    small = [finite_minimum(n) for n in range(1, 7)]
    out.append(("M(1),...,M(6) = 1,1,2,2,3,3", small == [1, 1, 2, 2, 3, 3]))
    out.append(("M(n)/n is above the lower bound for n <= 6", all(Q(m, n) > LOWER for n, m in enumerate(small, 1))))
    return out


def group_knots(data):
    rng = random.Random(2)
    affine = peak = True
    for _ in range(5):
        cuts, vals = random_step(rng, 5)
        ks = knots(cuts)
        at = {k: overlap(cuts, vals, k) for k in ks}
        top = max(at.values())
        for a, b in zip(ks, ks[1:]):
            for w in (Q(1, 3), HALF, Q(6, 7)):
                v = overlap(cuts, vals, a + w * (b - a))
                affine = affine and v == at[a] + w * (at[b] - at[a])
                peak = peak and v <= top
    out = [("the overlap is affine between consecutive differences of break points", affine),
           ("its maximum is attained at such a difference", peak)]
    ok = True
    for n in (6, 9):
        cuts, vals = random_step(rng, n, uniform=True)
        d = 1
        for v in vals:
            d = d * v.denominator // gcd(d, v.denominator)
        fast = uniform_overlaps([int(v * d) for v in vals], d)
        ok = ok and all(Q(2 * fast[k], n * d * d) == overlap(cuts, vals, Q(2 * k, n)) for k in range(1 - n, n))
    out.append(("the large-integer product gives the overlaps at all grid shifts", ok))
    return out


def group_moments(data):
    rng = random.Random(3)
    poly = sym = anti = trig = True
    for _ in range(3):
        cuts, vals = random_step(rng, 5)
        ks = knots(cuts)
        at = [overlap(cuts, vals, k) for k in ks]
        e = sum(v * (b * b - a * a) * HALF for v, a, b in zip(vals, cuts, cuts[1:]))
        got = []
        for power in range(3):
            total = Q(0)
            for a, b, u, v in zip(ks, ks[1:], at, at[1:]):
                mid = (a + b) * HALF
                total += (b - a) * Q(1, 6) * (u * a ** power + 4 * (u + v) * HALF * mid ** power + v * b ** power)
            got.append(total)
        poly = poly and got == [1, -2 * e, Q(2, 3) + 2 * e * e]
        back = [-c for c in cuts][::-1]
        for k, v in zip(ks, at):
            sym = sym and overlap(back, vals[::-1], -k) == v and overlap(cuts, [1 - z for z in vals], -k) == v
    out = [("int M = 1, int xM = -2E, int x^2 M = 2/3 + 2E^2", poly),
           ("reversal and complement both turn M(x) into M(-x)", sym)]
    n = 8
    for _ in range(3):
        left = [Q(rng.randint(0, 9), 9) for _ in range(n // 2)]
        vals = left + [1 - v for v in left[::-1]]
        cuts = [Q(-1) + Q(2 * i, n) for i in range(n + 1)]
        rev = [-c for c in cuts][::-1]
        anti = anti and all(overlap(cuts, vals, Q(k, 8)) == correlate(cuts, vals, rev, vals[::-1], Q(k, 8)) for k in range(-15, 16))
    out.append(("if f(-x) = 1 - f(x) then M(x) is the autoconvolution of f at -x", anti))
    a = [rng.randint(0, 16) for _ in range(15)]
    a.append(128 - sum(a))
    ok = 0 <= a[-1] <= 16
    while not ok:
        a = [rng.randint(0, 16) for _ in range(15)]
        a.append(128 - sum(a))
        ok = 0 <= a[-1] <= 16
    over = uniform_overlaps(a, 16)
    at = [Q(0)] + [Q(2 * over[k], 16 * 256) for k in range(-15, 16)] + [Q(0)]
    pi = Q(PI, 1 << GUARD)
    for m in range(1, 9):
        al, be = moments([m], a, 16)[1:]
        xi = pi * m * HALF
        inv = Q(xi.denominator, xi.numerator)
        s = 2 * inv * Q(sin_at(m, 1 << LEVEL), 1 << BITS)
        cc = ss = Q(0)
        for i in range(32):
            j0, j1 = [(k - 16) << (LEVEL - 3) for k in (i, i + 1)]
            u, v = at[i], at[i + 1]
            slope = (v - u) * 8
            s0, s1, c0, c1 = [Q(fn(m, j), 1 << BITS) for fn in (sin_at, cos_at) for j in (j0, j1)]
            cc += (v * s1 - u * s0) * inv + slope * (c1 - c0) * inv * inv
            ss += (u * c0 - v * c1) * inv + slope * (s1 - s0) * inv * inv
        tiny = Q(1, 1 << 60)
        trig = trig and abs(cc - (s * al - al * al - be * be)) < tiny and abs(ss + s * be) < tiny
    out.append(("int M cos = s a - a^2 - b^2 and int M sin = -s b for m = 1..8", trig))
    return out


def covers(const, lin, quad, act, runs):
    """run_bound lies above an independent enclosure of the same integral, and by at most twice its allowance"""
    low, high = run_enclosure(const, lin, quad, act, runs)
    bound = run_bound(const, lin, quad, act, runs) * Q(1, 1 << BITS)
    return high <= bound <= low + Q(16 * sum(abs(a) + abs(b) for _, a, b in act) * len(runs) + 1, 1 << BITS)


def group_tables(data):
    double = 2 * COS[1]
    size = len(COS)
    rec = all(abs((COS[(i + 1) & MASK] + COS[i - 1] << BITS) - double * COS[i]) < 32 << BITS for i in range(size))
    exact = COS[0] == 1 << BITS and abs(COS[QUARTER]) < 4 and abs(COS[2 * QUARTER] + (1 << BITS)) < 4
    decrease = all(COS[i] > COS[i + 1] for i in range(2 * QUARTER))
    digits = Q(31415926535897932384626433832, 10 ** 28)
    cases = [((0, -1, 0, 9), (), (), (), Q(9 * 40, 81)), ((0, 1, 0, -9), (), (), (), Q(9 * 4, 81)),
             ((0, 0, 0, 0), (1,), (0,), (2,), 2 * Q(1 << GUARD, PI)), ((0, 0, 0, 0), (0,), (1,), (3,), 2 * Q(1 << GUARD, PI)),
             ((0, 1, 2, 0), (), (), (), Q(9, 4))]
    part = True
    for (shift, const, lin, quad), p, q, ms, exact_value in cases:
        bound = positive_integral(shift, const, lin, quad, p, q, ms, -1, 1)
        part = part and exact_value <= bound < exact_value + Q(1, 10 ** 6)
    fine = fine_table()
    near = len(fine) == size and all(abs((c << (FINE - BITS)) - f) + 256 < 4 << (FINE - BITS) for c, f in zip(COS, fine, strict=True))
    cells = True
    for n, ms in ((64, (1, 2, 5, 16, 23)), (256, (1, 2, 3, 8, 24)), (1200, (2, 16))):
        for m in ms:
            at = [(m * (2 * i - n), 2 * n) for i in range(n + 1)]
            c, s = [fine_cos(*z) for z in at], [fine_sin(*z) for z in at]
            for i, (x, y) in enumerate(zip(*cell_moments(m, n), strict=True)):
                # the independent value has an error below 2^-150
                cells = cells and all(abs(v - Q(2 * w, m * FINE_PI)) + Q(1, 1 << 150) < MOMENT_ERROR for v, w in ((x, s[i + 1] - s[i]), (y, c[i] - c[i + 1])))
    rotated = rotation_cosines()
    # the rotated values have an error below 1 and one floor
    full = len(fine) == size and all(abs(fine[k] - sign * v) + 2 < 256 for i, v in enumerate(rotated)
                                     for k, sign in ((i, 1), (2 * QUARTER - i, -1), (2 * QUARTER + i, -1), (-i, 1)))
    rng, cover = random.Random(5), True
    for _ in range(40):
        act = [(m, rng.randint(-MAGNITUDE, MAGNITUDE), rng.randint(-MAGNITUDE, MAGNITUDE)) for m in sorted(rng.sample(range(1, 25), 3))]
        ends = sorted(rng.sample(range(-2 << LEVEL, 2 << LEVEL), 4))
        const, lin, quad = [rng.randint(-MAGNITUDE, MAGNITUDE) for _ in range(3)]
        cover = cover and covers(const, lin, quad, act, [ends[:2], ends[2:]])
    return [("reference pi: the stored P satisfies P <= pi 2^160 < P + 2, with rational bounds from another formula", reference_pi_ok(FINE_PI)),
            ("reference cosine and sine: exact on the axes, and within 256 units of 2^-160 at 17 algebraic values", algebraic_cosines_ok()),
            ("reference table: all 2^15 cosines are within 256 units of 2^-160 of values from square roots and rotations", full),
            ("every entry of the cosine table is within 4 units of an independent value", near),
            ("tabulated cell moments are within 2^-86 of independent values", cells),
            ("integrals over given intervals: the bound covers an independent enclosure in 40 random cases", cover),
            ("the cosine table satisfies the addition recurrence and decreases on the half period", rec and exact and decrease),
            ("the enclosure of pi agrees with 28 digits", PI_LOW < PI_HIGH and abs(PI_LOW - digits) < Q(1, 10 ** 27)),
            ("integrals of positive parts: exact values are bounded from above within 10^-6", part),
            ("2/pi is below the root bound 0.6367 and pi^2/4 below 2.4675", 2 < ROOT * PI_LOW and PI_HIGH ** 2 < 4 * Q(24675, 10000))]


def coefficient_error(ce, ms, modes, linear):
    """Compares linear_part with the formulas of Lemma 4 evaluated from the certificate numbers and the independent pi.
    Returns (const and slope agree exactly, upper bound for the sum of the errors of all cosine and sine coefficients)"""
    one = Q(1, 1 << COEF)
    u0, u1, u2, _ = [v * one for v in ce["u"]]
    g, c = [v * one for v in ce["g"]], [v * one for v in ce["c"]]
    const, error = u0 + Q(2, 3) * u2 - 2 * u2 * c[0] ** 2 - g[0] * c[0], Q(0)
    unit = 1 << 2 * COEF
    for m, p, q, z, a, b in zip(ms, ce["p"], ce["q"], ce["z"], linear[2], linear[3], strict=True):
        p, q, extra, z = p * one, q * one, (0, 0), [v * one for v in z]
        if m in modes:
            at = 1 + 2 * modes.index(m)
            z, extra = c[at:at + 2], g[at:at + 2]
        const += p * (z[0] ** 2 + z[1] ** 2) - extra[0] * z[0] - extra[1] * z[1]
        sine = (0, 1, 0, -1)[m % 4]  # sin(pi m/2), so s_m = 4 sine/(pi m)
        for stored, over_pi, rest in ((a, sine * p, extra[0] - 2 * p * z[0]), (b, -sine * q, extra[1] - 2 * p * z[1])):
            wave = Q(4 * over_pi * unit, m)
            error += abs(-stored - rest * unit - wave * Q(1 << FINE, FINE_PI)) + abs(wave) * Q(2 << FINE, FINE_PI ** 2)
    slope = -2 * u1 + 4 * u2 * c[0] + g[0]
    return (const * unit, slope * unit) == (linear[0], linear[1]), error


def group_enclosures(data):
    formula = budget = domain = bath_near = whole_value = True
    for name, omega in (("lower", LOWER), ("antisymmetric", ANTI), ("localisation", LOCAL)):
        part = data[name]
        ms, one = part["ms"], Q(1, 1 << COEF)
        for ce in part["certs"]:
            value, mass, _ = certificate_value(ce, ms, part["S"], omega)
            linear = linear_part(ce, ms, part["S"])
            const, slope, cosines, sines, rounding = linear
            exact, error = coefficient_error(ce, ms, part["S"], linear)
            formula = formula and exact
            budget = budget and error < rounding == 4 * sum(m % 2 for m in ms)
            low_mass = integral_floor(*ce["u"][:3], harmonics(ce["p"], ce["q"], ms), -2, 2) * one
            domain = domain and 0 <= mass - low_mass < Q(1, 10 ** 5) and mass < Q("1.000001")
            bath = bath_integral(ce, ms, linear)
            low_bath = (integral_floor(ce["u"][3] << COEF, -slope, 0, harmonics(cosines, sines, ms), -1, 1) - 2 * rounding) * one * one
            bath_near = bath_near and 0 <= bath - low_bath < Q(1, 10 ** 5)
            top = const * one * one + ce["u"][3] * one - low_bath - omega * low_mass
            whole_value = whole_value and 0 <= top - value < Q(2, 10 ** 5)
    flat = {"p": [0], "q": [0], "z": [[0, 0]], "g": [0], "c": [0]}
    tails = [certificate_value(dict(flat, u=[-1 << COEF, side << COEF, 0, 0]), [2], [], LOWER)[1] for side in (-1, 1)]
    return [("Lemma 4: the value of pi in these comparisons satisfies P <= pi 2^160 < P + 2", reference_pi_ok(FINE_PI)),
            ("Lemma 4: constant and slope of the linear part agree exactly with the formulas, for all 69 certificates", formula),
            ("Lemma 4: the errors of all cosine and sine coefficients stay below 4 units per odd frequency, for all 69 certificates", budget),
            ("Lemma 4: the integral of psi_+ over the whole of [-2,2] is within 10^-5 of an independent lower bound and at most 1.000001", domain),
            ("Lemma 4: a psi that is positive only on [-2,-1), or only on (1,2], has the integral 1/2", all(HALF <= t < HALF + Q(1, 10 ** 6) for t in tails)),
            ("Lemma 4: the integral of (lam - Phi)_+ over [-1,1] is within 10^-5 of an independent lower bound", bath_near),
            ("Lemma 4: V(omega) is below its value for the independent lower bounds, by less than 2*10^-5", whole_value)]


SAMPLES = ([0] * 4 + [16] * 8 + [0] * 4, [0] * 3 + [4, 12, 8, 13, 16, 16, 13, 16, 8, 2, 4] + [0, 16], [8] * 16,
           [0, 0, 0, 6, 12, 8, 14, 16, 16, 15, 11, 9, 16, 5, 0, 0], [16, 3, 0, 0, 9, 16, 16, 4, 2, 10, 16, 16, 12, 8, 0, 0])


def group_lower(data):
    part = data["lower"]
    good, count, rest, vals, parts, least = certified(part, LOWER, root_box(part["S"]))
    side = Q("0.6367")
    hill = {"g": [1 << COEF], "c": [0]}  # y - y^2 on [-1,3]: the maximum 1/4 is at y = 1/2
    out = [("lower bound: multipliers off the branched modes are nonpositive", signs_ok(part) and part["S"] == [2, 16]),
           ("lower bound: the tree covers the root box and every leaf is certified at 0.3806", good and not rest and LOWER == Q("0.3806")),
           ("lower bound: 45 certificates, all different and all used, and 203 leaves", shape_of(part, count, rest) == (45, 45, 45, 203, 0)),
           ("lower bound: the leaves have exact common faces and join to [0,1/2] x [0,0.6367] x [-0.6367,0.6367]^3",
            glue(part["tree"], [b for b, _ in parts]) == [(Q(0), HALF), (Q(0), side)] + [(-side, side)] * 3),
           ("lower bound: every box minimum agrees with the one from clamped stationary points",
            clamped_agree(part, vals, parts, least) and box_minimum(Q(0), hill, [Q(-1)], [(Q(-1), Q(3))]) == Q(-1, 4)),
           ("lower bound: the smallest margin lies between 2.42*10^-7 and 2.49*10^-7", Q(242, 10 ** 9) < min(least, default=0) < Q(249, 10 ** 9))]
    sound = below = True
    for a in SAMPLES:
        top = uniform_max(a, 16)[0]
        y = moments(part["S"], a, 16)
        sound = sound and sum(a) == 128 and all(gap(ce, v, [(1, y)], top, LOWER, 16)[0] > Q(8, 100) for ce, v in zip(part["certs"], vals, strict=True))
    out.append(("lower bound: each certified inequality holds for five explicit functions, by more than 0.08 with the errors of the moments", sound))
    a, d = data["upper"]["a"], data["upper"]["D"]
    y = moments(part["S"], a, d)
    if y[1] < 0:
        y = [-y[0], -y[1], -y[2]] + [-v for v in y[3:]]
    gaps = [gap(ce, v, [(1, y)], uniform_max(a, d)[0], LOWER, len(a)) for ce, v in zip(part["certs"], vals, strict=True)]
    out.append(("lower bound: the inequalities hold for the best witness and one is tight up to 0.0004, with the errors of the moments",
                0 < min(low for low, _ in gaps) and min(high for _, high in gaps) < Q(4, 10000)))
    out.append(("lower bound: the allowance for the errors of the moments has the exact value in cases calculated by hand", allowance_exact()))
    table = {m: [[int(v * m * PI) for v in row] for row in cell_moments(m, 256)] for m in part["ms"]}
    linear = [linear_part(ce, part["ms"], part["S"]) for ce in part["certs"]]
    slack = [bath_integral(ce, part["ms"], li) - bath_floor(ce, part["ms"], li, table, 256) for ce, li in zip(part["certs"], linear, strict=True)]
    out.append(("lower bound: the integral of (lam - Phi)_+ is within 10^-5 of a sum over cells with all errors charged, for every certificate",
                0 <= min(slack) <= max(slack) < Q(1, 10 ** 5)))
    out.append(("lower bound: this sum stays below five known integrals by exactly the full charge of the chosen cells", bath_floor_exact()))
    for b, j in parts[::20]:
        low = box_minimum(vals[j][0], part["certs"][j], vals[j][2], b)
        for t in (Q(0), Q(1, 3), HALF, Q(1)):
            y = [lo + (t if i % 2 else 1 - t) * (hi - lo) for i, (lo, hi) in enumerate(b)]
            below = below and low <= vals[j][0] - sum(deviation(part["certs"][j], vals[j][2], i, v) for i, v in enumerate(y))
    out.append(("lower bound: the box minimum is below the values at sample points", below))
    out.append(("0.3806 lies above White's 0.379005 and 19/50, below Wetch's 0.380627425 and 0.38076031",
                max(WHITE, Q(19, 50)) < LOWER < WETCH < TABLE_LOWER))
    return out


def group_antisymmetric(data):
    part = data["antisymmetric"]
    good, count, rest, vals, parts, least = certified(part, ANTI, root_box(part["S"], zero_c1=True))
    side, zero = Q("0.6367"), (Q(0), Q(0))
    return [("antisymmetric class: every leaf is certified at 0.41", signs_ok(part) and good and not rest and ANTI == Q("0.41")),
            ("antisymmetric class: 5 certificates, all different and all used, and 6 leaves", shape_of(part, count, rest) == (5, 5, 5, 6, 0)),
            ("antisymmetric class: the leaves have exact common faces and join to [0,1/2] x {0} x [-0.6367,0.6367]",
             glue(part["tree"], [b for b, _ in parts]) == [(Q(0), HALF), zero, (-side, side)]),
            ("antisymmetric class: every box minimum agrees with the one from clamped stationary points", clamped_agree(part, vals, parts, least)),
            ("antisymmetric class: the smallest margin lies between 0.001531 and 0.001532", Q("0.001531") < min(least, default=0) < Q("0.001532")),
            ("antisymmetric class: 0.41 exceeds the upper bound for mu", ANTI > UPPER_CLAIM)]


def group_localisation(data):
    part = data["localisation"]
    good, count, rest, vals, parts, least = certified(part, LOCAL, root_box(part["S"]))
    hull = [(min(b[i][0] for b in rest), max(b[i][1] for b in rest)) for i in range(3)] if rest else [(Q(-9), Q(9))] * 3
    inside = all(lo >= BOX[k][0] and hi <= BOX[k][1] for k, (lo, hi) in zip(("E", "c1", "d1"), hull, strict=True))
    stated = [(Q(0), Q("0.006")), (Q("0.375"), Q("0.403")), (Q("-0.0075"), Q("0.015"))]
    side = Q("0.6367")
    return [("localisation: every resolved leaf is certified at 0.38089", signs_ok(part) and good and count > 0),
            ("localisation: 19 certificates, all different and all used, 118 resolved and 92 other leaves", shape_of(part, count, rest) == (19, 19, 19, 118, 92)),
            ("localisation: the leaves have exact common faces and join to [0,1/2] x [0,0.6367] x [-0.6367,0.6367]",
             glue(part["tree"], [b for b, _ in parts]) == [(Q(0), HALF), (Q(0), side), (-side, side)]),
            ("localisation: every box minimum agrees with the one from clamped stationary points", clamped_agree(part, vals, parts, least)),
            ("localisation: the unresolved boxes lie in [0,0.006] x [0.375,0.403] x [-0.0075,0.015]", inside and list(BOX.values()) == stated),
            ("localisation: their hull is [0,3/512] x [961417/2560000,515727/1280000] x [-19101/2560000,19101/1280000]",
             hull == [(Q(0), Q(3, 512)), (Q(961417, 2560000), Q(515727, 1280000)), (Q(-19101, 2560000), Q(19101, 1280000))]),
            ("localisation: the threshold is 0.38089, and it is above the upper bound for mu", LOCAL == Q("0.38089") > UPPER_CLAIM),
            ("localisation: the smallest margin at this threshold lies between 5.37*10^-7 and 5.40*10^-7", Q(537, 10 ** 9) < min(least, default=0) < Q(540, 10 ** 9))]


def group_upper(data):
    a, d = data["upper"]["a"], data["upper"]["D"]
    b, db = data["even"]["a"], data["even"]["D"]
    legal = lambda v, q: all(0 <= z <= q for z in v) and 2 * sum(v) == len(v) * q
    top, shift = uniform_max(a, d)
    even_top, _ = uniform_max(b, db)
    m = uniform_overlaps(a, d)
    k = shift
    direct = sum(a[i] * (d - a[i + k]) for i in range(max(0, -k), min(len(a), len(a) - k)))
    pairs = [(top, "0.380882362"), (even_top, "0.380907440"), (WALL_EXACT, "0.38072"), (Q(2333, 7488), "0.3116"), (Q(2333, 7488), "0.31157"),
             (TABLE_UPPER, "0.380854837"), (HAUGLAND, "0.380927"), (PREFIX_1996[0], "0.382003")]
    apart = max(abs(x - y) for x, y in zip(a, a[::-1]))
    level = sum((m[k] - v) * 2 * 10 ** 7 <= len(a) * d * d for v in m.values())
    return [("upper bound: heights in [0,1] and integral 1", legal(a, d)),
            ("upper bound: the maximum over all shifts of 1200 steps is 8633597276311755431699483/22667359117774297025740800",
             (len(a), d) == (1200, 1 << 40) and top == UPPER_EXACT),
            ("upper bound: the maximum over all shifts is below 0.380882362, by less than 10^-9",
             UPPER_CLAIM == Q("0.380882362") and top < UPPER_CLAIM and UPPER_CLAIM - top < Q(1, 10 ** 9)),
            ("upper bound: the largest overlap agrees with a direct sum", direct == m[k] and Q(2 * direct, len(a) * d * d) == top),
            ("upper bound: the witness does not reach the public bound, 0.380854837 after rounding up", TABLE_UPPER < Q("0.380854837") < top),
            ("even witness: 160 legal heights, symmetric", (len(b), db) == (160, 1 << 40) and legal(b, db) and b == b[::-1]),
            ("even witness: the maximum is 4604888387070102497298769/12089258196146291747061760, below 0.380907440 by less than 10^-9",
             even_top == EVEN_EXACT and EVEN_CLAIM == Q("0.380907440") and even_top < EVEN_CLAIM and EVEN_CLAIM - even_top < Q(1, 10 ** 9)),
            ("every decimal quoted as an upper bound is the exact value rounded up",
             all(rounded_up(v, text) for v, text in pairs) and PREFIX_1996[1] <= Q("0.382003")),
            ("Theorem 4 lies between the reported upper bounds: 0.380854837 < 0.380882362 < 0.380924 < 0.380927 < 0.382003",
             TABLE_UPPER < Q("0.380854837") < top < UPPER_CLAIM < GEORGIEV == Q("0.380924") < HAUGLAND < Q("0.380927") < PREFIX_1996[0]),
            ("the best witness: max |f(x) - f(-x)| = 24239131713/68719476736 > 0.35, and 819 of 2399 overlaps lie within 10^-7 of the maximum",
             Q(apart, d) == Q(24239131713, 68719476736) > Q("0.35") and (level, len(m)) == (819, 2399)),
            ("the best witness is above the public upper bound by more than 2.75*10^-5", top - TABLE_UPPER > Q("0.0000275")),
            ("the decimal expansions printed in the paper agree with integer long division",
             begins(top, "0.38088236178963782") and begins(even_top, "0.38090743967549709") and begins(WALL_EXACT, "0.3807185192272369")),
            ("the best witness is not even and beats the even one", a != a[::-1] and top < even_top),
            ("lower bound < upper bound", LOWER < top)]


def group_mixtures(data):
    entries = {e["n"]: e for e in data["mixtures"]}
    legal = values = floor = True
    for n, e in entries.items():
        w = [Q(*z) for _, z in e["support"]]
        sets = [s for s, _ in e["support"]]
        legal = legal and min(w) > 0 and sum(w) == 1 and all(set_ok(s, n) for s in sets) and len({tuple(s) for s in sets}) == len(sets)
        # the mask used in mixture_top has exactly n bits, all below 2^(2n)
        legal = legal and all(sum(1 << i for i in s).bit_count() == n and sum(1 << i for i in s) < 1 << 2 * n for s in sets)
        values = values and mixture_top(e) == Q(*e["value"])
        floor = floor and mixture_floor(e) == Q(*e["value"])
    v = {n: Q(*e["value"]) for n, e in entries.items()}
    plus = [shift_counts(sum(1 << i for i in s), 4) for s in ((0, 1), (0, 2))]
    by_hand = [Q(3, 4) * (a + b) + Q(1, 4) * (c + e) for a, b, c, e in zip(*plus[0], *plus[1], strict=True)]
    return [("mixtures: probability weights on n-element sets, n = 2..8", legal and sorted(v) == list(range(2, 9))),
            ("mixtures: the largest expected overlap is the listed value", values),
            ("mixtures: the dual weights show optimality for n = 2..8", floor),
            ("mixtures: n = 2 by hand, 3/4 {1,2} + 1/4 {1,3} has all sums at most 3/2", max(by_hand) == Q(3, 2) and v[2] == Q(3, 4)),
            ("mixtures: 3/8 < 0.379005 and 2333/7488 < 0.31157 < 0.356393", Q(2333, 7488) < Q("0.31157") and v[2] * HALF == Q(3, 8) < WHITE and v[8] * Q(1, 8) == Q(2333, 7488) < MOSER)]


def group_pairs(data):
    pairs = {(e["n"], e["triple"]): e for e in data["pairs"]}
    dual = pairs[5, True]
    renamed = [dict(dual, dual=[[kind, *z[1:]] if i == k else z for i, z in enumerate(dual["dual"])])
               for k in range(len(dual["dual"])) for kind in ("slope", "")]
    mix = {e["n"]: Q(*e["value"]) for e in data["mixtures"]}
    x = pair_table(10, data["psd_pair"])
    centred = [[v - Q(1, 4) for v in r] for r in x]
    fine = pair_feasible(x) and positive_semidefinite(centred)
    whole_rows = [[v * 140000 for v in r] for r in centred]
    minors = leading_minors([[int(v) for v in r] for r in whole_rows]) if all(v.denominator == 1 for r in whole_rows for v in r) else []
    sylvester = len(minors) == 10 and min(minors[:9]) > 0 == minors[9] and all(sum(r) == 0 for r in centred)
    accepted = [[[0]], [[1, 1], [1, 1]], [[0, 0], [0, 1]], [[2, -1, -1], [-1, 2, -1], [-1, -1, 2]]]
    refused = [[[-HALF]], [[Q(-1, 10 ** 30)]], [[1, 2], [2, 1]], [[0, 1], [1, 0]], [[0, 0], [0, -HALF]], [[1, 1], [1, 1 - Q(1, 10 ** 9)]],
               [[1, 0, 1], [0, 1, 0], [1, 0, HALF]]]
    tri5 = triple_dual_bound(pairs[5, True])
    x6 = pair_table(12, pairs[6, True]["x"])
    x5 = pair_table(10, pairs[5, True]["x"])
    plain = {n: pair_table(2 * n, pairs[n, False]["x"]) for n in (4, 5, 6)}
    return [("n = 4, 5, 6: pair bounds and row sums allow 13/10, 19/12, 15/8, below the mixture values",
             all(pair_feasible(x) for x in plain.values()) and [pair_top(x) for x in plain.values()] == [Q(13, 10), Q(19, 12), Q(15, 8)]
             and all(pair_top(x) < mix[n] for n, x in plain.items())),
            ("n = 5: a point with all pair constraints and a positive semidefinite covariance", fine),
            ("n = 5: the same covariance has 9 positive leading minors, determinant 0 and row sums 0", sylvester),
            ("the elimination test accepts 4 singular semidefinite matrices and refuses 7 negative or indefinite ones",
             all(positive_semidefinite(z) for z in accepted) and not any(positive_semidefinite(z) for z in refused)),
            ("n = 4, 5, 6: the listed values are the largest overlaps of the listed tables",
             all(pair_top(pair_table(2 * n, e["x"])) == Q(*e["value"]) for (n, _), e in pairs.items())),
            ("n = 5: its value is 111089/70000, below 27/17", pair_top(x) == Q(111089, 70000) < Q(27, 17)),
            ("n = 5: the triple facets force at least 27/17", tri5 == Q(27, 17)),
            ("n = 5: every dual row has a known kind and distinct indices, and a row of unknown kind is refused",
             dual_rows_ok(dual["dual"], 10) and all(triple_dual_bound(e) is None for e in renamed)),
            ("n = 5: the pair point violates a triple facet", least_facet(x) < 0),
            ("n = 5: 27/17 is attained with triple facets, and by a mixture, and M(5) = 3",
             pair_feasible(x5) and least_facet(x5) >= 0 and pair_top(x5) == Q(27, 17) == mix[5] and finite_minimum(5) == 3),
            ("n = 6: triple facets allow 111/59, below the mixture value 411/218",
             pair_feasible(x6) and least_facet(x6) >= 0 and pair_top(x6) == Q(111, 59) < mix[6] == Q(411, 218))]


def group_triple(data):
    vertex = all(a * (1 - c) <= a * (1 - b) + b * (1 - c) for a in (0, 1) for b in (0, 1) for c in (0, 1))
    rng = random.Random(4)
    sub, fail = True, False
    for _ in range(6):
        cuts, vals = random_step(rng, 6)
        for _ in range(12):
            x, y = Q(rng.randint(0, 60), 60), Q(rng.randint(0, 60), 60)
            for s in (1, -1):
                sub = sub and overlap(cuts, vals, s * (x + y)) <= overlap(cuts, vals, s * x) + overlap(cuts, vals, s * y)
    cuts, vals = [Q(-1), Q(0), Q(1)], [Q(1), Q(0)]
    fail = overlap(cuts, vals, Q(3, 2) - HALF) > overlap(cuts, vals, Q(3, 2)) + overlap(cuts, vals, -HALF)
    return [("f(1-h) <= f(1-g) + g(1-h) on the vertices of the cube", vertex),
            ("M(x+y) <= M(x) + M(y) for x, y of the same sign", sub),
            ("the inequality fails for shifts of opposite sign", fail)]


def group_wall(data):
    part = data["wall"]
    n, d = part["N"], part["D"]
    w, rows = part["weights"], part["f"]
    legal = min(w) > 0 and len(w) == len(rows) and all(len(f) == n and min(f) >= 0 and max(f) <= d and 2 * sum(f) == n * d for f in rows)
    total = sum(w)
    over = [uniform_overlaps(f, d) for f in rows]
    scale = Q(1, n * d * d * total)
    mean = [scale * sum(v * (m[k] + m[-k]) for v, m in zip(w, over, strict=True)) for k in range(n)]
    single = min(max(m.values()) for m in over) * Q(2, n * d * d)
    pins = [moments([2], f, d) for f in rows]
    error = moment_radius(n)
    close, room = near_wall(pins, error)
    # A certificate for the three moments holds for each of the 60 functions, so its average holds as well. The quadratic
    # terms are averaged over the moments of the functions and of their reversals; the centre of B is not used.
    loc = data["localisation"]
    vals = [certificate_value(ce, loc["ms"], loc["S"], LOCAL) for ce in loc["certs"]]
    both = [(Q(v, 2 * total), y) for v, (e, a2, b2) in zip(w, pins, strict=True) for y in ((e, a2, b2), (-e, a2, -b2))]
    gaps = [gap(ce, value, both, max(mean), LOCAL, n)[0] for ce, value in zip(loc["certs"], vals, strict=True)]
    return [("wall: probability weights on functions with values in [0,1] and integral 1", legal),
            ("wall: 30 functions with 64 steps over 2^22, and the weights have the sum 10^7", (len(rows), n, d, total) == (30, 64, 1 << 22, 10 ** 7)),
            ("wall: all functions share E = 0, a2 = 0.3898434, b2 = 0 up to 10^-7, errors included", close),
            ("wall: the box B has the centre (0, 0.3898434, 0), and all functions keep the distance 9*10^-7 from its faces", room),
            ("wall: the radius is at least 64*2^-86, and a moment at 10^-7 minus half of this fails both comparisons", wall_radius_ok(error)),
            ("wall: the averaged overlap, reversal included, is below 0.38072", max(mean) < WALL == Q("0.38072")),
            ("wall: its maximum is 214325472665603890063/562949953421312000000, at the shifts 1/16 and -1/16 only",
             max(mean) == WALL_EXACT and [k for k, v in enumerate(mean) if v == max(mean)] == [2]),
            ("wall: every single function has a maximum above 0.4278, the least one is 30107555103851/70368744177664",
             single == Q(30107555103851, 70368744177664) > Q("0.4278") > WALL),
            ("wall: the certificates for three moments, averaged over the 60 functions, respect it by more than 10^-4 with the errors of the moments",
             min(gaps) > Q(1, 10 ** 4)),
            ("wall: it lies below the public lower bound 0.38076031", WALL < TABLE_LOWER)]


GROUPS = {"input": group_input, "norm": group_norm, "knots": group_knots, "moments": group_moments, "tables": group_tables,
          "enclosures": group_enclosures, "lower": group_lower,
          "antisymmetric": group_antisymmetric, "localisation": group_localisation, "upper": group_upper,
          "mixtures": group_mixtures, "pairs": group_pairs, "triple": group_triple, "wall": group_wall}


def run_group(name):
    return [(name, label, bool(ok)) for label, ok in GROUPS[name](load())]


def main():
    argv = sys.argv[1:]
    if argv and not (len(argv) == 2 and argv[0] == "--jobs" and argv[1] in ("1", "2", "3", "4")):
        print("usage: verify_erdos36.py [--jobs 1..4]", file=sys.stderr)
        return 2
    try:
        rows = run_group("input")
    except (OSError, ValueError) as error:  # DataError and the errors of the JSON reader are ValueErrors
        rows = [("input", f"the data file cannot be read: {error}", False)]
    if all(ok for _, _, ok in rows):  # the other groups rely on the shape of the data
        with ProcessPoolExecutor(max_workers=int(argv[1]) if argv else 4) as pool:
            rows += [r for part in pool.map(run_group, [g for g in GROUPS if g != "input"]) for r in part]
    for name, label, ok in rows:
        print(f"{'ok  ' if ok else 'FAIL'} [{name}] {label}")
    bad = sum(not ok for _, _, ok in rows)
    print(f"{'VERIFIED' if not bad else 'FAILED'}: {len(rows)} checks, {bad} failed")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
