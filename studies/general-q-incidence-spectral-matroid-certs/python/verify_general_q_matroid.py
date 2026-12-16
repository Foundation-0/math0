"""Reconstruct and verify the canonical certificate using integer arithmetic."""
import argparse
from fractions import Fraction
from itertools import combinations, product
import json
from pathlib import Path

TARGET = Path(__file__).resolve().parents[1] / "certificate.json"
ORDERS = (2, 3, 4, 5, 7, 17)


class Invalid(ValueError):
    pass


def require(ok, message):
    if not ok:
        raise Invalid(message)


def spectral(q, n):
    def geometric(t):
        s = sum(q**j for j in range(t))
        require((q - 1) * s == q**t - 1, "geometric sum")
        return s

    v, k, lam = map(geometric, (n, n-1, n-2))
    d = q**(n-2)
    gap = k*k - d
    ratio = Fraction(d, k*k)
    moment = v * (k*k + (v-1)*lam*lam)
    row = [q, n, v, k, lam, d, gap, v*k, moment, ratio.numerator, ratio.denominator]
    check_spectrum(row)
    return row


def check_spectrum(row):
    q, n, v, k, lam, d, gap, edges, moment, num, den = row
    require(k == d+lam and v == q*k+1 and d == q**(n-2), "parameters")
    require(gap == lam*v == k*k-d > 0, "gap")
    require(0 < num < den and num*k*k == den*d, "squared ratio")
    require(edges == v*k and moment == v*(k*k+(v-1)*lam*lam), "counts")
    require(v*k == k*k + (v-1)*d, "trace")
    require(moment == k**4 + (v-1)*d*d, "second moment")
    if n == 3:
        require(v == gap == q*q+q+1 and v*k == (q+1)*v, "plane")


def plane(q):
    points = [(1, i, j) for i, j in product(range(q), repeat=2)]
    points += [(0, 1, j) for j in range(q)] + [(0, 0, 1)]
    # Polynomial basis 1,t with t^2 = t+1.
    table = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))

    def incident(p, l):
        a, b, c = p
        x, y, z = l
        if q == 4:
            return table[a][x] ^ table[b][y] ^ table[c][z] == 0
        return (a*x+b*y+c*z) % q == 0

    return [sum(1 << i for i, p in enumerate(points) if incident(p, line))
            for line in points]


def check_plane(q, rows):
    v = q*q+q+1
    k = q+1
    require(len(rows) == v and all(0 <= r < 1 << v for r in rows), "shape")
    cols = [sum(((r >> j) & 1) << i for i, r in enumerate(rows)) for j in range(v)]
    require(all(r.bit_count() == k for r in rows), "row degree")
    for i, a in enumerate(cols):
        for j, b in enumerate(cols):
            require((a & b).bit_count() == 1+q*(i == j), "Gram entry")
    checksum = sum((i+1)*(j+1) for i, row in enumerate(rows)
                   for j in range(v) if (row >> j) & 1)
    result = [q, v, k, v*k, checksum]
    for seed in range(4):
        x = [i for i in range(v) if (i+seed) % 5 < seed+1]
        y = sum(1 << j for j in range(v) if (2*j+seed) % 7 <= seed)
        a, b = len(x), y.bit_count()
        edges = sum((rows[i] & y).bit_count() for i in x)
        lhs = (v*edges-k*a*b)**2
        rhs = q*a*(v-a)*b*(v-b)
        require(lhs <= rhs, "mixing")
        result += [a, b, edges, lhs, rhs]
    return result


def cross(a, b):
    return tuple(a[i-2]*b[i-1] - a[i-1]*b[i-2] for i in range(3))


def det(a, b, c):
    return sum(x*y for x, y in zip(cross(a, b), c, strict=True))


COLUMNS = ((1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0),
           (1, 0, 1), (0, 1, 1), (1, 1, 1))
LINES = {(0, 1, 3), (0, 2, 4), (1, 2, 5), (2, 3, 6), (1, 4, 6), (0, 5, 6)}
SPECIAL = (3, 4, 5)


def check_matroid(columns, p, fano):
    minors = []
    for t in combinations(range(7), 3):
        d = det(*(columns[i] for i in t))
        dependent = t in LINES or (fano and t == SPECIAL)
        require((d % p == 0) == dependent, "rank pattern")
        minors.append(d % p)
    return [p] + minors


def hexagon(t):
    a, b, c = (t, 0, 1), (t+2, 0, 1), (t+5, 0, 1)
    u, v, w = (0, 1, 1), (3, 1, 1), (t+9, 1, 1)
    joins = [(a, v, u, b), (a, w, u, c), (b, w, v, c)]
    pts = [cross(cross(i, j), cross(k, l)) for i, j, k, l in joins]
    return joins, pts


def check_hexagon(joins, pts):
    for (a, b, c, d), p in zip(joins, pts, strict=True):
        require(det(a, b, d) and det(a, c, d) and any(p), "degenerate join")
        require(det(a, b, p) == det(c, d, p) == 0, "intersection")
    require(det(*pts) == 0, "Pappus")
    return [x for p in pts for x in p] + [det(*pts)]


def rounded(n):
    """Nearest binary64 integer, breaking midpoints toward even."""
    step = 1 << max(0, n.bit_length()-53)
    a, b = divmod(n, step)
    return (a + (2*b > step or (2*b == step and a % 2 == 1))) * step


def trap(q):
    v = q*q+q+1
    gap = (q+1)**2 - q
    left = rounded(rounded((q+1)**2) - q)
    right = rounded(rounded(rounded(q*q)+q)+1)
    poly = q**6 + q**3
    row = [q, gap, left, right, left-right, left-rounded(v), poly, rounded(poly)]
    check_trap(row)
    return row


def check_trap(row):
    q, gap, left, right, residual, collapsed, poly, approx = row
    v = q*q+q+1
    require(gap == v and poly == q**3*(q**3+1), "exact residual")
    require(residual == left-right and collapsed == left-rounded(v), "residual")
    require(approx == rounded(poly), "rounded polynomial")
    if q <= 17:
        require(left == right == gap and rounded(poly) == poly, "small control")
    else:
        require(left-right == 4 and left == rounded(v) != v, "rounding order")
        require(poly % 4 == 2 and rounded(poly) % 4 == 0, "low bit")


def build():
    rows = {
        "spectral": [spectral(q, n) for q in (1, *ORDERS) for n in range(3, 7)],
        "incidence": [check_plane(q, plane(q)) for q in ORDERS],
        "fano": [check_matroid(COLUMNS, 2, True)],
        "non_fano": [check_matroid(COLUMNS, p, False) for p in (3, 5, 7, 17)],
        "pappus": [[t, *check_hexagon(*hexagon(t))] for t in range(1, 13)],
        "rounding": [trap(q) for q in (*ORDERS, 2**27+1)],
    }
    require(rows["rounding"][-2][-2] == 24142482, "specialization")
    return rows


def encode(rows):
    entries = [json.dumps(key) + ":" + json.dumps(value, separators=(",", ":"))
               for key, value in rows.items()]
    return ("{\n" + ",\n".join(entries) + "\n}\n").encode("ascii")


def verify(data, reference):
    require(data == reference, "certificate mismatch")


def rejected(fn, *args):
    try:
        fn(*args)
    except Invalid:
        return 1
    raise Invalid(f"false accept by {fn.__name__}")


def mutations(rows, reference):
    counts = {}
    for key, section in rows.items():
        count = 0
        for row in section:
            for j, original in enumerate(row):
                row[j] ^= 1
                count += rejected(verify, encode(rows), reference)
                row[j] = original
        counts[key] = count

    # Perturb recomputed quantities before checking the algebraic laws.
    for key, fn in (("spectral", check_spectrum), ("rounding", check_trap)):
        count = 0
        for row in rows[key]:
            for j in range(2, len(row)):
                altered = row.copy()
                altered[j] += 1
                count += rejected(fn, altered)
        counts[key + "_laws"] = count

    # Preserve both degrees by switching opposite corners of a rectangle.
    switches = 0
    for q in ORDERS:
        lines = plane(q)
        for i in range(1, 5):
            a, b = lines[0] & ~lines[i], lines[i] & ~lines[0]
            mask = (a & -a) | (b & -b)
            altered = lines.copy()
            altered[0] ^= mask
            altered[i] ^= mask
            switches += rejected(check_plane, q, altered)
    counts["switches"] = switches
    for p in (2, 3):
        count = 0
        for i, j in product(range(7), range(3)):
            altered = [list(c) for c in COLUMNS]
            altered[i][j] ^= 1
            count += rejected(check_matroid, altered, p, p == 2)
        counts[f"coordinates_mod_{p}"] = count
    count = 0
    for t in range(1, 13):
        joins, points = hexagon(t)
        for i in range(3):
            altered = [list(p) for p in points]
            altered[i][0] += 1
            count += rejected(check_hexagon, joins, altered)
    counts["intersection"] = count
    require(encode(rows) == reference and sum(counts.values()) >= 90, "mutation coverage")
    return counts


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    rows = build()
    data = encode(rows)
    counts = mutations(rows, data)
    if args.write:
        TARGET.write_bytes(data)
    verify(TARGET.read_bytes(), data)
    print("Rejected", sum(counts.values()), "mutations with zero false accepts", counts)


if __name__ == "__main__":
    main()
