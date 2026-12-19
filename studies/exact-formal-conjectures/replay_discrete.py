"""Reconstruct the two discrete certificates using integer and rational arithmetic.

The diagnostic flags here describe the exact aliases and tolerance bounds.
The generators exercise the corresponding binary64 operations separately.
"""

import json
import sys
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import gcd
from pathlib import Path


def integer(x):
    if x.denominator != 1:
        raise ValueError(f"Non-integral certificate entry {x}")
    return x.numerator


def krein(spectrum):
    # In the adjacency basis (I, A, J−I−A), dualise the eigenmatrix by
    # multiplicities and valencies, then multiply the columns pointwise.
    rows = [(1, x, 98 - x if x == 14 else -1 - x) for x, _ in spectrum]
    dual = [[Fraction(m * a, b) for a, b in zip(row, rows[0])]
            for row, (_, m) in zip(rows, spectrum)]
    answer = []
    for i, j in combinations_with_replacement((1, 2), 2):
        column = [x * y for x, y in zip(dual[i], dual[j])]
        answer.append([integer(49 * sum(u*v for u, v in zip(row, column)) / 99)
                       for row in rows])
    return answer


def two_cells():
    count, keep = 0, []
    for a in range(1, 50):
        b = 99 - a
        g = gcd(a, b)
        # Positive solutions to ax = by are multiples of (b/g, a/g).
        for t in range(1, 14*g//b + 1):
            x, y = t*b//g, t*a//g
            u, v = 14 - x, 14 - y
            if u >= a or v >= b or a*u % 2 or b*v % 2:
                continue
            count += 1
            root = u + v - 14
            if root*(root+1) == 12:
                keep.append([a, x, y])
    return count, keep


def three_cells():
    # The diagonal determines the symmetric quotient. On the plane
    # perpendicular to (1,1,1), the first two moments determine both roots.
    moments = {(x+y, x*x + y*y) for x, y in combinations_with_replacement((3, -4), 2)}
    count, keep = 0, []
    for u, v, w in product(range(0, 15, 2), repeat=3):
        h = 7 - (u + v + w)//2
        x, y, z = h+w, h+v, h+u
        if min(x, y, z) < 0:
            continue
        count += 1
        trace = u + v + w - 14
        squares = u*u + v*v + w*w + 2*(x*x + y*y + z*z) - 196
        if (trace, squares) in moments:
            keep.append([x, y, z])
    return count, sorted(keep)


def perturbation(x, y, z):
    if x != y or x != z or 14 - 3*x != -4:
        raise ValueError("Expected a scalar action on the restricted plane")
    bits = 54
    t = Fraction(1, 2**bits)
    # Raise the first cross-degree by t, lowering two diagonal entries.
    # The contrast of these two cells loses 2t. The other roots are fixed.
    lam = 14 - 2*(x+t) - y
    delta = lam + 4
    # The compressed 3-projector has just one nonzero eigenvalue r.
    # The Schur product tested on the ones vector gives tr(R(I−R)).
    r = delta / 7
    trace = r * (1-r)
    if trace >= 0 or -49 * trace != lam*lam + lam - 12:
        raise ValueError("Missing Schur obstruction")
    # 2⁻⁵³ is half the narrowest adjacent spacing at 2 and 6.
    passes = t < Fraction(1, 2**53) and abs(delta) < Fraction(1, 10**12)
    dyadic = [bits, int(passes), int((x+t).denominator > 1),
              integer(-49 * trace * delta.denominator**2)]
    # Only the two cross-blocks incident with the first cell are complemented.
    dx, dy = 33 - 2*x, 33 - 2*y
    return dyadic, [14 + dx + dy, 14 + dx, 14 + dy]


def conway():
    # Recover the multiplicities from tr(A²) and check tr(A).
    r, s = [x for x in range(14, -15, -1) if x*(x+1) == 12]
    f = integer(Fraction(99*14 - 14**2 - 98*s*s, r*r - s*s))
    spectrum = [[14, 1], [r, f], [s, 98-f]]
    if sum(m*x for x, m in spectrum):
        raise ValueError("Nonzero adjacency trace")
    triangles = integer(Fraction(sum(m*x**3 for x, m in spectrum), 6))
    two, pairs = two_cells()
    three, triples = three_cells()
    (unique,) = triples
    dyadic, degrees = perturbation(*unique)
    return dict(spectrum=spectrum, triangles=triangles, krein49=krein(spectrum),
                two_balanced=two, two_survivors=pairs, three_even=three,
                three_survivors=triples, dyadic=dyadic, switch_degrees=degrees)


def anisotropy(p, cross):
    # A nonzero solution has y ≠ 0. The quadratic in x/y would split.
    if pow(cross**2 - 4, (p-1)//2, p) != p-1:
        raise ValueError(f"Quadratic discriminant splits modulo {p}")
    return 0


def length_obstructions():
    rows = []
    for n in (6, 14, 18, 22, 24, 28, 30):
        sums = [[a, b] for a in range(0, n+1, 2) for b in range(a, n+1, 2)
                if a*a + b*b == 2*n]
        p = next(k for k in range(3, n+1, 4) if n % k == 0)
        # The first divisor congruent to 3 modulo 4 must be prime.
        rows.append([n, p, sums, anisotropy(p, 0)])
    return rows


def power_at(rows, frequency):
    # Evaluate the power sum in Z[X]/(X^4+1) at the eighth roots.
    coeff = [0]*4
    for row in rows:
        for i, j in product(range(8), repeat=2):
            k = (frequency * (i-j)) % 8
            coeff[k % 4] += row[i]*row[j] * (1 if k < 4 else -1)
    return coeff


def periodic_pair():
    rows = [[1 if x == "+" else -1 for x in s] for s in ("+------+", "+--++-+-")]
    # Evaluate each autocorrelation polynomial at X=64, shifted by X⁷.
    # Each coefficient of their sum has magnitude at most 16, so balanced
    # digits recover the signed lags without carries.
    value = 0
    for row in rows:
        forward = sum(x * 64**i for i, x in enumerate(row))
        reverse = sum(x * 64**(7-i) for i, x in enumerate(row))
        value += forward * reverse
    coeff = []
    for _ in range(15):
        value, digit = divmod(value + 32, 64)
        coeff.append(digit - 32)
    if value or coeff[7] != 16 or coeff != coeff[::-1]:
        raise ValueError("Invalid autocorrelation product")
    lags = coeff[8:]
    energy = sum(t*t for t in lags)
    flat = all(power_at(rows, f) == [16, 0, 0, 0] for f in range(8))
    if not (flat and energy):
        raise ValueError("Missing aperiodic defect or periodic cancellation")
    return dict(a=rows[0], b=rows[1], lags=lags, energy=energy, fft_pass=flat)


def near_antipode():
    q = 2**56
    k = q//2 + 1
    # ζ^(q/2) = −1. At each quadratic step the two conjugate factors
    # (a + bζ)(a − bζ) give a² − b²ζ². The final root is −1.
    reduced = [1] + [0]*(k - q//2 - 1) + [-1]
    a, b = reduced
    order = q
    while order > 2:
        a, b = a*a, -b*b
        order //= 2
    # k/q rounds to 1/2. Even the exact chord is shorter than 8/q.
    passes = 2**54 < q and 8 * 2**50 < q
    return dict(q=q, exponent=k, remainder=reduced, norm=a-b, binary64_pass=passes)


def golay():
    n = 15
    norm = n**n
    if norm % (5**n) or norm % (5**(n+1)) == 0 or n % 2 == 0:
        raise ValueError("Missing odd valuation at 5")
    determinant = dict(n=n, q=3, norm=norm, v5=n, isotropic=anisotropy(5, -1))
    return dict(lengths=length_obstructions(), alias=periodic_pair(),
                gram=near_antipode(), eisenstein=determinant)


def verify(path, expected):
    # Byte equality also rejects duplicate keys, floats and trailing data.
    encoded = (json.dumps(expected, separators=(",", ":")) + "\n").encode("ascii")
    with Path(path).open("rb") as stream:
        if stream.read(len(encoded) + 1) != encoded:
            raise SystemExit(f"Certificate mismatch in {path}")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("Run replay_discrete.py conway.json golay.json")
    verify(sys.argv[1], conway())
    verify(sys.argv[2], golay())
