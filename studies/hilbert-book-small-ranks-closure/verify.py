"""Reconstruct the matrices and certify the Schur forms by integer elimination."""

from fractions import Fraction
from hashlib import sha256
from math import isqrt
import json
import sys


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def count(r, e):
    if r <= 9:
        return (0, 9, 12, 14, 17, 18, 20, 22, 23, 25)[r] + e
    cuts = ((11, 6), (16, 5), (36, 4)) if e == 0 else (
        (10, 8), (11, 7), (14, 6), (19, 5), (41, 4))
    return 2*r + next((q for last, q in cuts if r <= last), 3)


def obstruction(r, e, b):
    """Optimise the rational trace weight at row budget b."""
    s = Fraction(isqrt(10**12*r - 1) + 1, 10**6)
    require(s*s >= r and b > 2*r, "bad chord parameters")
    a = max(s, Fraction(2*r + b*s - r*(b-2*r), 2*(b-2*r)))
    return 4*(a+r)*(2*r*(a+1)-b*(a-s)) >= (b-e)*r*(1+s)**2


def signed_barrier(r, b):
    """The two strict necessary inequalities for signed geometric arms."""
    if (b-2)**2 <= 64*r:
        return True
    q = b - 2*r
    y = q*(r-1) - 2*r
    return r >= 12 and (y <= 0 or y*y <= 4*q*q*r)


def witness(r, n):
    m = min(n - 2*r, 1 + isqrt(4*r-1))
    require(m >= 2, "too few correction rows")
    D = (isqrt(10**6*r)+2)*10**13*r**6
    C, d = 10**16*r**6, 10**10*r**4
    rows = [[D if i == j else 0 for j in range(r)] for i in range(r)]
    rows.extend([[D-1 if i == j else 2*((i-j)**2-1) for j in range(r)]
                 for i in range(r)])
    rows.extend([[C+sign*j*d for j in range(r)] for sign in (1, -1)])
    rows.extend([[C]*r for _ in range(m-2)])
    rows.extend([[0]*r for _ in range(n-2*r-m)])
    return D, rows


def minors(H):
    """Bareiss pivots are consecutive leading minors until the first failure."""
    previous = 1
    for i, row in enumerate(H):
        pivot = row[i]
        yield pivot
        if pivot <= 0:
            return
        for j in range(i+1, len(H)):
            for k in range(j, len(H)):
                H[j][k], rem = divmod(pivot*H[j][k] - row[j]*row[k], previous)
                require(rem == 0, "inexact elimination")
        previous = pivot


def audit(r, e, D, rows):
    k = len(rows) - e
    if k <= 0 or D <= 0 or any(len(row) != r for row in rows):
        return "shape", []
    if any(min(row) < 0 for row in rows):
        return "sign", []
    if any(sum(x*x for x in row) > D*D for row in rows):
        return "norm", []
    columns = list(zip(*rows))
    sums = list(map(sum, columns))
    H = [[k*(sum(a*b for a, b in zip(x, y)) - (2*D*D if i == j else 0))
          - sums[i]*sums[j] for j, y in enumerate(columns)]
         for i, x in enumerate(columns)]
    determinants = list(minors(H))
    ok = len(determinants) == r and min(determinants) > 0
    return ("pass" if ok else "minor"), determinants


def main(emit):
    digest = sha256()
    matrices = row_count = positives = negatives = 0
    for e, ranks in ((0, range(1, 37)), (2, (*range(1, 44), 49))):
        for r in ranks:
            n = count(r, e)
            label = (r, e, n)
            require(obstruction(r, e, n-1), ("lower", label))
            require(not obstruction(r, e, n), ("dual at optimum", label))
            if e == 2:
                require(signed_barrier(r, n-1) and not signed_barrier(r, n),
                        ("geometric lower", label))
            D, rows = witness(r, n)
            require(len(rows) == n, ("row count", label))
            status, pivots = audit(r, e, D, rows)
            require(status == "pass", (status, label))
            matrices += 1
            row_count += n
            positives += len(pivots)
            record = json.dumps(dict(r=r, e=e, n=n, D=D, A=rows, minors=pivots),
                                separators=(",", ":"))
            digest.update((record + "\n").encode())
            if emit:
                print(record)
            for expected, bad in (
                ("minor", rows[:-1]),
                ("norm", [[D+1] + [0]*(r-1)] + rows[1:]),
                ("sign", [[-D] + [0]*(r-1)] + rows[1:]),
                ("shape", [rows[0][:-1]] + rows[1:]),
            ):
                require(audit(r, e, D, bad)[0] == expected, ("control", label, expected))
                negatives += 1
    require(list(minors([[2, 1, 0], [1, 2, 1], [0, 1, 2]])) == [2, 3, 4],
            "tridiagonal control")
    require(list(minors([[1, 1], [1, 1]])) == [1, 0], "singular control")
    require(list(minors([[1, 2], [2, 1]])) == [1, -3], "indefinite control")
    print(f"PASS {matrices} matrices, {row_count} rows, {positives} positive minors, "
          f"{negatives} matrix rejections, 3 determinant controls\n"
          f"SHA-256 {digest.hexdigest()}", file=sys.stderr if emit else sys.stdout)


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--emit"]):
        raise SystemExit("usage: verify.py [--emit]")
    main(bool(sys.argv[1:]))
