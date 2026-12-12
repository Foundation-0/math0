"""Check every field emitted by the native verifier against exact Python arithmetic."""

import subprocess
from collections import Counter
from itertools import product


def require(ok, message):
    if not ok:
        raise ValueError(message)


def evaluate(p, x):
    return sum(c * x**i for i, c in enumerate(p))


def univariate(row, uni):
    d = row[0]
    require(d in (2, 3, 4) and len(row) == 3*d + 10, "native univariate shape")
    f = row[1:d+2]
    require(f[-1] and max(map(abs, f)) <= 3, "native univariate domain")
    g = [i*c for i, c in enumerate(f) if i]
    res, disc = row[d+2:d+4]
    require(res == uni.resultant(f, g), "native PRS comparison")
    require(disc * f[-1] == (-1)**(d*(d-1)//2) * res, "native discriminant")
    u, v = row[d+4:2*d+3], row[2*d+3:-7]

    # Check even singular adjugate rows, where the polynomial identity alone
    # would also accept an all-zero cofactor vector.
    matrix = uni.sylvester_matrix(f, g)
    for i, c in enumerate(u[::-1] + v[::-1]):
        minor = [r[:-1] for j, r in enumerate(matrix) if i != j]
        require(c == (-1)**i * uni.elimination(minor), "native adjugate")
    terms = [a + b for a, b in zip(uni.multiply(u, f), uni.multiply(v, g))]
    require(terms == [res] + [0]*(2*d-2), "native polynomial identity")
    for x, actual in zip(range(-3, 4), row[-7:]):
        require(evaluate(u, x)*evaluate(f, x) + evaluate(v, x)*evaluate(g, x)
                == res == actual, "native evaluation grid")


def multivariate(row, multi):
    require(len(row) == 19, "native multivariate shape")
    first, second = tuple(row[1:4]), tuple(row[4:7])
    require(min(first + second) >= 0, "negative exponent")
    for order, sign in zip(multi.ORDERS, row[7:10]):
        s, t = multi.weight(order, first), multi.weight(order, second)
        require(sign == (s > t) - (s < t), "native order comparison")
    require(row[10] == int(multi.divides(first, second)), "native divisibility")
    a, b, x, y, z, s, q, h = row[11:]
    require(s == b*x*z*z - a*y**4 == q, "native syzygy")
    require(h == 1, "native unit certificate")
    return a, b, x, y, z


def check(program, uni, multi):
    result = subprocess.run([str(program), "--dump"], capture_output=True,
                            text=True, check=True)
    totals, points = Counter(), set()
    for line in result.stdout.splitlines():
        row = list(map(int, line.split()))
        require(row and all(-2**63 <= c < 2**63 for c in row), "native integer range")
        if row[0]:
            univariate(row, uni)
        else:
            points.add(multivariate(row, multi))
        totals[row[0]] += 1
    require(totals == {2: 128, 3: 128, 4: 128, 0: 2000}, "native batch counts")
    choices = (-2, -1, 1, 2)
    require(points == set(product(choices, choices, *[range(-2, 3)]*3)),
            "missing parameter/grid point")
    print("native oracle passed univariate=384 multivariate=2000")
