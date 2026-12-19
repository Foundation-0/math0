"""Rational curvature and defect certificates for the Dittert functional."""

import json
from fractions import Fraction as F
from functools import reduce
from itertools import permutations
from math import factorial, prod
from operator import add, mul


def require(ok):
    if not ok:
        raise ArithmeticError("inconsistent Dittert certificate")


def per(a):
    return sum(prod(row[j] for row, j in zip(a, p)) for p in permutations(range(len(a))))


def minor(a, rows, cols):
    return per([[x for j, x in enumerate(row) if j not in cols]
                for i, row in enumerate(a) if i not in rows])


def helmert(n):
    return [[1]*i + [-i] + [0]*(n-i-1) for i in range(1, n)]


def frame(n, face):
    """Each tuple spans a block. Omit the flat coordinate on the order-three face."""
    def outer(x, y):
        return [a*b for a in x for b in y]

    m = n - face
    ones = [0]*face + [1]*m
    hs = [[0]*face + h for h in helmert(m)]
    if face:
        e = [1] + [0]*m
        v = [m] + [-1]*m
        yield outer(v, ones), outer(ones, v)
        for h in hs:
            yield outer(e, h), outer(ones, h)
            yield outer(h, e), outer(h, ones)
    else:
        for h in hs:
            yield (outer(ones, h),)
            yield (outer(h, ones),)
    if not (face and n == 3):
        for h in hs:
            for g in hs:
                yield (outer(h, g),)


def bareiss(a):
    """The leading minors of a positive definite integer matrix need no pivoting."""
    last = 1
    for k, row in enumerate(a):
        pivot = row[k]
        require(pivot > 0)
        for dst in a[k+1:]:
            for j in range(k+1, len(a)):
                dst[j], rem = divmod(pivot*dst[j] - dst[k]*row[j], last)
                require(rem == 0)
        last = pivot
    return last


def blocks(a, s, face):
    n = len(a)
    d = s**(n-2)
    cells = [divmod(x, n) for x in range(n*n)]
    # On the total-zero space the two constant all-ones terms disappear.
    def shifted(i, j, k, l):
        h = d*((i == k) + (j == l))
        if i != k and j != l:
            h += minor(a, {i, k}, {j, l})
        return 32*h - d*((i, j) == (k, l))

    cofactors = {minor(a, {i}, {j}) for i, j in cells if a[i][j]}
    require({x*s for x in cofactors} == {per(a)})
    matrix = [[shifted(*x, *y) for y in cells] for x in cells]
    basis = list(frame(n, face))
    vectors = [v for block in basis for v in block]
    require(len(vectors) == n*n - 1 - face - (face and n == 3))
    require(all(sum(v) == 0 and (not face or v[0] == 0) for v in vectors))
    images = [[sum(map(mul, row, v)) for row in matrix] for v in vectors]
    reduced = [[sum(map(mul, u, w)) for w in images] for u in vectors]
    compressed = []
    offset = 0
    det = 1
    for block in basis:
        end = offset + len(block)
        for row in reduced[offset:end]:
            require(not any(row[:offset] + row[end:]))
        x = reduced[offset][offset]
        if len(block) == 1:
            compressed.append([x])
            det *= x
        else:
            y, z = reduced[offset][offset+1], reduced[offset+1][offset+1]
            compressed.append([x, y, z])
            det *= x*z - y*y
        offset = end
    require(bareiss(reduced) == det)
    return compressed


def measured_phi(a):
    # Fix the order of all additions across versions of the interpreter.
    f = [list(map(float, row)) for row in a]
    r, c = [prod(reduce(add, row) for row in m) for m in (f, zip(*f))]
    return r + c - reduce(add, (prod(row[j] for row, j in zip(f, p))
                               for p in permutations(range(len(f)))))


def ratio(x):
    return [x.numerator, x.denominator]


def certify(n, face):
    m = n - 1
    s = m*m if face else n
    a = [[(m-1 if i*j else m if i+j else 0) if face else 1
          for j in range(n)] for i in range(n)]
    require(all(sum(row) == s for row in a + list(zip(*a))))
    gap = F(per(a), s**n) - F(factorial(n), n**n)
    require(gap > 0 if face else gap == 0)
    # Checkerboard variation on the first two available rows and columns.
    pair = {face, face+1}
    coeff = F(2*minor(a, pair, pair), s**(n-2))
    require((coeff == 0) == (face and n == 3))
    base = [[F(x, s) for x in row] for row in a]
    perturbed = [[x + (F((-1)**(i+j), 2**30) if i in pair and j in pair else 0)
                  for j, x in enumerate(row)] for i, row in enumerate(base)]
    require(per(perturbed) - per(base) == coeff / 2**60)
    ulps = (measured_phi(base) - measured_phi(perturbed))*2**52
    require(ulps == int(ulps))

    # The order-three ridge and the transverse coordinate may each move by r.
    k = n - 2
    power = 2*n + 8
    radius = F(1, 2**power)
    delta = radius * (2 if face and n == 3 else 1)
    require(8*n*delta <= 1)
    error = k*delta*(2*n*n*m*F(9, 8)**(k-1) + m*m*factorial(k)*F(5, 8)**(k-1))
    contraction = 32*n*error
    require(contraction < 1)
    case = dict(n=n, face=face, blocks=blocks(a, s, face), radius_bits=power,
                contraction=ratio(contraction), gap=ratio(gap),
                quadratic=ratio(coeff), ulps=int(ulps))
    if face:
        # Transfer up to one more radius of mass into the empty corner.
        require(8*n*(delta+radius) <= 1)
        bound = 2*F(9, 8)**m + factorial(m)*F(5, 8)**m
        floor = gap - 2*radius*bound
        require(floor > 0)
        case["inward_floor"] = ratio(floor)
    return case


if __name__ == "__main__":
    print(json.dumps([certify(n, f) for n in (3, 4, 5) for f in (0, 1)],
                     separators=(",", ":")))
