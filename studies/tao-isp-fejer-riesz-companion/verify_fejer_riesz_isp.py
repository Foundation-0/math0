"""Exact replay. Polynomial coefficient lists are low degree first."""
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from math import ceil
import json


def check(test, why):
    if not test:
        raise ArithmeticError(why)


def add(*ps):
    a = [sum(p[i] for p in ps if i < len(p))
         for i in range(max(map(len, ps)))]
    while len(a) > 1 and not a[-1]:
        a.pop()
    return a


def mul(p, q):
    a = [0]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            a[i+j] += x*y
    return add(a)


def minor(A, i, j):
    return [row[:j]+row[j+1:] for row in A[:i]+A[i+1:]]


def det(A):
    if not A:
        return [1]
    return add(*(mul(mul([(-1)**j], a), det(minor(A, 0, j)))
                 for j, a in enumerate(A[0])))


def value(p, x):
    y = 0
    for a in reversed(p):
        y = y*x+a
    return y


def reduce_poly(a, p):
    while len(a) >= len(p):
        a = add(a, mul([0]*(len(a)-len(p))+[-a[-1]], p))
    return a


def atoms(m, r, p, v):
    # All coordinates below are numerators over common denominators.
    W = [0, 1]
    if m == 1:
        return dict(minus_one=W)
    if m > 3:
        # The reconstruction below is a degree-m recurrence with a closed
        # form only for m <= 3. For larger m the certificate keeps the
        # moment/lower-bound data and records atoms as null.
        return None
    den = mul([2], v[0])
    x = add(v[0] if m == 3 else [0], mul([-1], v[1]))
    h = add(den, x) if m == 3 else [1]
    b = mul([-2*r, 1], den) if m == 3 else W
    a = add(mul(W, h), mul([-1], b))
    C = [[1], x]
    for k in range(2, m+1):
        C.append(add(mul(mul([2], x), C[-1]), mul(mul([-1], mul(den, den)), C[-2])))
    power = [1]
    for k in range(m+1):
        target = [-2*r**k] if k else W
        diff = add(mul(b, C[k]), mul(power, add(mul([(-1)**k], a),
                                                  mul(mul([-1], h), target))))
        check(reduce_poly(diff, p) == [0], 'primal atom moment')
        power = mul(power, den)
    return dict(cos_num=x, cos_den=den, minus_num=a, pair_num=b, mass_den=h)


def series(m, order=12):
    # det(yI - t^M A/2) evaluated as a power series in t
    n = m//2+1
    y = [1]
    for k in range(1, order+1):
        B = [[add(y if i == j else [0],
                  *([0]*(m-abs(i-l))+[-1] for l in {j, m-j} if i != l))
              for j in range(n)] for i in range(n)]
        f = det(B)+[0]*(k+1)
        check(not any(f[:k]), 'series induction')
        # At zero the reflection quotient has spectrum 1,0,...,0.
        y.append(-f[k])
    check(y[2] == (0 if m == 1 else 2 if m == 2 else 1), 'subleading')
    return y


def spectral(m, r):
    # Reflection quotient of W I - A and first adjugate column
    n = m//2+1
    A = [[2*r**abs(i-j) if i != j else 0 for j in range(m+1)]
         for i in range(m+1)]
    B = [[[-sum(row[k] for k in {j, m-j}), int(i == j)]
          for j in range(n)] for i, row in enumerate(A[:n])]
    p = det(B)
    v = [mul([(-1)**i], det(minor(B, 0, i))) for i in range(n)]
    v = [v[min(i, m-i)] for i in range(m+1)]
    for i, row in enumerate(A):
        h = add(mul([0, 1], v[i]), *(mul([-a], b) for a, b in zip(row, v)))
        check(h == (p if i in (0, m) else [0]), 'moment recurrence')
    norm = add(*(mul(a, a) for a in v))
    obj = add(*(mul([a], mul(v[i], v[j])) for i, row in enumerate(A)
                for j, a in enumerate(row)))
    check(add(mul([0, 1], norm), mul([-1], obj)) == mul(mul([2], v[0]), p),
          'zero gap polynomial')
    scale = 10**19
    lo, hi = 0, 2*m*r**m*scale+1
    while hi-lo > 1:
        k = (hi+lo)//2
        if value(p, F(k, scale)) <= 0:
            lo = k
        else:
            hi = k
    x = F(lo, scale)
    check(value(p, x) <= 0 < value(p, F(hi, scale)), 'root bracket')
    check(all(value(a, x) > 0 for a in v), 'adjugate sample')
    if m == 1 or r == 1 or (m == 2 and r == F(49, 36)):
        check(value(p, x) == 0 and value(obj, x) == x*value(norm, x), 'rational')
    return dict(poly=p, vector=v, floor19=lo, gap=0, atoms=atoms(m, r, p, v))


def construct(m, r):
    # Squared normalized variables, each lifted to a +/- pair.
    sums = [0]*(m+1)
    packets = []
    N = 0
    for k in range(1, m+1):
        delta = -r**k-sums[k]
        if not delta:
            continue
        copies = ceil(abs(F(delta)/k))
        a = F(delta)/(copies*k)
        check(abs(a) <= 1, 'disk')
        packets.append([k, copies, a])
        N += 2*k*copies
        for j in range(k, m+1, k):
            sums[j] += k*copies*a**(j//k)
    check(sums[1:] == [-r**k for k in range(1, m+1)], 'Newton')
    if m == 2 and r % 2 == 0:
        L = r*r+2
        J = L//2
        delta2 = F(2*J, J-1)
        check(2*J == L and J % 2 == 1 and delta2 <= 4 and r+2 <= L and
              2*(J*r*r+(J-1)*delta2) == L*L and 2-L == -r*r, 'cosines')
        return 2+2*L, 'balanced cosines'
    if r == 1:
        return 2+2*m, 'nonidentity roots'
    return N+2, packets


def row(m, q):
    r, d = q*q, 2*m+2
    out = spectral(m, r)
    D, packets = construct(m, r)
    s = sum(F((2*r)**j+r**j, j) for j in range(1, m+1))
    L = (3*s//2)
    check(2*(L+1) > 3*s and 2*L >= d, 'Taylor tail')
    mu = d*q**d
    check(mu > sum(r**j for j in range(1, m+1)), 'binomial')
    out.update(m=m, q=q, discrete=D, packets=packets,
               tao=max(2*d+1, 2*L+2), baseline=(d-1)*mu+2*d+1)
    check((D-2)*10**19 >= out['floor19'], 'lower bound')
    return out


def mm(A, B):
    cols = list(zip(*B))
    return [[sum(x*y for x, y in zip(row, col)) for col in cols] for row in A]


def rank(A):
    A = [list(map(F, row)) for row in A]
    k = 0
    for j in range(len(A[0])):
        i = next((i for i in range(k, len(A)) if A[i][j]), None)
        if i is None:
            continue
        A[k], A[i] = A[i], A[k]
        for i in range(k+1, len(A)):
            a = A[i][j]/A[k][j]
            A[i] = [x-a*y for x, y in zip(A[i], A[k])]
        k += 1
    return k


def jacobi(n):
    # (x+y)(partial_x-partial_y) on homogeneous degree n-1
    T = [[(n-1-2*j if i == j else n-1-j if i == j+1 else
           -j if i == j-1 else 0) for j in range(n)] for i in range(n)]
    check(sum(x*x for row in T for x in row) <= (2*n*n)**2, 'Frobenius')
    for k in range(1, n):
        check(rank([[a*((j < k)-(i < k)) for j, a in enumerate(row)]
                    for i, row in enumerate(T)]) == 2, 'cut')
    P = [[int(i == j) for j in range(n)] for i in range(n)]
    h = []
    for k in range(2*n-1):
        check(rank(P) == max(0, n-k), 'Jordan ranks')
        h.append(P[0][0])
        P = mm(P, T)
    for k in range(1, n+1):
        check(rank([h[i:i+k] for i in range(k)]) == k, 'Lanczos')
    return h


def endpoint(d):
    # Use full 2d-th roots minus endpoints plus one zero.
    # Compressed R on endpoint inputs via independent Y powers.
    D = 2*d+1
    check(D-d > 1, 'disjoint pivots')
    # Coordinates at block 2 and blocks D-d+2..D-1 (cyclic degree 0),
    # plus degree one in block D-1. eta=1. Columns indexed by old cyclic degree.
    rows = [[int(i == d-1) for i in range(d)]]
    for b in range(D-d+2, D):
        rows.append([int(b == D-d+2+i) for i in range(d)])
    rows.append([-int(i == d-2) for i in range(d)])
    # Rows indexed by interior tests D-1, endpoint difference, 2,...,d-1
    incoming = [[(-1)**j * int(i == j) for i in range(d)] for j in range(d)]
    check(rank(rows) == d and rank(incoming) == d, 'endpoint minors')
    return 2*d


def main():
    data = dict(series=[series(m) for m in range(1, 7)],
                grid=[row(m, q) for m in range(1, 7) for q in (1, 2, 4, 10, 100)],
                extra=spectral(2, F(49, 36)),
                hankel=[jacobi(n) for n in range(2, 7)],
                cuts=[endpoint(d) for d in range(2, 7)])
    raw = (json.dumps(data, default=str, sort_keys=True, separators=(',', ':'))+'\n').encode()
    Path(__file__).with_name('FEJER_RIESZ_ISP_CERT.json').write_bytes(raw)
    print(sha256(raw).hexdigest())


if __name__ == '__main__':
    main()
