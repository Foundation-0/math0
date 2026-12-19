"""Exact finite checks for the complete-period GCD covariance."""
from fractions import Fraction as Q
from functools import cache
from math import factorial, gcd, prod
from pathlib import Path
import json


def check(ok, *context):
    if not ok:
        raise ArithmeticError(context)


# Direct branch. Neither elimination routine uses the divisor formulas.
def bareiss(matrix):
    a = [list(map(Q, row)) for row in matrix]
    sign, previous = 1, Q(1)
    for j in range(len(a) - 1):
        pivot = next((i for i in range(j, len(a)) if a[i][j]), None)
        if pivot is None:
            return Q(0)
        if pivot != j:
            a[j], a[pivot] = a[pivot], a[j]
            sign = -sign
        for i in range(j + 1, len(a)):
            for k in range(j + 1, len(a)):
                a[i][k] = (a[j][j]*a[i][k] - a[i][j]*a[j][k])/previous
        previous = a[j][j]
    return sign*a[-1][-1]


def gauss_jordan(matrix):
    n = len(matrix)
    rows = [list(map(Q, row)) + [Q(i == j) for j in range(n)]
            for i, row in enumerate(matrix)]
    rank = 0
    for j in range(n):
        for k in range(rank, n):
            if rows[k][j]:
                rows[k], rows[rank] = rows[rank], rows[k]
                scale = rows[rank][j]
                base = rows[rank] = [v/scale for v in rows[rank]]
                for i in range(n):
                    if i != rank and (c := rows[i][j]):
                        rows[i] = [v-c*w for v, w in zip(rows[i], base)]
                rank += 1
                break
    return rank, [row[n:] for row in rows] if rank == n else None


# Arithmetic branch. Trial division for mu, separate prime sieve for products.
@cache
def mu(n):
    sign, p = 1, 2
    while p*p <= n:
        if n % p == 0:
            n //= p
            if n % p == 0:
                return 0
            sign = -sign
        p += 1
    return -sign if n > 1 else sign


@cache
def jordan(n, s=2):
    return sum(mu(n//e)*e**s for e in range(1, n+1) if n % e == 0)


def arithmetic(limit):
    factors = [[] for _ in range(limit+1)]
    for p in range(2, limit+1):
        if not factors[p]:
            for d in range(p, limit+1, p):
                factors[d].append(p)
    for d in range(1, limit+1):
        for s in ((1, 2, 3) if d <= 20 else (2,)):
            value = jordan(d, s)
            check(value == d**s * prod(1-Q(1, p**s) for p in factors[d]),
                  'Euler factors', d, s)
            check(value > 0 and (s != 2 or (value == 1 if d == 1 else value >= 3)),
                  'Jordan positivity', d, s)
        check(2*jordan(d) > d*d, 'telescoping bound', d)


def transpose(a):
    return list(map(list, zip(*a)))


def multiply(a, b):
    cols = transpose(b)
    return [[sum(x*y for x, y in zip(row, col, strict=True))
             for col in cols] for row in a]


def form(a, x):
    return sum(t*u*v for row, u in zip(a, x) for t, v in zip(row, x))


def wall(n, g, det):
    indices = range(2, n+1)
    rank, inv = gauss_jordan(g)
    t = sum(map(sum, inv))
    check(rank == n-1 and t == sum(Q(mu(d)**2, jordan(d)) for d in indices),
          'rank-one slope', n)
    critical = 1 + 1/t
    direction = list(map(sum, inv))
    check(critical > 2, 'c=2 survives', n)
    for c in (Q(2), Q(4), critical, critical+1):
        a = [[v+1-c for v in row] for row in g]
        delta = 1-(c-1)*t
        check(bareiss(a) == det*delta and form(a, direction) == t*delta,
              'rank-one determinant and witness', n, c)
        if c == critical:
            check(gauss_jordan(a)[0] == n-2, 'wall rank', n)
    return critical


def minimum(n, r):
    return 1/(12*r*r*sum(Q(mu(k)**2, jordan(k*r)) for k in range(1, n//r+1)))


def block(n):
    I = range(2, n+1)
    full = [[Q(gcd(i, j)**2-1, 12*i*j) for j in range(1, n+1)]
            for i in range(1, n+1)]
    check(not any(full[0]) and not any(row[0] for row in full)
          and gauss_jordan(full) == (n-1, None), 'full nullspace', n)
    K = [row[1:] for row in full[1:]]
    G = [[gcd(i, j)**2-1 for j in I] for i in I]
    L = [[int(i % d == 0) for d in I] for i in I]
    M = [[mu(d//i) if d % i == 0 else 0 for i in I] for d in I]
    eye = [[int(i == j) for j in I] for i in I]
    check(all(L[i-2][d-2] == int(i == d) for i in I for d in I if d >= i)
          and multiply(L, M) == multiply(M, L) == eye, 'incidence inverse', n)
    for s in (1, 2, 3):
        gram = multiply([[v*jordan(d, s) for d, v in zip(I, row)] for row in L],
                        transpose(L))
        check(gram == [[gcd(i, j)**s-1 for j in I] for i in I], 'Gram', n, s)
        if s == 2:
            check(K == [[Q(v, 12*i*j) for j, v in zip(I, row)]
                        for i, row in zip(I, gram)], 'scaled Gram', n)
    dg, dk = bareiss(G), bareiss(K)
    check(dg == prod(jordan(d) for d in I) and
          dk == Q(dg, 12**(n-1)*factorial(n)**2) > 0, 'determinants', n)
    rank, inv = gauss_jordan(K)
    MS = [[v*i for i, v in zip(I, row)] for row in M]
    factored = multiply(transpose(MS), [[Q(12*v, jordan(d)) for v in row]
                                        for d, row in zip(I, MS)])
    explicit = [[12*a*b*sum(Q(mu(m//a)*mu(m//b), jordan(m))
                             for m in I if m % a == m % b == 0)
                 for b in I] for a in I]
    check(rank == n-1 and inv == factored == explicit and multiply(K, inv) == eye,
          'precision', n)
    minima = {r: minimum(n, r) for r in I}
    vectors = [list(map(Q, row)) for row in eye]
    vectors.extend([[Q(mu(i)) for i in I], [Q((-1)**i*(i+2), i+1) for i in I]])
    for r, m in minima.items():
        x = [m*v for v in inv[r-2]]
        check(x[r-2] == 1 and form(K, x) == m and m > Q(1, 48), 'attainment', n, r)
        vectors.append(x)
    for x in vectors:
        q = form(K, x)
        sos = sum(jordan(d)*sum(x[i-2]/i for i in range(d, n+1, d))**2
                  for d in I)/12
        check(q == sos and all(q >= x[r-2]**2*m for r, m in minima.items()),
              'quadratic', n, x)
    record = dict(det_G=int(dg), det_K=dk, full_rank=n-1, minima=minima)
    if n <= 12:
        record['critical_c'] = wall(n, G, dg)
    return record


def limits(limit):
    records = {}
    for r in (2, 3, 4, 6, 11, 12, 17, 30):
        t = Q(0)
        prev = None
        for n in range(r, limit+1):
            k = n//r
            if n % r == 0:
                t += Q(mu(k)**2, jordan(n))
            m = 1/(12*r*r*t)
            if prev is not None:
                check(m <= prev and (m < prev) == (n % r == 0 and mu(k) != 0),
                      'monotonicity', n, r)
            prev = m
        lower = 1/(12*r*r*(t+Q(2, r*r*k)))
        check(Q(1, 48) < lower < m == minimum(limit, r), 'tail', r)
        records[r] = dict(lower=lower, upper=m)
    return records


def spectral():
    # Signed squarefree divisors multiplied by 2, with all other entries zero.
    support = [2]
    upper = Q(1, 12)
    records = {}
    for p in (3, 5, 7, 11, 13, 17):
        support += [p*i for i in support]
        upper *= 1-Q(1, p)
        rayleigh = sum(Q(mu(i//2)*mu(j//2)*(gcd(i, j)**2-1), 12*i*j)
                       for i in support for j in support)/len(support)
        check(0 < rayleigh < upper, 'spectral tensor', p)
        records[max(support)] = dict(rayleigh=rayleigh, upper=upper)
    return records


def main():
    limit = 4096
    arithmetic(limit)
    records = {n: block(n) for n in range(2, 21)}
    cert = dict(blocks=records, powers=[1, 2, 3], jordan2_limit=limit,
                limit_intervals=limits(limit), spectral_trials=spectral(), all_checks_passed=True)
    path = Path(__file__).with_name('GCD_COVARIANCE_CHOLESKY_CERT.json')
    path.write_text(json.dumps(cert, default=str, sort_keys=True, indent=2)+'\n',
                    encoding='utf-8')
    print('all_checks_passed: true')


if __name__ == '__main__':
    main()
