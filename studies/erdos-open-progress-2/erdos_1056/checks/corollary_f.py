"""Exact check of Corollary F on all 3-block length patterns (L1,L2,L3) in {1..LMAX}^3.
Q_t(x) = prod_{c=s_{t-1}+1}^{s_t} (x+c) - 1. Primes p with a common root mod p of Q1,Q2,Q3 must divide
D = gcd of the nonzero pairwise resultants (monic integer polynomials). Brute force over primes
p < BOUND confirms every observed exceptional prime divides D. Integers/Fractions only."""
from fractions import Fraction
from itertools import product
from math import isqrt
import sys
BOUND = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
LMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 3

def polymul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r
def block_poly(lo, hi):  # coefficients low->high of prod_{c=lo}^{hi}(x+c) - 1
    r = [1]
    for c in range(lo, hi + 1):
        r = polymul(r, [c, 1])
    r[0] -= 1
    return r
def det(m):
    m = [[Fraction(x) for x in row] for row in m]; n = len(m); d = Fraction(1)
    for i in range(n):
        piv = next((r for r in range(i, n) if m[r][i] != 0), None)
        if piv is None: return 0
        if piv != i: m[i], m[piv] = m[piv], m[i]; d = -d
        d *= m[i][i]
        for r in range(i + 1, n):
            f = m[r][i] / m[i][i]
            for c in range(i, n): m[r][c] -= f * m[i][c]
    return int(d)
def resultant(a, b):  # Sylvester matrix, coefficients low->high
    da, db = len(a) - 1, len(b) - 1
    A, B = a[::-1], b[::-1]; n = da + db; rows = []
    for i in range(db): rows.append([0] * i + A + [0] * (n - da - 1 - i))
    for i in range(da): rows.append([0] * i + B + [0] * (n - db - 1 - i))
    return det(rows)
def gcd(a, b):
    while b: a, b = b, a % b
    return abs(a)
def primes(n):
    s = bytearray([1]) * n; s[0:2] = b'\x00\x00'
    for i in range(2, isqrt(n) + 1):
        if s[i]: s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n) if s[i]]
PR = primes(BOUND); bad = 0
for L in product(range(1, LMAX + 1), repeat=3):
    s = [0, L[0], L[0] + L[1], sum(L)]
    Q = [block_poly(s[t] + 1, s[t + 1]) for t in range(3)]
    D = 0
    for i in range(3):
        for j in range(i + 1, 3):
            D = gcd(D, resultant(Q[i], Q[j]))
    hits = []
    for p in PR:
        for x in range(p):
            if all(sum(cf * pow(x, e, p) for e, cf in enumerate(q)) % p == 0 for q in Q):
                hits.append(p); break
    ok = D != 0 and all(D % p == 0 for p in hits)
    bad += (not ok)
    print("pattern=%s D=%d exceptional_primes<%d=%s %s" % (L, D, BOUND, hits, "OK" if ok else "VIOLATION"))
print("COROLLARY_F_PATTERNS_OK=%d/%d" % (LMAX ** 3 - bad, LMAX ** 3))
