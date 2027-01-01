"""Transport specific mathematical operators and test the limits of each map."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
import json
from math import gcd
from pathlib import Path

DATA = Path(__file__).resolve().parents[2] / 'data' / 'portal'


def verify(p):
    if not p:
        raise ArithmeticError('failed transfer check')


def rank2(rows):
    pivots = {}
    for r in rows:
        while r:
            i = r.bit_length()
            if i not in pivots:
                pivots[i] = r
                break
            r ^= pivots[i]
    return len(pivots)


def semidirect():
    g = json.loads((DATA/'cayley.json').read_text())[12]
    a, b, r, S = (g[k] for k in ('a', 'b', 'r', 'S'))
    N = a*b
    verify((a, b, r) == (5, 48, 2) and pow(r, b, a) == 1)
    X, Y = S[3:6], S[6:9]

    def mul(u, v):
        return (u//b + pow(r, u % b, a)*(v//b)) % a*b + (u+v) % b

    def inv(u):
        return (-(u//b)*pow(r, (-u) % b, a)) % a*b + (-u) % b

    def rows(X, Y, both_left=False):
        return [sum(1 << mul(x, u) for x in X) |
                sum(1 << (N + (mul(y, u) if both_left else mul(u, y))) for y in Y)
                for u in range(N)]

    def swapped(rows):
        return [(sum(1 << i for i, x in enumerate(rows) if (x >> (N+j)) & 1) |
                 sum(1 << (N+i) for i, x in enumerate(rows) if (x >> j) & 1))
                for j in range(N)]

    def pairs(H, K):
        return sum((h & k).bit_count() % 2 for h in H for k in K)

    H = rows(X, Y)
    K = swapped(H)
    for A in (H, K):
        verify(all(x.bit_count() == 6 for x in A))
        verify(all(sum((h >> i) & 1 for h in A) == 3 for i in range(2*N)))
    verify(pairs(H, K) == 0)
    wrong = rows(X, Y, True)
    violations = pairs(wrong, swapped(wrong))
    verify(violations > 0)
    ranks = [rank2(H), rank2(K)]
    verify(2*N-sum(ranks) > 0)

    # Conjugation is left self-distributive but fixes the left argument on the diagonal.
    def act(x, y):
        return mul(mul(x, y), inv(x))

    sample = [0]+S
    verify(all(act(x, act(y, z)) == act(act(x, y), act(x, z)) for x, y, z in product(sample, repeat=3)))
    verify(all(act(x, x) == x for x in range(N)))
    return dict(left=X, right=Y, n=2*N, ranks=ranks, k=2*N-sum(ranks),
                both_left_odd_overlaps=violations, conjugation_triples=len(sample)**3,
                distinct_diagonal_values=N)


def differences():
    # Ordered-difference lift of B in Z/22, by a linear phase in Z/5.
    B = [0, 1, 3, 9]
    rulers = [[x+22*((j*t) % 5) for j, x in enumerate(B)] for t in range(5)]
    directed = [(x-y) % 110 for R in rulers for x in R for y in R if x != y]
    verify(len(set(directed)) == 60 and 0 not in directed)
    return dict(rows=rulers, scope=max(map(max, rulers)), directed=len(directed))


def covering():
    N, t, k, v, data = json.loads((DATA/'arrays.json').read_text())[0]
    verify((N, t, k, v) == (136, 2, 31, 9))
    blocks = [{j*v+int(data[i*k+j]) for j in range(k)} for i in range(N)]
    # Include the intra-column pairs using groups of three whole fibres and padding.
    for j in range(0, k, 3):
        B = set(range(j*v, min(j+3, k)*v))
        B.update(sorted(set(range(k*v))-B)[:k-len(B)])
        blocks.append(B)
    verify(len({tuple(sorted(B)) for B in blocks}) == len(blocks) and all(len(B) == k for B in blocks))
    counts = Counter(p for B in blocks for p in combinations(sorted(B), 2))
    verify(all(counts[p] >= 1 for p in combinations(range(k*v), 2)))
    return dict(points=k*v, k=k, t=t, blocks=len(blocks), pairs=len(counts),
                max_multiplicity=max(counts.values()))


def directions():
    # F_49 = F_7[i], i^2 = -1. Check that 2+i is primitive.
    x, y = 1, 0
    powers = []
    for _ in range(48):
        powers.append((x, y))
        x, y = (2*x-y) % 7, (x+2*y) % 7
    verify(len(set(powers)) == 48 and (x, y) == (1, 0))
    P = list(product(range(7), repeat=2))
    slopes = [[powers[i] for i in range(j, 48, 8)] for j in range(8)]
    verify(all(set(L) == {((a*z) % 7, (b*z) % 7) for z in range(1, 7)}
               for L in slopes for a, b in L))
    orbit = Counter()
    labelled = {}
    for J in combinations(range(8), 4):
        T = {p for j in J for p in slopes[j]}
        A = [sum(1 << i for i, (c, d) in enumerate(P) if ((c-a) % 7, (d-b) % 7) in T) for a, b in P]
        # Translation fixes the first point at the origin.
        verify(all((A[0] & A[i]).bit_count() == (11 if P[i] in T else 12) for i in range(1, 49)))
        mx = max((A[0] & u & v & w).bit_count() for u, v, w in combinations(A[1:], 3))
        orbit[mx] += 1
        if J in [(0, 2, 4, 6), (0, 1, 4, 5)]:
            labelled['Paley' if J[1] == 2 else 'Peisert'] = mx
    verify(orbit == {4: 28, 5: 42} and labelled == {'Paley': 5, 'Peisert': 4})
    return dict(four_point_max=orbit, named=labelled)


def smith():
    count = 0
    for m in range(-4, 5):
        if not m:
            continue
        a, b, c, d = 1, 0, 0, 1
        for n in range(1, 33):
            a, b, c, d = m*a+b, a, m*c+d, c
            M = a-1, b, c, d-1
            g = gcd(*M)
            det = abs((a-1)*(d-1)-b*c)
            verify(g and det and g == gcd(b, d-1) and det % (g*g) == 0)
            if (m, n) == (1, 24):
                example = [g, det//g]
            for p in (2, 3, 5, 7, 11):
                nullity = 2 if all(x % p == 0 for x in M) else int(det % p == 0)
                verify(nullity == int(g % p == 0)+int((det//g) % p == 0))
                count += 1
    verify(example == [144, 720])
    return dict(example=example, modular_tests=count)


def flatten():
    basis = [(i, j) for i in range(3) for j in range(i, 3)]

    def entry(E, a, b):
        return int(E == (min(a, b), max(a, b)))

    F = [[sum(entry(E, i, k)*entry(G, k, j) for k in range(3))
          for E, G in product(basis, repeat=2)] for i, j in product(range(3), repeat=2)]
    # Put the output entry 11 and the input pair (E22,E22) at the upper left.
    for row in F:
        row[0], row[21] = row[21], row[0]
    verify(F[0][0] == 0)

    def dot(x, y):
        return sum(a*b for a, b in zip(x, y))

    def gram_sq(A):
        return sum(dot(x, y)**2 for x in A for y in A)

    r, c, C = F[0][1:], [row[0] for row in F[1:]], [row[1:] for row in F[1:]]
    terms = [dot(r, r)**2, dot(c, c)**2, gram_sq(C),
             2*sum(dot(x, c)**2 for x in zip(*C)), 2*sum(dot(x, r)**2 for x in C)]
    verify(sum(terms) == gram_sq(F))
    ratio = Fraction(sum(dot(x, x) for x in F)**2, sum(terms))
    rank = rank2([sum((x % 2) << j for j, x in enumerate(row)) for row in F])
    verify(rank == 9)
    return dict(purity_terms=terms, inverse_purity=str(ratio), binary_rank=rank)



def circulant_distance(A, B):
    # At round m, every support of size at most 2m splits into two enumerated parts.
    n = 26
    H = [sum(1 << ((s+t) % n) for s in A) | sum(1 << (n+(s+t) % n) for s in B)
         for t in range(n)]
    verify(not any((x & y).bit_count() % 2 for x in H for y in H))
    cols = [sum(((h >> j)&1) << i for i,h in enumerate(H)) for j in range(2*n)]
    rank = rank2(H)
    parts = defaultdict(list)
    for size in range(5):
        best = 2*size+1
        wit = None
        for J in combinations(range(2*n),size):
            x, s = 0, 0
            for j in J:
                x |= 1<<j
                s ^= cols[j]
            for y in parts[s]:
                v = x ^ y
                if v.bit_count() < best and rank2(H+[v]) > rank:
                    best, wit = v.bit_count(), [j for j in range(2*n) if v>>j & 1]
            parts[s].append(x)
        if wit:
            verify(best >= 2*size-1 and all((sum(1<<j for j in wit) & h).bit_count()%2 == 0 for h in H))
            return dict(rank=rank,k=2*n-2*rank,d=best,witness=wit)
    raise ValueError('limit')


def homometry():
    """Certify all moduli for six-set equal pair counts with unequal progression flags."""
    def progression(S, n):
        P = set(S)
        return any(x != z and (2*y-x-z) % n == 0 for x, z in combinations(S, 2) for y in P)

    def profile(S, n):
        multiplicities = [0]*n
        for x, y in combinations(S, 2):
            multiplicities[(x-y) % n] += 1
            multiplicities[(y-x) % n] += 1
        return bytes(multiplicities)

    def rows(S, n):
        return [sum(1 << ((s+t) % n) for s in S) for t in range(n)]

    finite = {}
    for n in range(6, 26):
        first = {}
        for subset in combinations(range(1, n), 5):
            S = (0,)+subset
            key = profile(S, n)
            flag = progression(S, n)
            if key in first and first[key][0] != flag:
                finite[n] = [S, first[key][1]]
                break
            first[key] = (flag, S)
    verify(sorted(finite) == [16, 18, 19, 20, 21, 23, 24])
    A, B = [0, 1, 2, 6, 10, 13], [0, 2, 8, 9, 12, 13]
    verify(Counter(x-y for x in A for y in A) == Counter(x-y for x in B for y in B))
    deviation = {abs(x+z-2*y) for x, z in combinations(B, 2) for y in B if x != y != z}
    verify(0 not in deviation and max(deviation) < 26 and A[:3] == [0, 1, 2])
    # Equal difference counts give two identical circulant Gram matrices.
    # Concatenation cancels them in characteristic two.
    n = 26
    H = [x | (y << n) for x, y in zip(rows(A, n), rows(B, n))]
    verify(not any((x & y).bit_count() % 2 for x in H for y in H))
    same, mixed = circulant_distance(A,A), circulant_distance(A,B)
    verify(same['rank']==mixed['rank']==rank2(H)==24 and (same['d'],mixed['d'])==(2,8))
    return dict(repeated_check=same, mixed_check=mixed, mixed=finite, maximum_nonzero_defect=max(deviation),
                same_check_n=2*n, same_check_k=2*n-2*rank2(H))


if __name__ == '__main__':
    print(json.dumps({f.__name__: f() for f in
                      (semidirect, differences, covering, directions, smith, flatten, homometry)}, indent=1))
