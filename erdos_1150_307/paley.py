"""Hadamard examples, autocorrelations and exact Bernstein enclosures."""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations
import json
from math import comb, factorial, isqrt


def require(ok, label):
    if not ok:
        raise AssertionError(label)


def paley(p):
    squares = {k*k % p for k in range(1, p)}
    e = 1 if p % 4 == 1 else -1
    core = [[0 if i == j else 1 if (i-j) % p in squares else -1
             for j in range(p)] for i in range(p)]
    C = [[0] + [1]*p] + [[e] + row for row in core]
    for i, a in enumerate(C):
        for j, b in enumerate(C):
            require(sum(x*y for x, y in zip(a, b)) == p*(i == j), 'conference')
    U = [[x + (i == j) for j, x in enumerate(row)] for i, row in enumerate(C)]
    if e < 0:
        return U
    V = [[x - (i == j) for j, x in enumerate(row)] for i, row in enumerate(C)]
    return [a+b for a, b in zip(U, V)] + [b+[-x for x in a] for a, b in zip(U, V)]


def williamson(k):
    strings = {5: ('+----', '+----', '+-++-', '++--+'),
               7: ('+------', '+--++--', '+-+--+-', '++----+')}[k]
    words = [[1 if c == '+' else -1 for c in w] for w in strings]
    require(all(w[1:] == w[:0:-1] for w in words), 'symmetry')
    for j in range(k):
        require(sum(sum(a*b for a, b in zip(w, w[j:]+w[:j]))
                    for w in words) == 4*k*(j == 0), 'periodic cancellation')
    layout = [(1, 2, 3, 4), (-2, 1, -4, 3), (-3, 4, 1, -2), (-4, -3, 2, 1)]
    return [[(1 if z > 0 else -1)*words[abs(z)-1][(j-i) % k]
             for z in blocks for j in range(k)] for blocks in layout for i in range(k)]


def double(H):
    return [a+a for a in H] + [a+[-x for x in a] for a in H]


def peak_bin(C):
    """Round 4096 max |P|^2/N to nearest by Bernstein subdivision."""
    n = len(C)
    d = n-1
    den = factorial(d)
    # Coefficients of (1+t)^d |P|^2 for cos(theta)=(t-1)/(t+1).
    homogeneous = [n*comb(d, j) for j in range(n)]
    for k in range(1, n):
        for j in range(k+1):
            term = 2*C[k]*(-1)**(k-j)*comb(2*k, 2*j)
            for z in range(d-k+1):
                homogeneous[j+z] += term*comb(d-k, z)
    root = [a*(den//comb(d, j)) for j, a in enumerate(homogeneous)]
    lower = 0
    stack = [(root, 0)]
    while stack:
        b, depth = stack.pop()
        require(depth < 80, 'unresolved Bernstein interval')
        scale = n*(den << (depth*d))
        lower = max(lower, (8192*max(b[0], b[-1])+scale)//(2*scale))
        if 8192*max(b) < (2*lower+1)*scale:
            continue
        left, right = [], []
        while b:
            left.append(b[0] << (len(b)-1))
            right.append(b[-1] << (len(b)-1))
            b = [x+y for x, y in zip(b, b[1:])]
        children = [left, right[::-1]]
        stack.extend((child, depth+1) for child in sorted(children, key=max))
    return lower


def mean_bound(n, E, sixth, peak):
    m = Q(n*n+2*E, n*n)
    t = Q(sixth, n**3)
    v = Q(1+isqrt(128*(2*peak+1)), 1024)
    u2 = (v*v*m-t)/(v*v-m)
    u = Q(max(1, isqrt(int(1024**2*u2))), 1024)
    require(0 < u < v, 'interpolation')
    gamma = (v+2*u)/(2*u**3*v*(u+v)**2)
    value = 1/u - (m-u*u)/(2*u**3) + gamma*(t-2*u*u*m+u**4)
    return (10000*value).numerator//(10000*value).denominator


def describe(H):
    n = len(H)
    require(all(len(r) == n and set(r) <= {-1, 1} for r in H), 'signs')
    bits = [sum((x < 0) << j for j, x in enumerate(r)) for r in H]
    require(all((a^b).bit_count()*2 == n for a, b in combinations(bits, 2)), 'gram')
    hist, blocks = Counter(), set()
    for i, j, k, l in combinations(range(n), 4):
        size = abs(n-2*(bits[i]^bits[j]^bits[k]^bits[l]).bit_count())
        hist[size] += 1
        if n == 20 and size == 12:
            blocks.add((1 << i)+(1 << j)+(1 << k)+(1 << l))
    result = {'order': n, 'quad': dict(hist),
              'sha256': sha256(bytes(int(x < 0) for r in H for x in r)).hexdigest()}
    if n == 20:
        result['closure'] = sum((a^b) in blocks for a, b in combinations(blocks, 2))
    rows = []
    for a in bits:
        C = [n-s-2*((a^(a >> s)) & ((1 << (n-s))-1)).bit_count() for s in range(n)]
        E = sum(x*x for x in C[1:])
        sixth = n**3 + 6*n*E + 6*sum(C[j]*C[k]*C[j+k]
                                      for j in range(1, n) for k in range(1, n-j))
        peak = peak_bin(C)
        bound = mean_bound(n, E, sixth, peak)
        require(0 < bound <= 10000 and 8192*(n*n+2*E) <= (2*peak+1)*n*n, 'moments')
        rows.append([E, sixth, peak, bound])
    result['rows'] = rows
    return result


def solve():
    S = [[1]]
    for _ in range(5):
        S = double(S)
    examples = {'P19': paley(19), 'W5': williamson(5),
                'P23': paley(23), 'D11': double(paley(11)),
                'P13': paley(13), 'W7': williamson(7),
                'P31': paley(31), 'S32': S}
    return {key: describe(H) for key, H in examples.items()}


if __name__ == '__main__':
    print(json.dumps(solve(), sort_keys=True))
