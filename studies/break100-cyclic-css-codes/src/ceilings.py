"""Laurent identities and rank obstructions for two fixed pairings."""
import json
import runpy
from pathlib import Path
from itertools import product
from math import gcd
from functools import reduce

lifts = runpy.run_path('src/lifts.py')
sources = json.loads(Path('data/templates.json').read_bytes())
ops = json.loads(Path('data/operators.json').read_bytes())
zero = (0, 0, 0, 0)
a, b, c, d = (tuple(int(i == j) for j in range(4)) for i in range(4))


def require(test):
    if not test:
        raise ValueError('failed identity')


def add(*vectors):
    return tuple(map(sum, zip(*vectors, strict=True)))


def neg(x):
    return tuple(-j for j in x)


def parity(terms):
    result = set()
    for e in terms:
        result ^= {e}
    return result


def syndrome(rows, word):
    return [parity(add(tuple(pos), neg(v)) for i, v in row
                   for j, *pos in word if i == j) for row in rows]


def detect(rows, word, cols):
    # The dual operator occupies every copy of each chosen column.
    require(all(sum(i in cols for i, _ in row) % 2 == 0 for row in rows))
    require(sum(i in cols for i, *_ in word) % 2 == 1)


five = lifts['expressions'](sources['984-82-13'], 24)[0]
seven = lifts['expressions'](sources['210-42-11'], 10)[0]
x, z, v = (ops[key] for key in ('five_x', 'five_z', 'seven_x'))
require(len(v) == 17 and not any(syndrome(seven['Z'], v)))
detect(seven['X'], v, {2, 3})
print('Seven: 17 terms, zero syndrome, odd overlap on full columns 2 and 3')
A, B = add(a, a, b), add(a, a, b, b, neg(c))
require(len(z) == 13 and not any(syndrome(five['X'], z)))
require(len(x) == 20 and not any(syndrome(five['Z'], x)))
corr = parity(add(tuple(p), neg(q)) for i, *p in z for j, *q in x if i == j)
require(corr == parity(add(u, w) for u in (neg(A), zero, A) for w in (zero, neg(B))))
chain = [(0, *zero), (2, *zero), (9, *zero), (16, *b)]
require(syndrome(five['Z'], chain) == [set(), {zero, B}] + [set() for _ in range(9)])
detect(five['X'], chain, {1, 2, 5, 6, 10})
print('Five: 13 and 20 terms, zero syndromes, six correlation terms')
print('Four-term path: odd projection and endpoints separated by B')


def multiply(x, y):
    return parity(add(e, f) for e in x for f in y)


def last(rows, width, pivots):
    # Swap a monomial into each pivot and eliminate below it.
    mat = [[set() for _ in range(width)] for row in rows]
    for row, out in zip(rows, mat):
        for j, v in row:
            require(not out[j])
            out[j].add(tuple(v))
    require(len(pivots) + 1 == len(rows))
    for i, (r, j) in enumerate(pivots):
        require(r >= i and len(mat[r][j]) == 1)
        mat[r], mat[i] = mat[i], mat[r]
        unit = {neg(next(iter(mat[i][j])))}
        mat[i] = [multiply(unit, x) for x in mat[i]]
        for k in range(i+1, len(mat)):
            m = mat[k][j]
            mat[k] = [x ^ multiply(m, y) for x, y in zip(mat[k], mat[i])]
    return mat[-1]


fx = last(five['X'], 24, [(4,15),(4,19),(3,8),(7,12),(6,20),(9,13),(8,23),(9,3),(9,9),(10,17)])
fz = last(five['Z'], 24, [(9,9),(3,6),(9,22),(5,1),(8,14),(10,12),(10,15),(7,8),(8,16),(10,23)])
require(fx[0] == {neg(b),add(a,d)} and fx[4] == {zero,add(a,d)})
require(fx[1] == {neg(c),a} and fx[18] == {zero,add(c,neg(A))})
require(fx[22] == {zero,a,A})
require(fz[2] == {add(d,neg(b)),add(A,neg(c),d)})
require(fz[11] == {zero,add(A,neg(c))} and fz[13] == {d,A})
require(fz[19] == {neg(add(a,b)),add(d,neg(b))})
require(fz[7] == {neg(add(a,b)),add(d,neg(add(a,b))),zero})
print('Five: ten unit pivots per side, final binomials and trinomials checked')
R = add(a,neg(b),neg(b),d)
sx, sz = [last(seven[t],10,[(2,1),(3,5),(2,6)]) for t in 'XZ']
for row, r in ((sx,R),(sz,neg(R))):
    require(row[0] == {zero,r,add(r,r)})
require(sx[4] == {add(neg(R),neg(R),neg(d)),R,add(R,R),add(a,R,R)})
require(sx[8] == {add(R,neg(a)),zero,add(R,R,R,b)})
require(sz[4] == {add(neg(R),neg(R),neg(R),neg(R),neg(b)),
                  add(neg(R),neg(R),neg(R),neg(b)),neg(add(R,R)),a})
require(sz[8] == {neg(add(a,R,R,R)),neg(add(a,R,R)),neg(add(R,R)),d})


def mul9(x,y):
    # Binary polynomial arithmetic modulo v^6 + v^3 + 1.
    result = 0
    while y:
        if y & 1:
            result ^= x
        x <<= 1
        if x & 64:
            x ^= 0b1001001
        y >>= 1
    return result


def pow9(x,n):
    return reduce(mul9, [x]*n, 1)


for u in (mul9(8, pow9(3,62)), 4 ^ 8):
    require(pow9(3,63) == pow9(u,63) == 1)
    require(pow9(u,9) != 1 and pow9(u,21) != 1)
print('Seven: three unit pivots per side, both root conditions force order 63')


def small_word(p, u):
    # The only small normalised periods needing an extra score check
    # have a possible rank surplus at a cube root of unity.
    graph = lifts['evaluate'](five,u,p)
    x, z = [[tuple(j*p+(i+s)%p for j,s in row) for row in rows for i in range(p)]
            for rows in (graph['X'],graph['Z'])]
    def mask(row):
        return sum(1 << i for i in row)
    basis = {}
    def rem(v):
        while v and v.bit_length() in basis:
            v ^= basis[v.bit_length()]
        return v
    for r in x:
        v = rem(mask(r))
        if v:
            basis[v.bit_length()] = v
    col = [0]*(24*p)
    for i, r in enumerate(z):
        for q in r:
            col[q] ^= 1 << i
    def find(s, path, slots, blocked):
        if not s:
            return path if rem(path) else 0
        if s.bit_count() > 3*slots:
            return 0
        for q in z[s.bit_length()-1]:
            bit = 1 << q
            if not bit & blocked:
                blocked |= bit
                result = find(s ^ col[q], path | bit, slots-1, blocked)
                if result:
                    return result
        return 0
    for limit in range(4,13):
        for q in range(0,len(col),p):
            v = find(col[q],1 << q,limit-1,(1 << (q+1))-1)
            if v:
                require(all((mask(row)&v).bit_count()%2 == 0 for row in z))
                require(rem(v) and (2*p+4)*v.bit_count()**2 <= 16*24*p)
                return v.bit_count()
    raise ValueError((p,u))


for p in (3,6,9,12):
    # Replacing every shift by its negative preserves weight.
    sizes = [small_word(p,u) for u in product(range(1,p,3), range(0,p,3),
             range(2,p,3), range(2,p,3)) if gcd(p,*u) == 1]
    print('Period',p,'representatives up to sign',len(sizes),'largest witness',max(sizes))
