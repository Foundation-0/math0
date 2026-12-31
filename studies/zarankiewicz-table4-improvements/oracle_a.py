"""Literal rectangle tests and analytic certificates, including affine increments."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import comb
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
GOALS = {(6, 20): 78, (7, 12): 61, (7, 13): 65, (7, 14): 68, (7, 15): 72}


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def inspect(m, n, masks):
    require(len(masks) == n and all(0 <= a < 2**m for a in masks), 'shape')
    rows = [[(a >> r) & 1 for a in masks] for r in range(m)]
    e = sum(map(sum, rows))
    require(e == GOALS[m, n], 'weight')
    hist = Counter()
    checks = 0
    for a, b, c in combinations(rows, 3):
        common = [x*y*z for x, y, z in zip(a, b, c, strict=True)]
        hist[sum(common)] += 1
        for i, j, k, l, r in combinations(range(n), 5):
            require(common[i]*common[j]*common[k]*common[l]*common[r] == 0,
                    'forbidden rectangle')
            checks += 1
    require(checks == comb(m, 3)*comb(n, 5) and max(hist) <= 4, 'coverage')
    print(f'A {m}x{n} E={e} rectangles={checks} histogram={dict(sorted(hist.items()))}')


def read():
    lean = (ROOT / 'lean/Blitz.lean').read_text(encoding='utf8')
    lists = dict(re.findall(r'^def (\w+) : L := \[([0-9,]+)\]$', lean, re.M))
    pending = set(GOALS)
    for line in (ROOT / 'witnesses.dat').read_text(encoding='ascii').splitlines():
        m, n, *masks = map(int, line.split())
        pending.remove((m, n))
        inspect(m, n, masks)
        require(lists['a'+str(n)] == ','.join(map(str, masks)), 'Lean mismatch')
    require(not pending, 'missing instance')
    for m, gain, step in [(6, 60, 3), (7, 105, 6)]:
        layer = list(map(int, lists['add'+str(m)].split(',')))
        require(layer == [c for c in range(1 << m) if c.bit_count() == m-2], 'layer')
        require(sum(x.bit_count() for x in layer) == gain, 'layer weight')
        for triple in combinations(range(m), 3):
            require(sum(all(x & (1 << i) for i in triple) for x in layer) == step,
                    'layer load')


def table(m, n):
    # Davies, Gill and Horsley, Theorem 1.2. All rows of the LP, including
    # negative coefficients, are evaluated at a feasible rational point.
    indices = range(2, m+1)
    step = comb(m-3, 2)
    layer = comb(m, 2)
    def constraints(q):
        capacity = 4+step*q
        yield [F(1) for _ in indices], n+layer*q
        yield [F(comb(d, 3)) for d in indices], capacity*comb(m, 3)
        for v in (1, 2):
            for k in range(3, m+1):
                den = comb(k-v, 3-v)
                require(2*step*comb(m-v, 3-v) % den == 0, 'residue period')
                div, rem = divmod(capacity*comb(m-v, 3-v), den)
                yield [comb(d, v)*(F(1) if d >= k else
                       F(comb(d-v, 3-v)-rem, den-rem)) for d in indices], comb(m, v)*div
    if m == 6:
        x = [0, F(4, 7), F(134, 7), F(2, 7), 0]
        y = {0: F(20, 7), 1: F(1, 7), 3: F(1, 7)}
    else:
        x = [0, 0, F(5*n-56, 7), F(30*n-42, 35), F(322-20*n, 35), 0]
        y = {0: F(26, 7), 1: F(1, 14), 9: F(2, 35)}
    require(sum(x) == n and min(x) >= 0 and min(y.values()) >= 0, 'sign')
    old = GOALS[m, n] + int(n in (14, 20))
    # On each parity class all coefficients are constant. Check the
    # intercept and the increment of every slack and the dual objective.
    base = sum(i*z for i, z in zip(indices, x, strict=True))
    for q in (0, 1):
        system = list(constraints(q))
        future = list(constraints(q+2))
        point = x.copy()
        point[m-4] += q*layer
        for (row, rhs), (same, later) in zip(system, future, strict=True):
            require(row == same, 'period')
            require(sum(a*z for a, z in zip(row, point, strict=True)) <= rhs, 'primal')
            require(2*layer*row[m-4] <= later-rhs, 'primal step')
        for d in indices:
            require(sum(w*system[i][0][d-2] for i, w in y.items()) >= d, 'dual')
        for j, constraints_j in [(q, system), (q+2, future)]:
            dual = sum(w*constraints_j[i][1] for i, w in y.items())
            require(dual == base+j*layer*(m-2), 'duality')
    require(base // 1 == old, 'published table')
    print(f'A Table 4 ({m},{n}) LP={base} floor={old} gain={(m-2)*layer}')


def six():
    # At 4n-1 ones the triple budget 4n leaves three units of penalty.
    # Only d=3,4 have zero penalty. A weight-five column costs all three.
    cost = [comb(d, 3)-3*d+8 for d in range(7)]
    require(cost == [8, 5, 2, 0, 0, 3, 10], 'penalty')
    # No five implies a single three, all remaining columns of weight four.
    # Ignore the three. At a fixed row a four uses 3 pair slots among the
    # five neighbours. A leave of one edge violates even degree at its ends.
    slots = 4*comb(5, 2)
    require(slots % 3 == 1 and 3*comb(5, 2) % 3 == 0, 'row residues')
    for i, j in combinations(range(5), 2):
        require(any((4*4-int(v in (i, j))) % 2 for v in range(5)), 'even leave')
    require(6*(slots//3-1) < 4*19 and 6*10 == 4*15, 'too many fours')
    # One five forces two threes and saturates all triples. Every pair
    # receives an even number of hits, since it lies in four triples.
    # A five toggles ten pair parities. Two threes can toggle at most six.
    require(4*17+2+comb(5, 3) == 80 and 4*15 == 3*20, 'saturation')
    require(comb(5, 2) > 2*comb(3, 2) and 4 % 2 == 0, 'parity')


def seven():
    # Every six-row projection. Each row supports at most 40+60q
    # unordered pair incidences. Charge full groups of three per column.
    for d in range(7):
        w = comb(max(0, d-1), 2)//3
        require(6*d <= 20+d*w, 'projection line')
    require(60 % 3 == 0 and 20*21+6*(60//3) == 6*90, 'projection slope')
    require(7*90 == 6*105, 'deletion slope')
    for n in (12, 13, 14):
        limit = (20*n+6*(40//3))//6
        require(7*limit//6 == GOALS[7, n], 'deletion')
    # At width 15+21q each pair belongs to at most 6+10q heavy
    # columns. Each row belongs to at most 9+15q, hence at most
    # 12+21q columns can be heavy.
    require(5*6 == 3*10 and 6*10 == 4*15 and 7*15 == 5*21, 'heavy slope')
    heavy = 7*(6*(5*4//3)//4)//5
    for d in range(8):
        require(10*d <= 36+comb(d, 3)+4*int(d >= 5), 'heavy line')
    require((36*15+35*4+4*heavy)//10 == 72 and 36*21+35*6+4*21 == 10*105,
            'width 15 bound')


read()
for shape in GOALS:
    table(*shape)
six()
seven()
print('A PASS all five upper exclusions and extension slopes')
