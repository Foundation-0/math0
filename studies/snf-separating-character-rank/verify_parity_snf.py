#!/usr/bin/env python3
"""Exact finite character synthesis, independent of external algebra libraries.

Run without arguments to check the committed certificate. Use --emit to
regenerate CERT.json and SHA256SUMS. Python 3.10 or later.
"""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import product
import json
from math import gcd, lcm, prod
from pathlib import Path
import sys


class Failure(ValueError):
    pass


def check(test, reason):
    if not test:
        raise Failure(reason)


# Integer presentation path. Matrices act on columns.
def diagonal(values):
    return [[v if i == j else 0 for j in range(len(values))]
            for i, v in enumerate(values)]


def times(left, right):
    cols = list(zip(*right, strict=True))
    return [[sum(x*y for x, y in zip(row, col, strict=True)) for col in cols]
            for row in left]


def smith(matrix):
    """Return the nonzero diagonal, U and V with U M V = S.

    Small-instance Euclidean reduction. Every swap, addition and sign
    change acts on the unimodular multipliers as well.
    """
    a = [list(row) for row in matrix]
    rows, cols = len(a), len(a[0])
    u, v = diagonal([1]*rows), diagonal([1]*cols)
    factors = []
    for k in range(min(rows, cols)):
        pos = min(((abs(a[i][j]), i, j) for i in range(k, rows)
                   for j in range(k, cols) if a[i][j]), default=None)
        if pos is None:
            break
        _, i, j = pos
        for mat in (a, u):
            mat[k], mat[i] = mat[i], mat[k]
        for mat in (a, v):
            for row in mat:
                row[k], row[j] = row[j], row[k]
        while True:
            i = next((i for i in range(k+1, rows) if a[i][k]), None)
            if i is not None:
                q, rem = divmod(a[i][k], a[k][k])
                for mat in (a, u):
                    mat[i] = [x-q*y for x, y in zip(mat[i], mat[k], strict=True)]
                    if rem:
                        mat[i], mat[k] = mat[k], mat[i]
                continue
            j = next((j for j in range(k+1, cols) if a[k][j]), None)
            if j is not None:
                q, rem = divmod(a[k][j], a[k][k])
                for mat in (a, v):
                    for row in mat:
                        row[j] -= q*row[k]
                        if rem:
                            row[k], row[j] = row[j], row[k]
                continue
            bad = next((i for i in range(k+1, rows)
                        if any(x % a[k][k] for x in a[i][k+1:])), None)
            if bad is None:
                break
            for mat in (a, u):
                mat[k] = [x+y for x, y in zip(mat[k], mat[bad], strict=True)]
        if a[k][k] < 0:
            for mat in (a, u):
                mat[k] = [-x for x in mat[k]]
        factors.append(a[k][k])
    check(all(y % x == 0 for x, y in zip(factors, factors[1:])), 'divisibility')
    check(all(x == (factors[i] if i == j and i < len(factors) else 0)
              for i, row in enumerate(a) for j, x in enumerate(row)), 'diagonal')
    check(times(times(u, matrix), v) == a, 'Smith identity')
    return factors, u, v


def preimage(f, moduli):
    """Basis for all integral x with F x in diag(moduli) Z^s."""
    s = len(moduli)
    mat = [list(row) + aux for row, aux in zip(f, diagonal([-b for b in moduli]),
                                                strict=True)]
    factors, _, v = smith(mat)
    check(len(factors) == s, 'presentation rank')
    return [row[s:] for row in v[:len(f[0])]]


def presentation(a, b, f, n, d, r, family=None):
    """Return width, sharp channel orders, and a width-optimal bank or collision."""
    check(a and b and len(f) == len(b) and all(len(row) == len(a) for row in f),
          'shape')
    check(all(type(x) is int and x > 0 for x in (*a, *b, n, d, r)) and n >= 2,
          'positive orders')
    check(all(type(x) is int and x*ai % bj == 0
              for bj, row in zip(b, f) for ai, x in zip(a, row)), 'homomorphism')
    target = [gcd(x, d) for x in a]
    if family is not None:
        check(family and all(len(row) == len(a) and
              all(type(c) is int and c*x % d == 0 for c, x in zip(row, a))
              for row in family), 'target family')
        target = [d]*len(family)
    base = [gcd(y, n) for y in b]
    layers = {}

    def layer(t):
        if t not in layers:
            mult = diagonal([gcd(x, t) for x in a])
            p = times(mult, preimage(times(f, mult), base))
            rel = preimage(p if family is None else times(family, p), target)
            diag, u, _ = smith(rel)
            check(len(diag) == len(a), 'finite layer')
            layers[t] = p, diag, u
        return layers[t]

    p, diag, u = layer(1)
    factors = [x for x in diag if x > 1]
    result = dict(basis=p, smith=diag, coordinates=u, factors=factors)
    units, l_inv, r_inv = smith(u)
    check(max(units) == 1, 'basis inverse')
    lifts = times(p, times(r_inv, l_inv))
    result['lifts'] = [[x % ai for x, ai in zip(col, a)]
                       for e, col in zip(diag, zip(*lifts)) if e > 1]
    test = layer(r)[0] if family is None else times(family, layer(r)[0])
    obstruction = next((col for col, image in zip(zip(*layer(r)[0]), zip(*test))
                        if any(x % y for x, y in zip(image, target))), None)
    if obstruction is not None:
        result.update(width=None, orders=None,
                      collision=tuple(x % ai for x, ai in zip(obstruction, a)))
    else:
        orders = []
        for i in range(1, len(factors)+1):
            t = 1
            while layer(t)[1][-i] > 1:
                t *= layer(t)[1][-i]
                check(r % t == 0, 'layer overshoot')
            orders.append(t)
        bank = []
        if orders:
            pivots, left, right = smith(p)
            rel = diagonal(diag)
            exponent = diag[-1]
            # Fill the smallest slots first. The residual character group
            # has relations given by diag plus the rows selected so far.
            for i in range(len(orders), 0, -1):
                t = orders[i-1]
                # Coordinates of the t-layer generators in D.
                columns = times(left, layer(t)[0])
                check(all(x % s == 0 for row, s in zip(columns, pivots)
                          for x in row), 'nonintegral basis change')
                change = times(right, [[x//s for x in row]
                                       for row, s in zip(columns, pivots)])
                g = times(u, change)
                # All characters of D vanishing on that layer.
                pairing = [[x*(exponent//e) for x, e in zip(col, diag)]
                           for col in zip(*g)]
                allowed = preimage(pairing, [exponent]*len(g))
                residual, transform, _ = smith(rel)
                check(sum(v > 1 for v in residual) == i, 'residual width')
                _, _, v = smith(times(transform[-i:], allowed))
                y = [row[0] % e for row, e in zip(times(allowed, v), diag)]
                for row, c in zip(rel, y):
                    row.append(c)
                check(all(c*t % e == 0 for c, e in zip(y, diag)), 'row order')
                w = times([[c*t//e for c, e in zip(y, diag)]], u)[0]
                # Solve x P = w mod t using left P right = diag(pivots).
                z = []
                for c, s in zip(times([w], right)[0], pivots, strict=True):
                    h = gcd(s, t)
                    check(c % h == 0, 'extension')
                    z.append((c//h)*pow(s//h, -1, t//h) % (t//h))
                x = [c % t for c in times([z], left)[0]]
                check(all((v-c) % t == 0 for v, c in zip(times([x], p)[0], w)),
                      'restriction')
                bank.append([c*(r//t) for c in x])
            check(max(smith(rel)[0]) == 1, 'generation')
        result.update(width=len(bank), orders=orders, bank=bank[::-1])
    result['layers'] = {str(t): v[1] for t, v in sorted(layers.items())}
    return result


# Independent dual path. Explicit characters, addition tables and span search.
# No lattice routines, invariant factors, kernel tests or predicted stopping rule.
def phases(group, modulus):
    return list(product(*[[j for j in range(modulus) if j*size % modulus == 0]
                          for size in group]))


@lru_cache(maxsize=24)
def tables(a, n, d, r):
    period = lcm(n, d, r)
    vectors = phases(a, period)
    index = {v: i for i, v in enumerate(vectors)}
    plus = [[index[tuple((x+y) % period for x, y in zip(v, w))]
             for w in vectors] for v in vectors]

    def allowed(k):
        return [i for i, v in enumerate(vectors) if all(k*j % period == 0 for j in v)]

    cycles = {}
    for i in allowed(r):
        seq = [0]
        while plus[i][seq[-1]]:
            seq.append(plus[i][seq[-1]])
        cycles[i] = seq
    return period, index, plus, frozenset(allowed(d)), cycles


def synthesize(a, b, f, n, d, r, family=None):
    period, index, plus, targets, cycles = tables(a, n, d, r)
    if family is not None:
        targets = frozenset(index[tuple(sum(u*x for u, x in zip(coeff, col)) *
                                        (period//d) % period for col in zip(*family))]
                            for coeff in product(range(d), repeat=len(family)))
    pulls = frozenset(index[tuple(sum(c*x for c, x in zip(upper, col)) *
                                  (period//n) % period for col in zip(*f))]
                      for upper in phases(b, n))
    # Rows in the same pullback coset are interchangeable. Keep the
    # cheapest representative, including when extension raises its order.
    unseen = set(cycles).difference(pulls)
    rows = []
    for i in sorted(cycles, key=lambda t: (len(cycles[t]), t)):
        if i in unseen:
            rows.append(i)
            unseen.difference_update(plus[i][p] for p in pulls)

    def adjoin(span, i):
        return frozenset(plus[j][p] for j in cycles[i] for p in span)

    # Exhaust every strictly growing chain modulo identical states at
    # the same depth. Any extension of a winning span only increases cost.
    frontier = {pulls: 1}
    width = cost = joint = None
    depth = states = 0
    while frontier:
        nxt = {}
        for span, price in frontier.items():
            states += 1
            if targets <= span:
                if width is None:
                    width = depth
                if depth == width:
                    joint = price if joint is None else min(joint, price)
                cost = price if cost is None else min(cost, price)
                continue
            for i in rows:
                if i in span:
                    continue
                new = adjoin(span, i)
                alt = price * len(cycles[i])
                if new not in nxt or alt < nxt[new]:
                    nxt[new] = alt
        frontier = nxt
        depth += 1
    check(joint == cost, 'no simultaneous optimum')

    def covers(bank):
        span = pulls
        for row in bank:
            v = tuple(c*(period//r) for c in row)
            check(v in index and index[v] in cycles, 'invalid row')
            span = adjoin(span, index[v])
        return targets <= span

    return width, cost, covers, states, len(targets), len(pulls & targets)


# Independent point path. Form actual multiples and cosets by enumeration.
@lru_cache(maxsize=64)
def points(group):
    return tuple(product(*(range(t) for t in group)))


@lru_cache(maxsize=128)
def multiples(group, t):
    return frozenset(tuple(k*t % size for k, size in zip(x, group))
                     for x in points(group))


@lru_cache(maxsize=48)
def annihilator(group, d, family):
    if family is None:
        return multiples(group, d)
    return frozenset(x for x in points(group)
                     if all(sum(c*y for c, y in zip(row, x)) % d == 0 for row in family))


@lru_cache(maxsize=48)
def classes(group, d, family):
    cosets = {}
    for x in points(group):
        if x not in cosets:
            for h in annihilator(group, d, family):
                cosets[tuple((s+y) % z for s, y, z in zip(x, h, group))] = x
    return cosets


def compare(case, answer):
    a, b, f, n, d, r = case[:6]
    family = case[6] if len(case) == 7 else None
    erased = annihilator(a, d, family)
    width, cost, covers, states, nt, direct = synthesize(*case)
    check(width == answer['width'], 'minimum width')
    if width is not None:
        check(len(answer['bank']) == width and covers(answer['bank']), 'bank coverage')
        check(prod(answer['orders']) == cost, 'minimum alphabet')
        actual = [next(t for t in range(1, r+1) if all(t*x % r == 0 for x in row))
                  for row in answer['bank']]
        check(actual == answer['orders'], 'realized orders')
    k = {x for x in points(a)
         if tuple(sum(c*v for c, v in zip(row, x)) % y
                  for row, y in zip(f, b)) in multiples(b, n)}
    if width is None:
        w = answer['collision']
        check(w in k and w in multiples(a, r) and w not in erased, 'collision')
    check(direct * prod(answer['factors']) == nt, 'restriction index')
    labels = classes(a, d, family)
    generated = {labels[(0,)*len(a)]}
    for e, col in zip(answer['factors'], answer['lifts'], strict=True):
        check(tuple(col) in k and tuple(e*v % ai for v, ai in zip(col, a)) in erased,
              'lift order')
        generated = {labels[tuple((x+j*y) % ai for x, y, ai in zip(rep, col, a))]
                     for j in range(e) for rep in generated}
    check(generated == {labels[x] for x in k}, 'lift coverage')
    for t, diag in answer['layers'].items():
        real = {labels[x] for x in k.intersection(multiples(a, int(t)))}
        check(len(real) == prod(diag), 'layer order')
        # The counts killed by each divisor determine every elementary divisor.
        for h in range(2, d):
            if d % h == 0:
                killed = sum(tuple(h*y % z for y, z in zip(x, a)) in erased
                             for x in real)
                check(killed == prod(gcd(h, e) for e in diag), 'layer torsion')
    # A subgroup is coordinate exactly when it is the product of its projections.
    mixed = prod(len(set(col)) for col in zip(*k)) != len(k)
    return mixed, states, nt, direct


def cases():
    # Each rectangular block below includes every homomorphism.
    blocks = [
        ((2,)*4, (2,)*3, [(4, 2, 2)]),
        ((3,)*3, (3,)*2, [(9, 3, 3)]),
        ((5, 5), (5, 5), [(25, 5, 5)]),
        ((4, 4), (4, 4), [(8, 4, 2), (16, 4, 4)]),
        ((4,)*3, (4,), [(4, 2, 2), (8, 4, 2), (16, 4, 4)]),
        ((8, 4), (4,), [(4, 2, 2), (8, 4, 2), (16, 8, 2)]),
        ((9, 3), (9,), [(27, 9, 3), (81, 9, 9)]),
        ((25, 5), (5,), [(125, 25, 5)]),
        ((12, 2), (6,), [(4, 2, 2), (8, 4, 2), (16, 8, 2), (24, 6, 4)]),
        ((6, 6), (6,), [(6, d, 6//d) for d in (1, 2, 3, 6)] +
         [(12, 6, 2), (12, 2, 6), (24, 4, 6), (36, 6, 6)]),
        ((12, 6), (6,), [(12, 3, 4), (24, 6, 4), (24, 12, 2), (24, 6, 6)]),
        ((4, 2, 3), (2, 3), [(12, 6, 2), (24, 6, 4)]),
        ((4, 4), (8,), [(4, 2, 2), (6, 4, 4), (6, 4, 3)]),
        ((2, 2, 2, 2), (1,), [(4, 2, 2)]),
        ((1,), (1,), [(2, 1, 1)]),
        ((8, 4), (4, 2), [(64, 8, 8)]),
        ((12, 6), (6,), [(144, 12, 12)]),
        ((6, 6), (12,), [(6, 3, 2)]),
    ]
    for a, b, specs in blocks:
        for f in product(*(phases(a, size) for size in b)):
            for n, d, r in specs:
                yield 'all', (a, b, f, n, d, r)
    # Select particular families with a non-coordinate annihilator.
    for row in phases((4, 4), 4):
        for family in (((1, 1),), ((2, 2),), ((1, 2), (0, 2))):
            for r in (2, 4):
                yield 'family', ((4, 4), (4,), (row,), 8, 4, r, family)
    # Precompose the first two projections by two unitriangular shears.
    # Postcompose by an invertible 2 by 2 matrix. The kernel is a tilted line.
    for x, y, i, j, h in product(range(1, 5), range(1, 5), range(5), range(5), range(1, 5)):
        rows = ((h, h*i % 5), (j, (1+i*j) % 5))
        f = tuple((u, v, (u*x + v*y) % 5) for u, v in rows)
        yield 'shear', ((5,)*3, (5,)*2, f, 25, 5, 5)


def sweep():
    tally, hist, mixed_by_n = Counter(), {}, Counter()
    seen, tilted, examples = set(), set(), {}
    digest = sha256()
    for kind, case in cases():
        a, b, f, n, d, r = case[:6]
        ans = presentation(*case)
        mixed, states, nt, direct = compare(case, ans)
        seen.add((a, b, f))
        if mixed:
            tilted.add((a, b, f))
            mixed_by_n[n] += 1
        check(kind != 'shear' or mixed, 'lost shear')
        tag = 'blocked' if ans['width'] is None else str(ans['width'])
        hist.setdefault(n, Counter())[tag] += 1
        tally.update(cases=1, mixed=int(mixed), dual_states=states, targets=nt,
                     direct=direct, shears=int(kind == 'shear'), blocked=int(tag == 'blocked'),
                     mixed_blocked=int(mixed and tag == 'blocked'),
                     default_ratio=int(kind != 'family' and d*r == n),
                     selected_families=int(kind == 'family'))
        digest.update((json.dumps([case, ans], sort_keys=True)+'\n').encode())
        if mixed and tag not in examples:
            examples[tag] = dict(input=case, output=ans)
    check(len(tilted) >= 3000 and tally['shears'] == 1600 and tally['mixed_blocked']
          and all(n in mixed_by_n for n in (6, 12, 16, 24)), 'coverage floor')
    check({k for row in hist.values() for k in row} == set('01234') | {'blocked'},
          'width range')
    return dict(counts=dict(tally, distinct_maps=len(seen), distinct_mixed_maps=len(tilted)),
                by_n=hist, mixed_by_n=mixed_by_n, examples=examples,
                trace_sha256=digest.hexdigest())


def rational_rank(rows):
    work = [list(x) for x in rows]
    rank = 0
    for col in range(len(work[0])):
        for pos in range(rank, len(work)):
            if work[pos][col]:
                break
        else:
            continue
        work[rank], work[pos] = work[pos], work[rank]
        pivot = work[rank]
        for i in range(rank+1, len(work)):
            c = work[i][col]
            if c:
                work[i] = [pivot[col]*x-c*y for x, y in zip(work[i], pivot)]
        rank += 1
    return rank


def walsh():
    sign = [[(-1 if (i & j).bit_count() % 2 else 1) for j in range(8)]
            for i in range(8)]
    census = Counter()
    subsets = {}
    for code in range(256):
        support = [j for j in range(8) if code >> j & 1]
        span = {0}
        for j in support:
            span.update([x ^ j for x in span])
        subsets[code] = span
    spaces = sorted(set(map(frozenset, subsets.values())), key=lambda x: (len(x), sorted(x)))
    check(len(spaces) == 16, 'subspace count')
    for weights in product(range(-1, 2), repeat=8):
        values = [sum(x*y for x, y in zip(weights, row)) for row in sign]
        orbit = [tuple(values[x ^ y] for y in range(8)) for x in range(8)]
        code = sum(1 << j for j, v in enumerate(weights) if v)
        rank = rational_rank(orbit)
        check(rank == code.bit_count(), 'translation rank')
        size = len(subsets[code])
        check(len(set(orbit)) == size, 'period index')
        census[f'{rank}/{size.bit_length()-1}'] += 1
        # Restrict translations to each possible side kernel. A frequency
        # is identified by its actual sign vector on that subgroup.
        for kernel in spaces:
            distinct = {tuple(sign[i][x] for x in kernel) for i in subsets[code]}
            check(len({orbit[x] for x in kernel}) == len(distinct), 'restricted orbit')
    check(census['3/2'] and census['3/3'] and census['8/3'] == 256, 'support control')
    check(len(subsets[14]) == 4 and len(subsets[22]) == 8, 'equal support')
    check(len(set(map(tuple, [[s % 2 for s in row] for row in sign]))) == 1,
          'characteristic two')
    return dict(spectra=sum(census.values()), rank_slash_bits=census,
                restricted_tests=sum(census.values())*len(spaces),
                equal_support=[[1, 2, 3], [1, 2, 4]], reduced_sign_rank=1)


def neighbors():
    cliffs = []
    for p in (2, 3, 5):
        for image in (0, 1):
            for r in (1, p, p*p):
                case = ((p*p,), (p,), ((image,),), p*p*p, p*p, r)
                ans = presentation(*case)
                compare(case, ans)
                check(ans['width'] == (1 if r == p*p else None), 'prime threshold')
                cliffs.append(dict(p=p, image=image, cap=r, width=ans['width'],
                                   orders=ans['orders'], collision=ans.get('collision')))
    fixtures = {
        'minimal_diagonal': ((2, 2), (2,), ((1, 1),), 4, 2, 2),
        'mixed_heights': ((4, 2), (2,), ((1, 0),), 16, 4, 4),
        'tilted_summand': ((4, 2), (4,), ((1, 2),), 8, 4, 2),
        'buried_line': ((4, 4), (4, 2), ((1, 3), (1, 0)), 8, 4, 2),
        'minimal_mixed': ((2, 2, 3), (2,), ((1, 1, 0),), 36, 6, 6),
        'mixed_primes': ((6, 6), (6,), ((1, 1),), 36, 6, 6),
        'hidden_three': ((12, 6), (6,), ((1, 1),), 24, 6, 4),
        'successive_lifts': ((8, 4), (4, 2), ((1, 2), (0, 1)), 64, 8, 8),
        'equal_size_cyclic': ((4,), (1,), ((0,),), 16, 4, 4),
        'equal_size_plane': ((2, 2), (1,), ((0, 0),), 16, 4, 4),
        'partial_targets': ((4, 4), (4,), ((1, 1),), 8, 4, 2, ((2, 0),)),
    }
    witnesses = {}
    for name, case in fixtures.items():
        ans = presentation(*case)
        compare(case, ans)
        witnesses[name] = dict(input=case, output=ans)
    case = fixtures['minimal_mixed']
    _, _, covers, _, _, _ = synthesize(*case)
    check(covers([(3, 0, 2)]) and
          all(not covers([row]) for row in phases(case[0], 6)
              if sum(x != 0 for x in row) == 1), 'coordinate cost')
    jets = []
    for a, b, expected in ((2, 1, [1, 4]), (4, 0, [4, 4]), (4, 2, [2, 8])):
        mat = [[a, 0], [b, a]]
        diag = smith(mat)[0]
        # Solve T x = (1,1) by clearing the two rational coordinates.
        den = lcm(a, a*a//gcd(a-b, a*a))
        check(diag == expected and den == diag[-1], 'jet denominator')
        cap = diag[-1]
        case = (tuple(diag), (1,), ((0, 0),), cap*cap, cap, cap)
        ans = presentation(*case)
        compare(case, ans)
        jets.append(dict(matrix=mat, smith=diag, denominator=den, width=ans['width']))
    check([v['width'] for v in jets] == [1, 2, 2], 'jet width')
    return dict(thresholds=cliffs, witnesses=witnesses, jets=jets)


def mutations():
    killed = {}

    def reject(name, reason, fn, *args):
        try:
            fn(*args)
        except Failure as err:
            check(str(err) == reason, ('wrong rejection', name, err))
            killed[name] = reason
            return
        raise Failure(('surviving mutation', name))

    def mutant(name, reason, case, **fields):
        clean = presentation(*case)
        compare(case, clean)
        reject(name, reason, compare, case, dict(clean, **fields))

    diagonal_case = ((2, 2), (2,), ((1, 1),), 4, 2, 2)
    repeated = ((2, 2), (2, 2), ((1, 1), (1, 1)), 4, 2, 2)
    erased = presentation((2, 2), (2, 2), ((1, 0), (1, 1)), 4, 2, 2)
    reject('drop_cross_term', 'minimum width', compare, repeated, erased)
    blocked = ((4,), (2,), ((0,),), 8, 4, 2)
    reject('wrong_torsion', 'minimum width', compare, blocked,
           presentation(*blocked[:4], 2, 2))
    mutant('coordinate_hull', 'minimum width', diagonal_case, width=2)
    mutant('coordinate_axes_only', 'minimum width', diagonal_case, width=0)
    # K = 0 lies strictly inside 2A, so reversing the inclusion rejects it.
    identity = ((4,), (4,), ((1,),), 4, 2, 2)
    rev = multiples((4,), 2) <= {(0,)}
    mutant('reverse_inclusion', 'minimum width', identity, width=0 if rev else None)
    mutant('off_by_one', 'minimum width', identity, width=1)
    crt = ((6, 6), (6,), ((1, 1),), 36, 6, 6)
    mutant('add_primary_widths', 'minimum width', crt, width=2)
    mutant('observed_row', 'bank coverage', diagonal_case, bank=[[1, 1]])
    plane = ((2, 2), (1,), ((0, 0),), 4, 2, 2)
    mutant('repeat_bit', 'bank coverage', plane, bank=[[1, 0], [1, 0]])
    mutant('fake_collision', 'collision', blocked, collision=(0,))
    height = ((4,), (2,), ((1,),), 16, 4, 4)
    mutant('ignore_height', 'minimum alphabet', height, orders=[2])
    mutant('order_only', 'layer torsion', ((2, 2), (1,), ((0, 0),), 16, 4, 4),
           layers={'1': [1, 4]})
    reject('invalid_map', 'homomorphism', presentation, (2,), (4,), ((1,),), 4, 2, 2)
    reject('boolean_order', 'positive orders', presentation, *diagonal_case[:-1], True)
    mutant('lost_lift', 'lift coverage', diagonal_case, lifts=[[0, 0]])
    check(len(killed) == 15, 'control census')
    return killed


def main():
    check(sys.argv[1:] in ([], ['--emit']), 'use no arguments or --emit')
    results = dict(schema='separating-characters-v1', sweep=sweep(), walsh=walsh(),
                   neighbors=neighbors(), rejected=mutations(), verdict='PASS')
    data = (json.dumps(results, sort_keys=True, indent=2) + '\n').encode()
    script = Path(__file__).resolve()
    cert = script.with_name('CERT.json')
    manifest = script.with_name('SHA256SUMS')
    digest = sha256(data).hexdigest()
    sums = (f'{sha256(script.read_bytes()).hexdigest()}  {script.name}\n'
            f'{digest}  {cert.name}\n').encode()
    if sys.argv[1:]:
        cert.write_bytes(data)
        manifest.write_bytes(sums)
    else:
        check(cert.read_bytes() == data, 'certificate drift')
        check(manifest.read_bytes() == sums, 'manifest drift')
    print('PASS', digest)


if __name__ == '__main__':
    main()
