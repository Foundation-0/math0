"""Finite witnesses from first principles. No project imports. Run with python3 -I -B."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import gcd


def demand(ok, *context):
    if not ok:
        raise RuntimeError(context)


def primitive_lines(bound):
    return tuple((x, y) for x in range(bound + 1) for y in range(-bound, bound + 1)
                 if (x or y > 0) and gcd(x, y) == 1)


def volume(cols):
    if len(cols) == 2:
        (a, b), (c, d) = cols
        return a*d - b*c
    (a, b, c), (d, e, f), (g, h, i) = cols
    return a*(e*i-f*h) + b*(f*g-d*i) + c*(d*h-e*g)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def geometry(p, rank, height, bound):
    """Subspaces as sets of projective points. Include all repeated levels."""
    if p:
        pts = tuple(v for v in product(range(p), repeat=rank) if next(filter(bool, v), 0) == 1)
    else:
        demand(rank == 2, 'rational geometry')
        pts = primitive_lines(bound)
    whole = (1 << len(pts)) - 1
    dim = {0: 0, whole: rank}
    dim.update({1 << k: 1 for k in range(len(pts))})
    if rank == 3:
        for normal in pts:
            plane = sum(1 << k for k, x in enumerate(pts) if dot(normal, x) % p == 0)
            dim[plane] = 2
        demand(len(dim) == 2*len(pts) + 2, 'projective plane')
    flags = [(whole,)]
    for _ in range(height):
        flags = [f+(s,) for f in flags for s in dim if s & f[-1] == s]
    flags = [f+(0,) for f in flags]
    demand(flags[0] == (whole,)+(0,)*(height+1), 'start')

    def independent(indices):
        det = volume(tuple(pts[k] for k in indices))
        return bool(det % p if p else det)

    # Select each adapted basis independently. Two distinct projective points
    # are already independent, only a maximal minor needs a determinant test.
    bases = []
    for f in flags:
        weights = [sum(bool((1 << i) & s) for s in f[1:]) for i in range(len(pts))]
        chosen = []
        for i in sorted(range(len(pts)), key=weights.__getitem__, reverse=True):
            if len(chosen) == rank-1 and not independent(chosen + [i]):
                continue
            chosen.append(i)
            if len(chosen) == rank:
                break
        demand(len(chosen) == rank and sum(weights[i] for i in chosen)
               == sum(dim[s] for s in f[1:]), 'adapted basis', f)
        bases.append(tuple((i, weights[i]) for i in chosen))
    return dim, flags, bases, independent


def minor_orders(left, right, independent):
    """A minor of Y^-1 X, up to det(Y) and sign, is a mixed column determinant."""
    rank = len(left)
    total = sum(w for _, w in right)
    last = 0
    out = []
    for r in range(1, rank + 1):
        least = min(total - sum(w for _, w in a+b)
                    for a in combinations(left, r) for b in combinations(right, rank-r)
                    if independent(tuple(i for i, _ in a+b)))
        out.append(least-last)
        last = least
    return tuple(out)


def pair_data(f, g, dim):
    rows = [[dim[u & v] for v in g] for u in f]
    counts = Counter()
    for i, (s, t) in enumerate(zip(rows, rows[1:])):
        drops = [a-b for a, b in zip(s, t)]
        for j, (x, y) in enumerate(zip(drops, drops[1:])):
            demand(x >= y, 'negative multiplicity', f, g, i, j)
            if x > y:
                counts[i, j] = x-y
    pos = tuple(sorted(j-i for i, j in counts.elements()))
    demand(len(pos) == dim[f[0]] and sum(pos) == sum(dim[v]-dim[u] for u, v in zip(f, g)),
           'degree or mass', f, g, counts)
    demand((f == g) == (not any(pos)), 'diagonal', f, g)
    for i, row in enumerate(rows):
        for j, x in enumerate(row):
            demand(x == sum(m for (a, b), m in counts.items() if a >= i and b >= j),
                   'rank rectangle', i, j)
    return pos


def curve_check(f, g, dim, pos):
    # Graded kernel on L(g)/(L(g) intersect L(f)). At z^-h the condition
    # z^n v = 0 means v in g[h] intersect f[h-n], modulo g[h] intersect f[h].
    curve = tuple(sum(dim[v & f[max(0, h-n)]] - dim[v & f[h]]
                      for h, v in enumerate(g)) for n in range(len(g)))
    steps = [b-a for a, b in zip(curve, curve[1:])]
    demand(curve[0] == 0 and steps[-1] == 0, 'profile endpoints')
    demand(all(a >= b >= 0 for a, b in zip(steps, steps[1:])), 'concavity')
    recovered = tuple(k for k in range(1, len(steps)) for _ in range(steps[k-1]-steps[k]))
    demand(recovered == tuple(x for x in pos if x > 0), 'torsion', curve, pos)
    demand(steps.index(0) == max(0, max(pos)), 'saturation')


def cyclic(types):
    rank = len(types[0])
    return all(sum(leg[-k:]) <= -sum(sum(other[:k]) for j, other in enumerate(types) if j != i)
               for i, leg in enumerate(types) for k in range(1, rank+1))


def word_test(edges, rank, height, length):
    # Closed walks through actual flags, retaining the full word of labels.
    adj = []
    for row in edges:
        by_label = defaultdict(set)
        for target, step in enumerate(row):
            if any(step):
                by_label[step].add(target)
        adj.append(by_label)
    current = {(): {0}}
    for _ in range(length-1):
        later = defaultdict(set)
        for word, states in current.items():
            for s in states:
                for step, dest in adj[s].items():
                    later[word+(step,)].update(dest)
        current = later
    actual = {word+(edges[s][0],) for word, states in current.items() for s in states if s}

    # Independently assemble unordered multisets of entire one-coordinate walks.
    single = []
    for levels in product(range(height+1), repeat=length-1):
        single.append(tuple(b-a for a, b in zip((0,)+levels, levels+(0,))))
    predicted = set()
    for runs in combinations_with_replacement(single, rank):
        if all(any(t) for t in zip(*runs)):
            predicted.add(tuple(tuple(sorted(t)) for t in zip(*runs)))
    demand(actual == predicted, 'word criterion', list(actual ^ predicted)[:2])
    for word in actual:
        prefix_blocks(word)
        prefix_blocks(tuple(tuple(-x for x in step) for step in reversed(word)))
        demand(sum(map(sum, word)) == 0 and cyclic(word), 'cyclic obstruction', word)
        demand(all(sum(map(sum, word[:i])) >= 0 for i in range(length)), 'prefix', word)
    return actual


def flag_suite(p, rank, height, bound=0):
    dim, flags, bases, independent = geometry(p, rank, height, bound)
    edges = []
    for i, f in enumerate(flags):
        row = []
        for j, g in enumerate(flags):
            pos = pair_data(f, g, dim)
            demand(pos == minor_orders(bases[i], bases[j], independent), 'mixed minors', p, f, g)
            curve_check(f, g, dim, pos)
            curve_check(f+(0,)*height, (g[0],)*height+g, dim, tuple(height+x for x in pos))
            if i > j:
                demand(edges[j][i] == tuple(-x for x in reversed(pos)), 'reverse')
            row.append(pos)
        edges.append(row)
    # All intermediate flags for every exterior power.
    for k in range(1, rank+1):
        cost = [[sum(step[-k:]) for step in row] for row in edges]
        for i, row in enumerate(cost):
            for j, tail in enumerate(cost):
                demand(all(a <= row[j] + b for a, b in zip(row, tail)), 'exterior', k, i, j)
    horn_triangles(edges, rank)
    words = [word_test(edges, rank, height, t) for t in (2, 3, 4)]
    print('flags', 'F'+str(p) if p else 'Q bound='+str(bound), 'd,H', rank, height,
          'flags/pairs/triples', len(flags), len(flags)**2, len(flags)**3,
          'words(2,3,4)', *(len(w) for w in words))
    return words


def geometric_controls(words):
    over = ((0, 1), (-2, 2), (-1, 0))
    demand(sum(map(sum, over)) == 0 and not cyclic(over) and over not in words[1], 'width')
    bad = ((0, 2), (-1, 1), (-2, 0))
    good = ((0, 2), (-2, 2), (-2, 0))
    demand(cyclic(bad) and bad not in words[1] and good in words[1], 'cyclic relaxation')
    demand(sum(x*y for x, y in good) == -4 and sum(map(sum, good)) == 0, 'nonadditivity')
    lines = {(1, 0), (0, 1), (1, 1)}
    demand(all(volume(pair) % 2 for pair in combinations(lines, 2)) and len(lines) > 2, 'split')
    cuts = (1, 2, 4)

    def chamber(x):
        return sum(x > a for a in cuts)

    for t in (Q(17, 16), Q(4, 3), Q(19, 10)):
        mesh = sorted({Q(0), Q(9)} | set(cuts) | {t*a for a in cuts})
        for x in mesh[1:] + [Q(a+b, 2) for a, b in zip(mesh, mesh[1:])]:
            i, j = chamber(Q(x, t)), chamber(x)
            demand(list(range(i, j)) == [k for k, a in enumerate(cuts) if a < x <= t*a]
                   and j-i <= 1, 'crossing', x, t)
        demand(chamber(1) == chamber(1/t) and chamber(t) != chamber(1), 'endpoints')
    demand(chamber(Q(9, 4))-chamber(Q(9, 10)) == 2, 'overlap')


def exterior(row, k):
    return tuple(sorted((sum(t) for t in combinations(row, k)), reverse=True))


def horn_triangles(edges, rank):
    # Compress only after enumerating endpoints and intermediate flag.
    triples = {(ab, bc, ac) for row in edges for ab, rest in zip(row, edges)
               for bc, ac in zip(rest, row)}
    for left, right, end in triples:
        for k in range(1, rank+1):
            a, b, c = (exterior(t, k) for t in (left, right, end))
            for i, x in enumerate(a):
                for j in range(len(a)-i):
                    demand(c[i+j] <= x+b[j], 'exterior triangle', left, right, end, k, i, j)


def prefix_blocks(word):
    for k in range(1, len(word[0])+1):
        ext = [exterior(t, k) for t in word]
        size = len(ext[0])
        # Each offset spends that many units of the codimension budget.
        for q in range(1, size+1):
            costs = [0]*(size-q+1)
            for row in ext:
                costs = [min(costs[b-i]+sum(row[i:i+q]) for i in range(b+1))
                         for b in range(size-q+1)]
                demand(min(costs) >= 0, 'prefix block', word, k, q, row)


def rank_two_mass(word, ignore_prefix=False):
    # Expand the labelled array polynomial by iterating sign choices.
    gaps = [b-a for a, b in word]
    ways = 0
    for signed in product(*[sorted({g, -g}) for g in gaps]):
        s = diff = 0
        for row, delta in zip(word, signed):
            s += sum(row)
            diff += delta
            if not ignore_prefix and abs(diff) > s:
                break
        else:
            ways += s == diff == 0
    return ways


def extra_controls(words):
    for length, actual in enumerate(words, 2):
        # Count arrays without pruning: independently list all pairs of
        # coordinate histories, then forget their ordering within each row.
        hist = Counter()
        for mid in product(range(2*length+1), repeat=2*(length-1)):
            path = [(0, 0), *zip(mid[::2], mid[1::2]), (0, 0)]
            word = tuple(tuple(sorted((a-x, b-y))) for (x, y), (a, b) in zip(path, path[1:]))
            if word in actual:
                hist[word] += 1
        demand(set(hist) == actual and all(rank_two_mass(w) == c for w, c in hist.items()),
               'array count', length)
    demand(((0, 2), (-1, 1), (-1, -1)) in words[1], 'odd obstruction control')
    trap = ((0, 1), (-2, 2), (-1, 1), (-1, 0))
    demand(not rank_two_mass(trap) and rank_two_mass(trap, True) == 2, 'prefix deletion')
    row, other = (2, 2, 0, 0), (0, -1, -1, -2)
    demand(sum(row+other) == 0 and max(row) == -min(other) and min(row) == -max(other)
           and max(exterior(row, 2)) > -min(exterior(other, 2)), 'second exterior power')
    # Fixed dilation with point exceptions. Two orbits cannot balance each other.
    def orbit_total(cuts):
        totals = Counter()
        for x, change in cuts:
            while x % 2 == 0:
                x //= 2
            totals[x] += change
        return any(totals.values())
    demand(orbit_total([(1, 1), (3, -1)]) and not orbit_total([(1, 1), (4, -1)]), 'orbits')


def matrix_vector(a, x):
    return tuple(dot(row, x) for row in a)


def residue(x, m):
    return tuple(a % m for a in x)


def dvr_checks():
    # Enumerate all kernel elements and image values of mixed-basis maps.
    runs = lifts = 0
    for p in (2, 3):
        for i, j in combinations_with_replacement(range(4), 2):
            u, v = p**i, p**j
            # Matrix [[1,1],[1,2]] diag(u,v) [[1,1],[0,1]]
            a = ((u, u+v), (u, u+2*v))
            demand(volume(a) == u*v, 'index')
            for b in range(5):
                m = p**b
                images = set()
                precision = m
                hom = set()
                for x in product(range(m), repeat=2):
                    y = residue(matrix_vector(a, x), m)
                    images.add(y)
                    if y == (0, 0):
                        precision = gcd(precision, *x)
                    if not (x[0]*u % m or x[1]*v % m):
                        hom.add(x)
                length = min(i, b) + min(j, b)
                demand(len(hom) == p**length and len(images)*len(hom) == m*m
                       and precision == p**max(0, b-j), 'Hom/precision', p, i, j, b)
                runs += 1
            for s, r in product((1, 2), repeat=2):
                m = p**s
                torsion = [x for x in product(range(u), range(v))
                           if x[0]*p**r % u == 0 and x[1]*p**r % v == 0]
                liftable = {(x % m, y % m) for x, y in product(range(m*p**r), repeat=2)
                            if not (x*u % (m*p**r) or y*v % (m*p**r))}
                annihilator = {f for f in product(range(m), repeat=2)
                               if not (f[0]*u % m or f[1]*v % m)
                               and all(dot(f, t) % m == 0 for t in torsion)}
                demand(annihilator == liftable, 'lift', p, i, j, s, r)
                lifts += 1
    for k in range(1, 5):
        m = 2**k
        sizes = [len({(u*x % m, v*y % m) for x, y in product(range(m), repeat=2)})
                 for u, v in [(1, m*m), (m, m)]]
        demand(sizes == [m, 1], 'Smith split')
    for x, y in product(range(5), repeat=2):
        z = (Q(x), Q(y, 5))
        d = next(c for c in range(1, 6) if all((a*c).denominator == 1 for a in z))
        demand(d == (5 if y else 1), 'marked target')
    for m in range(1, 81):
        for j in range(-m, m+1):
            clear = next(k for k in range(1, m+1) if 24*j*k*k % m == 0)
            remaining = m // gcd(m, 24*j)
            d = 1
            for k in range(2, m+1):
                if remaining % k == 0:
                    e = 0
                    while remaining % k == 0:
                        remaining //= k
                        e += 1
                    d *= k**((e+1)//2)
            demand(d == clear and (m != 25 or j not in (1, 25) or d == (5 if j == 1 else 1)),
                   'integer clearing', m, j)
    print('DVR image/Hom/precision', runs, 'lift sets', lifts, 'integer clearing m<=80 |j|<=m')


def group_sum(x, y, m):
    return frozenset(((a+c) % m, (b+d) % m) for a, b in x for c, d in y)


def submodules(m):
    # Breadth first closure by adjoining all cyclic subgroups.
    zero = frozenset({(0, 0)})
    cyclics = {frozenset((a*k % m, b*k % m) for k in range(m))
               for a, b in product(range(m), repeat=2)}
    seen = {zero}
    stack = [zero]
    while stack:
        g = stack.pop()
        for h in cyclics:
            if not h <= g:
                merged = group_sum(g, h, m)
                if merged not in seen:
                    seen.add(merged)
                    stack.append(merged)
    return seen


def swap(x):
    return x[::-1]


def action_test():
    # Each invertible matrix acts as a permutation of all submodules.
    m = 4
    groups = submodules(m)
    demand(len(groups) == 15, 'subgroups of the plane mod four')
    runs = Counter()
    for a, b, c, d in product(range(m), repeat=4):
        if (a*d-b*c) % 2 == 0:
            continue
        image = {g: frozenset(((a*x+b*y) % m, (c*x+d*y) % m) for x, y in g)
                 for g in groups}
        invariant = {g for g in groups if g == image[g]}
        bottom, top = {}, {}
        for g in groups:
            h = k = g
            x = image[g]
            while x != g:
                h = group_sum(h, x, m)
                k = k & x
                x = image[x]
            bottom[g], top[g] = h, k
        for lower, upper in product(groups, repeat=2):
            if lower <= upper:
                answers = {g for g in invariant if lower <= g <= upper}
                lo, hi = bottom[lower], top[upper]
                demand(bool(answers) == (lo <= upper) and (len(answers) == 1) == (lo == hi),
                       'selector', a, b, c, d, lower, upper)
                if answers:
                    demand(lo in answers and hi in answers and all(lo <= g <= hi for g in answers),
                           'extremes')
                runs[min(2, len(answers))] += 1
    demand(set(runs) == {0, 1, 2}, 'selector controls')
    print('mod 4 intervals x actions, empty/single/multiple', *(runs[n] for n in range(3)))


def ceil(x):
    return -(-x.numerator // x.denominator)


def lattice_flags():
    # Coordinates in M = (1/2)L. In the dual use the dual basis of M.
    prev = {}
    for a in range(1, 4):
        m = 2**a
        groups = submodules(m)
        ambient = set(product(range(m), repeat=2))
        B = {v for v in ambient if not (v[0] % 2 or v[1] % 4)}
        C = {v for v in ambient if v[1] % 2 == 0}
        L = {v for v in ambient if v[0] % 2 == v[1] % 2 == 0}
        low = {g for g in groups if B <= g <= C}
        answers = [g for g in low if set(map(swap, g)) == g]
        demand(answers == [L] and len(low) == (5 if a >= 2 else 2), 'box', a)
        if a >= 2:
            demand(B < L < C and all((2*y % m, 2*x % m) in g for g in (B, C) for x, y in g),
                   'relaxed shortness')
        for n in range(-9, 10):
            s = Q(n, 3)
            k = ceil(s)
            level = {v for v in ambient if all(x % 2**max(0, 1+k) == 0 for x in v)}
            dual = {x for x in ambient if all(dot(x, y) % m == 0 for y in level)}
            demand(dual == {x for x in ambient if all(i % 2**max(0, a-k-1) == 0 for i in x)},
                   'annihilator', a, s)
            if a > 1:
                demand(prev[n] == {residue(v, m//2) for v in level}, 'compatibility')
            prev[n] = level
            demand(set(map(swap, level)) == level and ceil(s+1) == k+1, 'transport')
            for b in range(-7, 8):
                t = Q(b, 4)
                demand(k+ceil(t) >= ceil(s+t), 'translate product', s, t)
    # Bounding and volume hypotheses have different roles.
    demand(volume(((2, 0), (0, Q(1, 2)))) == 1 and not integral(Q(1, 2)), 'escape')
    # Uniform scalar 2 sends R strictly inside itself. Containment does not imply equality.
    demand(integral(2) and not integral(Q(1, 2)), 'nonunit index')
    for j in range(-4, 5):
        u = Q(2)**j
        demand((integral(1/u) and integral(u*u/u)) == (j == 0)
               and (integral(u*u) and integral(1/(u*u))) == (j == 0), 'rank one', j)


def graph_test():
    # Enumerate free lines by primitive generators, without assuming graph form.
    graphs = 0
    for p in (2, 3):
        for a in range(1, 4):
            m = p**a
            lines = {frozenset((k*x % m, k*y % m) for k in range(m))
                     for x, y in product(range(m), repeat=2) if x % p or y % p}
            demand(len(lines) == m + m//p, 'projective line')
            candidates = [g for g in lines if all(y % p == 0 for x, y in g)]
            for u, v in product(range(1, m), repeat=2):
                if not (u % p and v % p):
                    continue
                fixed = [g for g in candidates if all((x*u % m, y*v % m) in g for x, y in g)]
                demand(len(fixed) == gcd(v-u, m//p), 'gap', m, u, v)
                graphs += 1
            if p == 2:
                fixed = [g for g in lines if set(map(swap, g)) == g]
                paired = [g for g in fixed if all(dot(x, y) % m == 0 for x, y in product(g, repeat=2))]
                mult = [g for g in fixed if all((x*u % m, y*v % m) in g for (x, y), (u, v) in product(g, repeat=2))]
                demand((len(fixed), len(paired), len(mult)) == [(1, 1, 1), (2, 0, 1), (4, 0, 1)][a-1],
                       'swap/free lines', a)
    for v in (1, 2, 4):
        fixed = [Q(y, x) for x, y in primitive_lines(7)
                 if x % 3 and not y % 3 and volume(((x, y), (x, v*y))) == 0]
        demand((fixed == [0]) == (v != 1), 'rational eigenspaces')
    print('diagonal actions', graphs, 'swap lines mod 2/4/8 stable=1/2/4 self-dual=1/0/0')


def integral(z):
    return bool(Q(z).denominator % 2)


def inverse(a):
    (x, y), (z, w) = a
    d = volume(a)
    return ((Q(w, d), Q(-y, d)), (Q(-z, d), Q(x, d)))


def contained(basis, lattice):
    inv = inverse(lattice)
    return all(integral(dot(col, v)) for col in zip(*inv) for v in basis)


def trace_table():
    one, w = (1, 0), (0, 1)
    low, high = (one, (0, 2)), ((Q(1, 2), 0), w)
    basis = (one, w)
    examples = {(1, 0): (True, True), (0, -1): (True, False),
                (1, Q(1, 2)): (False, True), (1, Q(1, 8)): (False, False)}
    outcomes = Counter()
    for a, c in product([Q(k, 4) for k in range(-8, 9)], [Q(k, 8) for k in range(-8, 9)]):
        def times(x, y):
            r, s = x
            t, u = y
            return r*t-c*s*u, r*u+s*t+a*s*u

        def trace(x):
            return sum(times(x, b)[i] for i, b in enumerate(basis))

        gram = tuple(tuple(trace(times(x, y)) for y in basis) for x in basis)
        demand(volume(gram) == a*a-4*c, 'discriminant')
        products = [times(x, y) for x, y in product(basis, repeat=2)]
        demand(all(times(x, times(y, z)) == times(times(x, y), z)
                   for x, y, z in product(basis, repeat=3)), 'associativity')
        closed = contained(products, basis)
        demand(closed == contained(products+list(map(swap, products)), high)
               and closed == (integral(a) and integral(c)), 'product hull', a, c)
        if not volume(gram):
            demand(not any(matrix_vector(gram, (-a, 2))), 'trace radical')
            continue
        dual = inverse(gram)
        self_dual = contained(dual, basis) and contained(basis, dual)
        adj = [matrix_vector(dual, swap(matrix_vector(gram, x))) for x in basis]
        bounded = contained(low, dual) and contained(dual, high)
        demand(self_dual == (bounded and contained(adj, basis)), 'dual criterion', a, c)
        if contained(gram, basis):
            for m in (2, 4, 8):
                images = {tuple(q.numerator * pow(q.denominator, -1, m) % m
                                for q in matrix_vector(gram, v)) for v in product(range(m), repeat=2)}
                demand(self_dual == (len(images) == m*m), 'trace reduction')
        if (a, c) in examples:
            demand((closed, self_dual) == examples[a, c], 'table', a, c)
        outcomes[closed, self_dual] += 1
    demand(set(outcomes) == set(examples.values()), 'independence')
    print('quadratic algebras YY/YN/NY/NN', *(outcomes[x] for x in examples.values()))


def functor_tests():
    # Height one. Encode the F2 plane by two bits so addition is XOR.
    # For each pair (P,Q), T_+ = Q/(P intersect Q), killed by z.
    plane = range(4)
    spaces = [frozenset(i for i in plane if i in (0, x)) for x in plane] + [frozenset(plane)]
    maps = [(0, a, b, a ^ b) for a, b in product(plane, repeat=2)]
    objects = list(product(spaces, repeat=2))

    def coset(obj, x):
        p, q = obj
        return min(x ^ y for y in p & q)

    induced = {}
    for source, target in product(objects, repeat=2):
        p, q = source
        u, v = target
        arrows = {}
        for f in maps:
            if all(f[i] in u for i in p) and all(f[i] in v for i in q):
                bar = {coset(source, x): coset(target, f[x]) for x in q}
                demand(all(bar[coset(source, x)] == coset(target, f[x]) for x in q), 'quotient')
                arrows[f] = bar
        induced[source, target] = arrows
    # Use every ambient extension of each quotient functional, pulled back along each arrow.
    def functionals(q):
        return {tuple((i & y).bit_count() % 2 for i in range(4))
                for y in plane if all((i & y).bit_count() % 2 == 0 for i in q[0] & q[1])}

    pulls = {obj: functionals(obj) for obj in objects}
    for (a, b), arrows in induced.items():
        for f, bar in arrows.items():
            for phi in pulls[b]:
                pre = tuple(phi[i] for i in f)
                demand(pre in pulls[a] and all(pre[i] == phi[bar[coset(a, i)]] for i in a[1]),
                       'dual arrow')
    # Composition of the underlying maps.
    composites = 0
    for a, b, c in product(objects, repeat=3):
        for f, first in induced[a, b].items():
            for g, second in induced[b, c].items():
                full = induced[a, c][tuple(g[i] for i in f)]
                demand(full == {x: second[y] for x, y in first.items()}, 'composition')
                composites += 1
    # Enumerate all image/test pairs independently of filteredness.
    for f, g in product(maps, repeat=2):
        U, V = set(f), set(g)
        radical = {x for x in U if all((x & y).bit_count() % 2 == 0 for y in V)}
        demand(sum(x in radical for x in f) == f.count(0)*len(radical), 'test kernel')
    print('height-one quotient composites', composites, 'image/test pairs', len(maps)**2)


def conjugation_test():
    # Conjugation acts on every algebra w^2 = w-c with the same linear formula.
    # In coordinates of M=(1/2)L reduce the whole interval modulo 4M.
    def reflect(v):
        x, y = v
        return x+y, -y

    groups = submodules(4)
    low = {g for g in groups if (0, 2) in g and all(not x % 2 for x, y in g)}
    stable = [g for g in low if all(residue(reflect(x), 4) in g for x in g)]
    demand(len(low) == 5 and stable == [set(product((0, 2), repeat=2))], 'conjugate selector')
    one, w = (1, 0), (0, 1)
    B = ((2, 0), w)
    C = (one, (0, Q(1, 2)))
    L = (one, w)
    counts = Counter()
    for t in range(-12, 13):
        c = Q(t, 2)

        def multiply(v, z):
            x, y = v
            a, b = z
            return x*a-c*y*b, x*b+a*y+y*b

        gram = ((2, 1), (1, 1-2*c))
        for x, y in product(L, repeat=2):
            xy = multiply(x, y)
            demand(reflect(reflect(x)) == x and reflect(xy) == multiply(reflect(x), reflect(y)),
                   'algebra automorphism')
            demand(2*xy[0]+xy[1] == dot(x, matrix_vector(gram, y))
                   == dot(reflect(x), matrix_vector(gram, reflect(y))), 'trace isometry')
        ginv = inverse(gram)
        dualC = (matrix_vector(ginv, one), matrix_vector(ginv, (0, 2)))
        demand(contained(B, L) and contained(L, C) and contained(ginv, L) and contained(L, ginv), 'perfect trace')
        polar = contained(B, dualC) and contained(dualC, B)
        closed = contained([multiply(x, y) for x, y in product(L, repeat=2)], L)
        demand(polar == (not closed) and closed == integral(c), 'polar box', c)
        counts[polar] += 1
    print('conjugation with perfect trace, closed/polar', counts[False], counts[True])


def odd_conjugation():
    # In M = (1/3)L, use modulus 9 for the box, and in L for the ring tests.
    def reflect(x):
        a, b = x
        return a, -b % 9

    interval = [g for g in submodules(9) if (3, 3) in g and all((x-y) % 3 == 0 for x, y in g)]
    stable = [g for g in interval if set(map(reflect, g)) == g]
    demand(len(interval) == 6 and stable == [set(product((0, 3, 6), repeat=2))],
           'ternary selector')
    for d in (1, 3):
        def multiply(x, y):
            a, b = x
            h, k = y
            return (a*h+d*b*k) % 9, (a*k+b*h) % 9

        vecs = tuple(product(range(9), repeat=2))
        unit, w = (1, 0), (0, 1)

        def trace(x):
            return (multiply(x, unit)[0]+multiply(x, w)[1]) % 9

        functionals = set()
        for x in vecs:
            demand(multiply(x, unit) == x and reflect(reflect(x)) == x, 'unit and involution')
            functionals.add(tuple(trace(multiply(x, y)) for y in (unit, w)))
            for y in vecs:
                xy = multiply(x, y)
                demand(reflect(xy) == multiply(reflect(x), reflect(y)) and trace(xy) == trace(reflect(xy)),
                       'conjugate trace', d, x, y)
        demand(len(functionals) == 81//d, 'trace image mod nine', d)
    print('mod 9 conjugation, candidates/stable', len(interval), len(stable), 'trace images 81/27')


def marked_inclusions():
    # In coordinates of (U')*, the ambient lattice is generated by p^(h-t).
    # Evaluate on E' modulo R by taking the fractional part.
    for p in (2, 3, 5):
        for h in range(1, 5):
            for t in range(h+1):
                modulus = p**(h-t)
                reduction = [Q(x, modulus) % 1 for x in range(p**h)]
                kernel = {x for x, y in enumerate(reduction) if y == 0}
                demand(kernel == {x*modulus for x in range(p**t)}
                       and len(set(reduction)) == modulus, 'marked inclusions')
    scalar = ((1, 0), (0, 1))
    flip = ((0, 1), (1, 0))
    # Commuting with flip fixes the second column from the first.
    for a, b, c, d in product(range(-2, 3), repeat=4):
        h = ((a, b), (c, d))
        commutes = all(matrix_vector(h, swap(x)) == swap(matrix_vector(h, x)) for x in scalar)
        demand(commutes == (a == d and b == c), 'allowed maps')
    demand(dot(scalar[0], scalar[0]) + dot(scalar[1], scalar[1]) == 2
           and sum(dot(x, y) for x, y in zip(scalar, flip)) == 0 and volume(flip) == -1,
           'proper positive image')
    for p in (2, 3):
        radical = {a for a in range(p) if all(sum(a*b for _ in scalar) % p == 0 for b in range(p))}
        demand(len(radical) == (2 if p == 2 else 1), 'scalar trace characteristic')


def matrix_rank(rows):
    rows = [list(map(Q, row)) for row in rows]
    rank = 0
    for j in range(len(rows[0])):
        pivot = next((i for i in range(rank, len(rows)) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[pivot], rows[rank] = rows[rank], rows[pivot]
        for i in range(rank+1, len(rows)):
            ratio = rows[i][j] / rows[rank][j]
            rows[i] = [x-ratio*y for x, y in zip(rows[i], rows[rank])]
        rank += 1
    return rank


def skew(axis):
    x, y, z = axis
    return ((0, -z, y), (z, 0, -x), (-y, x, 0))


def moments(J, v):
    vectors = [v]
    for _ in range(6):
        vectors.append(matrix_vector(J, vectors[-1]))
    mu = tuple(dot(v, w) for w in vectors)
    gram = [[(-1)**i * mu[i+j] for j in range(4)] for i in range(4)]
    demand(mu[1::2] == (0, 0, 0) and gram == [[dot(x, y) for x in vectors[:4]]
                                                for y in vectors[:4]], 'moments')
    demand(matrix_rank(gram) == matrix_rank(vectors), 'moment span')
    return mu


def direction_tests():
    v = (1, 0, 0)
    axes = {tuple(Q(x, r) for x in t) for r in range(1, 6)
            for t in product(range(-r, r+1), repeat=3) if dot(t, t) == r*r}
    for axis in axes:
        j = skew(axis)
        # Four points identify the monic cubic exactly.
        for t in range(4):
            demand(volume(tuple(tuple(t*(a == b)-x for b, x in enumerate(row))
                                for a, row in enumerate(j))) == t**3+t, 'speeds')
        for x in product(range(-1, 2), repeat=3):
            m = moments(j, x)
            proj = tuple(a+b for a, b in zip(x, matrix_vector(j, matrix_vector(j, x))))
            demand(dot(proj, proj) == dot(axis, x)**2 == m[0]+m[2], 'stationary mass')
            demand(m[6] == -m[4] == m[2], 'recurrence')
    demand(moments(skew((0, 0, 1)), v)[2] == -1 and
           moments(skew((Q(3, 5), 0, Q(4, 5))), v)[2] == Q(-16, 25), 'direction test')
    demand(moments(skew(v), v) == moments(skew((0, 0, 0)), v)
           and matrix_rank(skew(v)) == 2, 'invisible operator')
    indefinite = ((1, 0), (0, -1))
    light = (1, 1)
    demand(dot(light, matrix_vector(indefinite, light)) == 0 and matrix_rank([light]) == 1,
           'positivity necessary for general guarantee')
    print('skew unit axes', len(axes), 'marked pairs', 27*len(axes))


def main():
    two = flag_suite(2, 2, 2)
    demand(two == flag_suite(3, 2, 2) == flag_suite(0, 2, 2, 3), 'field change')
    geometric_controls(two)
    extra_controls(two)
    demand(flag_suite(2, 3, 2) == flag_suite(3, 3, 2), 'field change rank three')
    functor_tests()
    dvr_checks()
    action_test()
    lattice_flags()
    graph_test()
    trace_table()
    conjugation_test()
    odd_conjugation()
    marked_inclusions()
    direction_tests()
    print('PASS finite tests only | NO_FORCED_LINK')


if __name__ == '__main__':
    main()
