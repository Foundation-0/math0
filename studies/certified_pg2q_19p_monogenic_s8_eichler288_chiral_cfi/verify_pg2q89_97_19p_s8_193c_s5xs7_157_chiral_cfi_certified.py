#!/usr/bin/env python3
"""Exact independent local replay of the repaired statements.

All mathematical inputs are embedded. No project imports or input files.
Polynomial coefficient lists use constant term first. See the companion
audit report for the scopes, definitions and proofs behind these tests.
"""
from fractions import Fraction as HQ
from math import comb, factorial, gcd, isqrt, lcm, prod


def need(condition, message):
    if not condition:
        raise ArithmeticError(message)


def audit_arcs():
    """Independent projective incidence, PGL coverage and weighted ideal checks."""
    from itertools import combinations, permutations, product
    from math import comb, isqrt, lcm
    from functools import cache
    from fractions import Fraction as Q
    F = ((1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1))
    def plane(q):
        need(q > 1 and all(q % i for i in range(2, isqrt(q) + 1)), 'plane prime')
        reciprocal = [0] + [pow(i, q - 2, q) for i in range(1, q)]
        def norm(a, b, c):
            r = reciprocal[a % q or b % q or c % q]
            return a*r % q, b*r % q, c*r % q

        def span(a, b):
            x, u, s = a
            y, v, t = b
            return {norm(x+i*y, u+i*v, s+i*t) for i in range(q)} | {b}

        def apply(T, z):
            x, y, w = z
            return norm(*(a*x + b*y + c*w for a, b, c in T))

        def frame(a, b, c, d):
            def row(u, v):
                (x, y, z), (r, s, t) = u, v
                j, k, h = y*t-z*s, z*r-x*t, x*s-y*r
                i = reciprocal[(j*d[0]+k*d[1]+h*d[2]) % q]
                need(i != 0, 'singular frame')
                return j*i % q, k*i % q, h*i % q
            return row(b, c), row(c, a), row(a, b)

        pts = tuple((1, i, j) for i, j in product(range(q), repeat=2))
        pts += tuple((0, 1, j) for j in range(q)) + ((0, 0, 1),)
        return pts, span, apply, frame

    def measure(q, arc, pts, span):
        k = len(arc)
        m, E = comb(k, 2), q*q + q + 1 - k
        M = {p: [] for p in pts}
        for p in arc:
            need(p in M, 'duplicate or invalid arc point')
            del M[p]
        edges = tuple(combinations(range(k), 2))
        for i, (a, b) in enumerate(edges):
            line = span(arc[a], arc[b]) - {arc[a], arc[b]}
            need(len(line) == q - 1 and line <= M.keys(), 'collinear triple')
            for p in line:
                M[p].append(i)
        deg = [len(row) for row in M.values()]
        U = deg.count(0)
        C = E - m*(q-1) + 3*comb(k, 4)
        need(sum(deg) == m*(q-1) and sum(comb(d, 2) for d in deg) == 3*comb(k, 4),
             'secant moments')
        need(U + sum(comb(d-1, 2) for d in deg if d) == C, 'conservation')
        need(sum(comb(d, 3) for d in deg) == C - U + sum(comb(d-1, 3) for d in deg if d),
             'cubic')
        drops = [U + 1]*k
        for row in M.values():
            if len(row) == 1:
                a, b = edges[row[0]]
                drops[a] += 1
                drops[b] += 1
        return M, U, drops

    def orbit_partition(q, T, t, pts, apply):
        perm = {p: apply(T, p) for p in pts}
        need(set(perm.values()) == set(pts), 'singular matrix')
        blocks, which = [], {}
        for p in pts:
            if p not in which:
                x, cycle = p, []
                while x not in which:
                    cycle.append(x)
                    which[x] = len(blocks)
                    x = perm[x]
                need(x == p, 'permutation cycle')
                blocks.append(tuple(cycle))
        need(lcm(*(len(o) for o in blocks)) == t, 'faithful projective order')
        return perm, blocks, which

    def symmetric_minimum(q, t, blocks, which, span, k):
        # The centralizer is transitive off the excluded coordinate subspaces.
        # Normalize one full orbit and exhaust every remaining choice below k.
        off = (lambda p: all(p)) if q == 97 else (lambda p: p[2] and (p[0] or p[1]))
        good = [o for o in blocks if off(o[0])]
        fixed = [o for o in blocks if len(o) == 1]
        for o in blocks:
            if off(o[0]):
                need(len(o) == t, 'full orbit length')
            elif len(o) > 1:
                need(len(o) >= 3 and set(o) <= span(*o[:2]), 'excluded orbit')
        need(3*t >= k and comb(len(fixed), 2)*(q-1) < len(which) - len(fixed),
             'fixed-only capacity')
        def pieces(o, others):
            a = o[0]
            cover = 0
            for b in others:
                if b != a:
                    line = span(a, b)
                    if len(line & chosen) != 2:
                        return -1
                    for p in line:
                        cover |= 1 << which[p]
            return cover
        total = 0
        legal = 0
        for other in [()] + good[1:]:
            chosen = set(good[0] + other)
            mask = pieces(good[0], chosen) | (pieces(other, other) if other else 0)
            for s in range(min(k - t - len(other) - 1, len(fixed)) + 1):
                for subset in combinations(fixed, s):
                    total += 1
                    if mask < 0:
                        continue
                    chosen = set(good[0] + other) | {o[0] for o in subset}
                    cov = mask
                    for o in subset:
                        cov |= pieces(o, chosen)
                    if cov >= 0:
                        legal += 1
                        need(cov.bit_count() < len(blocks), 'smaller invariant complete arc')
        need((total, legal) == {89: (1760,605), 97: (3076,392)}[q], "invariant census")
        print('fixed-subgroup minimum', q, k, 'full orbits', len(good),
              'normalized attempts', total, 'arcs', legal)

    def frontier():
        # Input tuples give q, projective order, generator, fixed axes,
        # affine seeds, claimed size, minimum drop count and supplied table entry.
        data = (
            (73,3,8,(),((14,58),(42,72),(17,50),(35,24),(18,50),(36,28),(36,9),(17,51)),24,18,24),
            (79,6,24,(0,2),((1,27),(8,72),(3,23),(2,26)),26,10,26),
            (83,3,((42,66,0),(33,42,0),(0,0,82)),(),
             ((26,30),(36,70),(8,29),(22,46),(2,76),(59,19),(32,53),(6,2),(6,43)),27,10,27),
            (89,9,((85,21,0),(7,85,0),(0,0,74)),(),((0,58),(0,46),(16,88)),27,18,28),
            (97,12,6,(0,2),((7,70),(5,85)),26,57,28),
            (101,5,95,(),((2,47),(9,95),(38,3),(13,21),(1,34),(9,78)),30,14,30),
            (103,6,57,(0,),((1,80),(6,64),(21,102),(6,66),(21,100)),31,6,31),
            (109,9,16,(0,1,2),((31,102),(11,97),(3,13)),30,10,30),
            (127,7,4,(),((19,111),(19,125),(15,55),(15,107),(5,117)),35,11,35))
        for q, t, g, axes, seeds, k, low, ref in data:
            pts, span, apply, _ = plane(q)
            if isinstance(g, int):
                T = ((1,0,0), (0,g,0), (0,0,g*g % q))
            else:
                T = g
                need(all(((x-T[0][0])*(x-T[1][1]) - T[0][1]*T[1][0]) % q
                         for x in range(q)), 'nonsplit torus')
            perm, blocks, which = orbit_partition(q, T, t, pts, apply)
            selected = [blocks[which[F[j]]] for j in axes]
            selected.extend(blocks[which[1,x,y]] for x,y in seeds)
            need([len(o) for o in selected] == [1]*len(axes) + [t]*len(seeds), 'orbit lengths')
            arc = tuple(x for o in selected for x in o)
            need(len(arc) == k and {perm[x] for x in arc} == set(arc), 'subgroup closure')
            _, U, drops = measure(q, arc, pts, span)
            need(U == 0 and min(drops) == low, 'complete and irredundant')
            need((ref - k) == {89: 1, 97: 2}.get(q, 0), 'supplied table comparison')
            print('arc', q, k, 'order', t, 'triples 0 uncovered', U, 'deletions', sorted(drops))
            if q in (89, 97):
                symmetric_minimum(q, t, blocks, which, span, k)
                u = next(p for p in pts if p not in arc and perm[p] != p)
                damaged = set(arc[1:]) | {u}
                need({perm[p] for p in damaged} != damaged, "broken closure")


    def no_short_complete():
        pts, _, apply, frame = plane(19)
        size = len(pts)
        ix = {p: i for i, p in enumerate(pts)}
        unit = tuple(ix[p] for p in F)
        table = [[0]*size for _ in pts]
        for a, b, c in pts:
            line = [i for i,(x,y,z) in enumerate(pts) if (a*x+b*y+c*z) % 19 == 0]
            need(len(line) == 20, 'line size')
            mask = sum(1 << i for i in line)
            for i, j in combinations(line, 2):
                need(not table[i][j], 'unique point pair')
                table[i][j] = table[j][i] = mask

        def free(chosen):
            S = (1 << size) - 1
            for a, b in combinations(chosen, 2):
                S &= ~table[a][b]
            return S

        def indices(m):
            while m:
                bit = m & -m
                m -= bit
                yield bit.bit_length() - 1

        pool = free(unit)
        pairs = {(i, j) for i in indices(pool) for j in indices(free(unit+(i,))) if i < j}
        need(pool.bit_count() == 272 and len(pairs) == 28696, 'frame extensions')
        remaining = set(indices(pool))
        fifth = []
        while remaining:
            i = min(remaining)
            block = {ix[apply(frame(*ordered), pts[i])] for ordered in permutations(F)}
            need(block <= remaining and i in block, 'frame stabilizer')
            fifth.append(len(block))
            remaining.difference_update(block)
        need(len(fifth) == 14, 'fifth point census')
        print('PG19 fifth point orbit lengths', sorted(fifth))
        live, reps = pairs.copy(), []
        while live:
            six = unit + min(live)
            orbit = set()
            for i, j, k, h, r, s in permutations(six):
                if r < s:
                    T = frame(pts[i], pts[j], pts[k], pts[h])
                    orbit.add(tuple(sorted((ix[apply(T, pts[r])], ix[apply(T, pts[s])]))))
            need(orbit <= live and six[-2:] in orbit, 'six-orbit partition')
            live.difference_update(orbit)
            reps.append(six)
        need(len(reps) == 117 and 6 + 15*18 < size, 'six-arc bound')
        levels, gaps = [0]*3, [size]*3
        for six in reps:
            for z in indices(free(six)):
                seven = six + (z,)
                U = free(seven)
                levels[0] += 1
                gaps[0] = min(gaps[0], U.bit_count())
                visible = {}
                for a in indices(U):
                    if a > z:
                        L, V = table[a], U
                        for j in seven:
                            V &= ~L[j]
                        levels[1] += 1
                        gaps[1] = min(gaps[1], V.bit_count())
                        visible[a] = V
                for a, V in visible.items():
                    L = table[a]
                    for b in indices(V & (~0 << (a+1))):
                        remain = V & visible[b] & ~L[b]
                        levels[2] += 1
                        if remain.bit_count() < gaps[2]:
                            gaps[2] = remain.bit_count()
        need(levels == [17354,812467,13976898] and gaps == [87,40,9], 'short arc census')
        print('PGL(3,19)', len(pairs), len(reps), 'depths 7..9', levels, 'minimum gaps', gaps, 'complete 9-arcs 0')


    def positive(q, m, W, scale, R):
        # Scaled integral symmetric matrix, with only lower triangle updated.
        factor = lcm(scale, m, R.denominator)
        center = (q-1)*(factor // m)
        diag = R.numerator*(factor // R.denominator)
        A = [[center + diag*(i == j) - x*(factor // scale) for j, x in enumerate(row)]
             for i, row in enumerate(W)]
        last = 1
        for t in range(m):
            pivot = A[t][t]
            if pivot <= 0:
                return t, pivot
            for i in range(t+1, m):
                row, v = A[i], A[i][t]
                for j in range(t+1, i+1):
                    row[j], rem = divmod(row[j]*pivot - v*A[j][t], last)
                    need(rem == 0, 'non-exact minor division')
            last = pivot
        return m, last

    def comparison_arcs(q, k, pts, span):
        # Match the specified deterministic samples. Coordinate order and
        # the affine congruential stream are part of their definition.
        for seed in range(1, 9):
            state = 100*q + seed
            for attempt in range(200):
                arc = list(F)
                left = set(pts)
                for a, b in combinations(F, 2):
                    left.difference_update(span(a,b))
                while left and len(arc) < k:
                    state = (1442695040888963407 + 6364136223846793005*state) % (1 << 63)
                    j = (state // 65536) % len(left)
                    x = sorted(left)[j]
                    for y in arc:
                        left.difference_update(span(x,y))
                    arc.append(x)
                if left and len(arc) == k:
                    yield tuple(arc)
                    break
            else:
                raise ArithmeticError("missing comparison arc")

    def bisecants():
        samples = {
            11: (((5,6),(9,4),(6,2)), Q(33,5), Q(87,10)),
            13: (((6,7),(3,11),(4,10),(12,3)), Q(36,5), Q(19,2)),
            17: (((13,5),(15,16),(11,13),(2,8),(12,11),(16,7)), Q(77,10), Q(21,2)),
            19: (((9,3),(6,9),(3,6),(4,12),(10,2),(11,8)), Q(48,5), Q(62,5)),
            23: (((13,4),(9,19),(21,16),(4,21),(8,3),(20,6)), Q(27,2), Q(33,2)),
            29: ((), Q(121,10), Q(61,5))}
        singer = ((1,0,0),(1,20,7),(1,1,5),(1,14,24),(1,9,5),(1,3,10),(1,17,26),
                  (1,17,21),(1,11,16),(1,11,25),(0,1,6),(1,9,27),(1,18,7))
        for q, (extra, lower, R) in samples.items():
            pts, span, apply, frame = plane(q)
            arc = F + tuple((1,y,z) for y,z in extra)
            if q == 29:
                arc = singer
                A, B = frame(*arc[:4]), frame(*arc[1:5])
                inverse = {apply(B, p): p for p in pts}
                cycle = {p: inverse[apply(A,p)] for p in pts}
                need(tuple(map(cycle.get, arc)) == arc[1:] + arc[:1], 'Singer cycle')
                need(all(p != cycle[p] for p in pts), 'no rational eigenline')

            k = len(arc)
            m = comb(k, 2)
            scale = lcm(*range(1, k//2 + 1))
            avg = Q(m*(q-1), len(pts)-k)
            gap = avg*R - (q-2) - (avg-1)
            need(avg > 1 and (gap <= 0 or gap*gap < 4*(q-2)*(avg-1)), 'average degree comparison')
            results = []
            signs = []
            for test in (arc, *comparison_arcs(q, k, pts, span)):
                M, U, drops = measure(q, test, pts, span)
                W = [[0]*m for _ in range(m)]
                for row in M.values():
                    if row:
                        weight = scale // len(row)
                        for i,j in product(row, repeat=2):
                            W[i][j] += weight
                need(all(sum(row) == scale*(q-1) for row in W), 'Perron eigenvalue')
                need(sum(W[i][i] for i in range(m)) == scale*(len(M)-U), 'trace identity')
                tr2 = Q(sum(x*x for row in W for x in row), scale*scale)
                cubic = sum(len(row)**3 for row in M.values())
                if not results:
                    need(U == 0 and min(drops) > 1, 'small complete arc')
                    if q == 19:
                        need((min(drops), max(drops)) == (13, 22), 'ten-arc deletion')
                    diag = [Q(W[i][i], scale) for i in range(m)]
                    if q in (11, 29):
                        bounds = (6, 6) if q == 11 else (Q(43, 4), Q(45, 4))
                        need((min(diag), max(diag)) == bounds, "diagonal range")
                    high_index, determinant = positive(q, m, W, scale, R)
                    low_index, _ = positive(q, m, W, scale, lower)
                    need(high_index == m and low_index < m, 'strict positivity bracket')
                    print('bisecants', q, k, str(avg), str(lower), str(R),
                          'positive minors', low_index, high_index, 'det', determinant)
                elif q == 29:
                    index, sign = positive(q, m, W, scale, R)
                    need(index < m and sign < 0, 'incomplete Singer comparison')
                    signs.append(index+1)
                results.append((U, tr2, cubic))

            (_, baseline, c), others = results[0], results[1:]
            need(len(others) == 8, "matched count")
            need(all(u and tr < baseline for u, tr, d in others), 'matched traces')
            cubics = [d for u,tr,d in others]
            if q == 29:
                need((c, min(cubics), max(cubics)) == (20904,21054,21252), 'Singer cubic')
            elif q != 17:
                need(c > max(cubics), 'matched cubic rise')
            print('matched', q, 'tr2', str(baseline), 'cubic', c,
                  'other (U,cubic)', [(u,d) for u,tr,d in others], 'negative minors', signs)

            # Twelve further tests, a conic and its one-point deletion in each plane.
            conic = tuple((1, j, j*j % q) for j in range(q)) + (F[2],)
            for cut in (0, 1):
                _, u, _ = measure(q, conic[cut:], pts, span)
                need((u == 0) == (cut == 0), 'conic control')

    def rank_words():
        # For each attainable top rank, concatenate weighted ideal lattices at a cut.
        @cache
        def best(support):
            scores = [0] * support.bit_length()
            scores[0] = 1

            def grow(bit, domains, count, top):
                # domains[D] has bit w-1 if a new weight w with strict
                # predecessor ideal D is admissible (including tie order).
                for D, choices in domains.items():
                    if D + 1 == bit:
                        continue
                    cones = [I for I in domains if I & D == D]
                    new_count = count + len(cones)
                    value = scores[base] + new_count - 1
                    lower = (D.bit_count(), D)
                    while choices:
                        least = choices & -choices
                        w = least.bit_length()
                        choices -= least
                        end = top + w
                        if value > scores[end]:
                            scores[end] = value
                        if end + 1 == len(scores):
                            continue
                        nxt = {}
                        for I, shifts in domains.items():
                            if (I.bit_count(), I) >= lower:
                                ok = shifts & (domains[I | D] >> w)
                                if I == D:
                                    ok &= ~0 << (w - 1)
                                if ok:
                                    nxt[I] = ok
                        for I in cones:
                            ok = domains[I] >> w
                            if ok:
                                nxt[bit | I] = ok
                        if len(nxt) > 1:
                            grow(bit + bit, nxt, new_count, end)

            for base in range(len(scores)):
                B = support >> base
                if B & 1:
                    for w in range(1, B.bit_length()):
                        if (B >> w) & 1:
                            scores[base + w] = max(scores[base + w], scores[base] + 1)
                            other = (B & (B >> w) & (~0 << w)) >> 1
                            if other:
                                grow(2, {0: other, 1: B >> (w + 1)}, 2, base + w)
            return scores[-1]

        def f(mask):
            return best(mask >> ((mask & -mask).bit_length() - 1)) if mask else 0

        def maxima(word):
            one = int(word[::-1], 2)
            return f(one ^ ((1 << len(word)) - 1)), f(one)

        # Direct small-dimensional oracle, independent of the poset model.
        brute = [0] * 32
        for family in range(65536):
            cells = [i for i in range(16) if (family >> i) & 1]
            if all((family >> (i & j)) & (family >> (i | j)) & 1
                   for i, j in combinations(cells, 2)):
                ranks = 0
                for i in cells:
                    ranks |= 1 << i.bit_count()
                for allowed in range(32):
                    if ranks | allowed == allowed:
                        brute[allowed] = max(brute[allowed], len(cells))
        need([f(i) for i in range(32)] == brute, 'rank lattice exhaustive control')

        def iterate(images, length):
            prefix = '0'
            while len(prefix) < length:
                prefix = ''.join(images[int(b)] for b in prefix)
            return prefix[:length]

        census = []
        for k in (2, 3, 4):
            total = rooted = 0
            blocks = tuple(product((0, 1), repeat=k))
            for a, b in product(blocks, repeat=2):
                common = [r for r in range(k) if a[r] == b[r]]
                if common:
                    total += 1
                    rooted += int(a[0] == 0 and 1 in a and 0 in b)
                    r = common[0]
                    need(all(x[r] == a[r] for x in (a, b)), 'forced residue')
                else:
                    need(all(x + y == 1 for x, y in zip(a, b)), 'complement pair')
            census.append((total, rooted))
        need(census == [(12, 2), (56, 18), (240, 98)], 'binary census')
        counter = iterate(('001', '100'), 16)
        bad = maxima(counter)
        need(bad == (18, 6) and sum(bad) < (1 << (15 // 3)), 'shift counterexample')
        need({(2*r + 1) % 3 for r in (0, 1)} | {(4*r) % 3 for r in (0, 1)} == {0, 1},
             'Baum-Sweet invariant')
        for i in range(512):
            odd = i + 1
            depth = 0
            while odd % 2 == 0:
                odd //= 2
                depth += 1
            pd, pf = (depth + 1) % 2, int(odd % 4 == 3)
            bs = all(len(run) % 2 == 0 for run in bin(i)[2:].split('1'))
            need(i % 2 or pd == 1, 'period doubling')
            need(i % 4 or pf == 0, 'paperfolding')
            need((i % 4 != 2 and i % 3 != 2) or not bs, 'Baum-Sweet')
        print('morphisms (all noncomplementary, restricted)', census,
              'counterexample', counter, bad, 'aligned lower bounds', 1 << 10, 1 << 8, 1 << 8)

        examples = (
            iterate(('001', '110'), 36),
            ''.join(str(sum(x == y == '1' for x, y in zip(bin(i), bin(i)[1:])) % 2) for i in range(36)),
            ''.join(str(bin(i).count('1') % 2) for i in range(36)),
            '010110011100101101000111011010001100100',
            '0101100111010010001110100111000101101001',
            '01011001110100100011101000110101100110010',
            '010110011101001000111010001101011001110100',
            '0101100111010010001110100011010110011101000',
            '00101100111010010001110100011010110011101000',
            '000101100111010010001110100011010110011101000',
            '1000101100111010010001110100011010110011101000',
            '11000101100111010010001110100011010110011101000')
        target = (53, 55, 151, 47, 48, 50, 51, 53, 55, 56, 58, 60)
        for j, word in enumerate(examples):
            z = maxima(word)
            n = len(word) - 1
            need(n == (35 if j < 3 else 35 + j) and sum(z) == target[j], 'rank optimum')
            print('rank word', n, word, z, sum(z))

    frontier()
    no_short_complete()
    rank_words()
    bisecants()


# Signed Manin cocycles, Hecke orders, and twists
def h_exact(a, b=1):
    if isinstance(a, HQ) or isinstance(b, HQ):
        a = HQ(a, b)
        a, b = a.numerator, a.denominator
    q, r = divmod(a, b)
    need(r == 0, ("nonintegral", a, b))
    return q


def h_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def h_factor(n):
    f = {}
    d = 2
    while d*d <= n:
        while n % d == 0:
            n //= d
            f[d] = f.get(d, 0) + 1
        d += 1
    if n > 1:
        f[n] = 1
    return f


def h_trans(a):
    return list(zip(*a))


def h_times(a, b):
    t = h_trans(b)
    return [[sum(x*y for x, y in zip(u, v)) for v in t] for u in a]


def h_combine(a, r, b):
    return [[x+r*y for x, y in zip(u, v)] for u, v in zip(a, b)]


def h_id(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def h_ch(a):
    # Newton recurrence for det(X - A)
    c, v, traces = [1], a, []
    for i in range(1, len(a)+1):
        traces.append(sum(row[j] for j, row in enumerate(v)))
        c.append(h_exact(-sum(x*y for x, y in zip(c, reversed(traces))), i))
        if i < len(a):
            v = h_times(v, a)
    return c[::-1]


def h_eval(f, x):
    y = 0
    for c in reversed(f):
        y = y*x + c
    return y


def h_trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def h_mul(f, g):
    a = [0]*(len(f) + len(g) - 1)
    for i, b in enumerate(f):
        for j, c in enumerate(g):
            a[i+j] += b*c
    return h_trim(a)


def h_mod(a, p):
    return h_trim([x % p for x in a])


def h_rem(a, b, p):
    t = a[:]
    s = pow(b[-1], p-2, p)
    while t and len(t) >= len(b):
        j = len(t) - len(b)
        c = t[-1] * s % p
        for i, x in enumerate(b):
            t[j+i] = (t[j+i] - c*x) % p
        h_trim(t)
    return t


def h_gcd(a, b, p):
    while b:
        a, b = b, h_rem(a, b, p)
    return h_mod([x * pow(a[-1], p-2, p) for x in a], p)


def h_der(a):
    return [i*a[i] for i in range(1, len(a))]


def h_dedekind(f, p):
    f = h_mod(f, p)
    if len(h_gcd(f, h_mod(h_der(f), p), p)) != 1:
        return None
    pattern = []
    w = [0, 1]
    n = len(f) - 1
    for d in range(1, n+1):
        y = [1]
        for bit in bin(p)[2:]:
            y = h_rem(h_mul(y, y), f, p)
            if bit == "1":
                y = h_rem(h_mul(y, w), f, p)
        w = y
        b = w + [0, 0]
        b[1] -= 1
        degree = len(h_gcd(f, h_mod(b, p), p))-1
        degree -= sum(j for j in pattern if d % j == 0)
        pattern.extend([d] * h_exact(degree, d))
        if sum(pattern) == n:
            return tuple(pattern)
    raise ArithmeticError(("bad degree count", f, p))


def h_disc(f):
    # Trace pairing on 1,x,...,x^(n-1)
    n = len(f)-1
    traces = [n]
    for k in range(1, 2*n-1):
        a = k*f[n-k] if k <= n else 0
        traces.append(-a-sum(f[n-i]*traces[k-i] for i in range(1, min(n, k-1)+1)))
    return h_ch([traces[i:i+n] for i in range(n)])[0] * ((-1)**n)


def h_kernel(rows, n):
    # Primitive integer echelon equations, then rational back substitution
    piv = {}
    for a in rows:
        while True:
            j = next((i for i, x in enumerate(a) if x), n)
            if j == n:
                break
            if j not in piv:
                piv[j] = a
                break
            b = piv[j]
            a = [b[j]*x-a[j]*y for x, y in zip(a, b)]
            d = gcd(*a)
            if d > 1:
                a = [x//d for x in a]
    free = [i for i in range(n) if i not in piv]
    base = []
    for i in free:
        x = [0]*n
        x[i] = 1
        for j in sorted(piv, reverse=True):
            x[j] = HQ(-sum(c*t for c, t in zip(piv[j], x)), piv[j][j])
        base.append(x)
    return free, h_trans(base)


def h_edges(p, bound=None):
    # [1:x] has index x. The vertical coset is p.
    inv = [pow(i, p-2, p) for i in range(p)]
    index = [[(inv[c]*d % p if c else p) for d in range(p)] for c in range(p)]
    lines = [(1, x) for x in range(p)] + [(0, 1)]

    def constraints():
        for c, d in lines:
            for others in (((-c, d),), ((d, -c),), ((d, -c-d), (-c-d, c))):
                a = [0]*(p+1)
                for x, y in ((c, d),) + others:
                    a[index[x % p][y % p]] += 1
                yield a

    free, base = h_kernel(constraints(), p+1)
    base = [[h_exact(x) for x in row] for row in base]
    # All free rows have c=1. W maps {-1/x,0} to {x/p,infinity}.
    def fricke(x):
        a, b, s, t, eps = x, p, 1, 0, 1
        val = [0]*len(free)
        while b:
            q, r = divmod(a, b)
            a, b, s, t = b, r, t, s+q*t
            e = base[index[t % p][s % p]]
            val = [u + eps*v for u, v in zip(val, e)]
            eps = -eps
        return val

    def heilbronn(ell):
        # ad-bc=ell, a>b>=0, d>c>=0, hence a+d<=ell+1
        H = []
        for a in range(1, ell+1):
            for b in range(a):
                for c in range((ell-1)//(a-b)+1):
                    d, r = divmod(ell+b*c, a)
                    if not r and d > c:
                        H.append((a, b, c, d))
        cols = []
        for x in free:
            vals = [base[index[(a+c*x) % p][(b+d*x) % p]] for a, b, c, d in H]
            cols.append(list(map(sum, zip(*vals))))
        return cols

    g = len(free)
    need(p not in free and 12*g == p+1-3*(1+(-1)**((p-1)//2))-4*(1+(1 if p%3 == 1 else -1)), "genus")
    w = [fricke(x) for x in free]
    need(h_times(w, w) == h_id(g), "Fricke")
    T = {1: h_id(g)}
    if bound is None:
        bound = (p+1)//2
    for n in range(2, bound+1):
        r = min(h_factor(n))
        if r == n:
            T[n] = heilbronn(r)
        else:
            T[n] = h_times(T[r], T[n//r])
            if (n//r) % r == 0:
                T[n] = h_combine(T[n], -r, T[n//(r*r)])
    return index, base, w, T


H_LEVELS = (17,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,109,113,193)


def h_divides(f, g):
    a, q = f[:], []
    while len(a) >= len(g):
        c = a.pop()
        q.append(c)
        for j, b in enumerate(g[:-1]):
            a[len(a)-len(g)+1+j] -= b*c
    return None if any(a) else q[::-1]


def h_split(f):
    # Only accept irreducibles with finite-field witnesses.
    d = len(f)-1
    if d == 1:
        return [f]
    for p in range(2, 200):
        if h_prime(p) and h_dedekind(f, p) == (d,):
            return [f]
    for x in range(-12, 13):
        if h_eval(f, x) == 0:
            g = [-x, 1]
            return [g] + h_split(h_divides(f, g))

    # Monic Kronecker interpolation. We only need small proper factors.
    def lift(g, steps, pts):
        if not pts:
            q = h_divides(f, g)
            if q:
                return h_split(g)+h_split(q)
        else:
            t = pts[0]
            u, v = h_eval(g, t), h_eval(steps, t)
            for y in values[t]:
                k, r = divmod(y-u, v)
                if r == 0:
                    a = g[:]
                    for j, c in enumerate(steps):
                        a[j] += k*c
                    out = lift(a, h_mul(steps, [-t, 1]), pts[1:])
                    if out:
                        return out
        return None

    values = {}
    for t in range(-3, 4):
        a = abs(h_eval(f, t))
        values[t] = sorted({y for i in range(1, isqrt(a)+1) if a%i == 0
                            for y in (i, -i, a//i, -(a//i))})
    points = sorted(values, key=lambda t: len(values[t]))
    for k in range(2, min(3, d//2)+1):
        parts = lift([0]*k+[1], [1], points[:k])
        if parts:
            return parts
    raise ArithmeticError(("no splitting witness", f))


def h_minor_volume(rows, n):
    # Euclid on columns by unimodular row operations, discarding zeros
    b = [a[:] for a in rows if any(a)]
    volume = 1
    for i in range(n):
        while True:
            j = min((j for j, v in enumerate(b) if v[i]), key=lambda j: abs(b[j][i]))
            a = b.pop(j)
            if not any(v[i] for v in b):
                break
            for k, row in enumerate(b):
                t = row[i]//a[i]
                if t:
                    b[k] = [x-t*y for x, y in zip(row, a)]
            if any(v[i] for v in b):
                b.append(a)
            else:
                break
        volume *= abs(a[i])
    return volume


def h_isolate(p, W, T, edge):
    n = len(W)
    R = T[3] if p == 113 else T[2]
    need(all(h_times(R, X) == h_times(X, R) for X in [W]+list(T.values())), "Hecke commutation")
    factors = []
    for e in (1, -1):
        rows, L = h_kernel(h_combine(W, -e, T[1]), n)
        if rows:
            factors.extend(h_split(h_ch(h_times([R[i] for i in rows], L))))
    poly = [1]
    for f in factors:
        poly = h_mul(poly, f)
    need(poly == h_ch(R) and len(set(map(tuple, factors))) == len(factors), ("separating element", p))
    data = []
    for f in factors:
        d = len(f)-1
        a = T[1]
        for c in f[-2::-1]:
            a = h_combine(h_times(a, R), c, T[1])
        inds, K = h_kernel(a, n)
        need(len(inds) == d, ("factor dimension", f))
        sign = h_times([W[inds[0]]], K)[0][0]
        need(abs(sign) == 1 and h_times(W, K) == [[sign*x for x in row] for row in K], "W sign")
        # First column is a cyclic vector. All coefficients live in its orbit.
        s = h_trans(K)[0]
        den = lcm(*(t.denominator for t in s))
        v = [h_exact(x*den) for x in s]
        entries = []
        for X in T.values():
            entries.append([sum(x*y for x, y in zip(X[i], v)) for i in inds])
        rel = [[x - sum(r for r in range(1, j+1) if j % r == 0)*y
                for x, y in zip(u, entries[0])] for j, u in enumerate(entries, 1)]
        index = h_exact(h_minor_volume(rel, d), h_minor_volume(entries, d))
        cp = {j: h_ch(h_times([T[j][i] for i in inds], K)) for j in (2, 3, 5, 7)}
        norms = tuple(abs(h_eval(cp[j], j+1)) for j in (2, 3, 5))
        if (p, d) == (157, 7):
            relations = {3:[1,7,-2,-3,1], 5:[3,-20,-2,18,-2,-4,1],
                         7:[2,13,-5,-13,4,3,-1]}
            for j, polynomial in relations.items():
                y = [[0]*d for _ in range(n)]
                for c in reversed(polynomial):
                    y = h_combine(h_times(T[2], y), c, K)
                need(y == h_times(T[j], K), ("septic coefficient relation", j))
            values = [h_eval(poly, 3) for poly in relations.values()]
            need(values == [4,6,-31] and gcd(26, values[-1]-8) == 13, "truncated index")
            print("157 septic at a2=3, a3 a5 a7", values)
        data.append((d, index, h_exact(sign), norms, cp, h_times(edge, K)))
    return sorted(data, key=lambda a: a[:4])


def h_fund(m):
    if m % 4 == 3:
        t = m
    elif m % 4 == 0 and (m//4) % 4 in (1, 2):
        t = m//4
    else:
        return False
    return all(e == 1 for e in h_factor(t).values())


def h_class(m):
    # Reduced positive definite forms with discriminant -m
    count = 0
    for a in range(1, isqrt(m//3)+1):
        for b in range(m%2, a+1, 2):
            c, r = divmod(b*b+m, 4*a)
            if not r and a <= c and gcd(a,b,c) == 1:
                count += 1 + int(0 < b < a < c)
    return count


def h_character(m):
    D = -m
    tabs = []
    for r in h_factor(m):
        if r != 2:
            D = h_exact(D, r if r%4 == 1 else -r)
            sq = {x*x % r for x in range(1, r)}
            tabs.append([0]+[1 if t in sq else -1 for t in range(1, r)])
    tables = {1:[1], -4:[0,1,0,-1], 8:[0,1,0,-1,0,-1,0,1], -8:[0,1,0,1,0,-1,0,-1]}
    tabs.append(tables[D])
    return tabs


def h_wind(p, idx, data, stop, extras=()):
    # Pack all integral coordinates into a signed balanced radix.
    cols = []
    for *_, z in data:
        for col in h_trans(z):
            den = lcm(*(s.denominator for s in col))
            cols.append([h_exact(t*den) for t in col])
    limit = max((stop,)+extras)
    height = max(abs(a) for col in cols for a in col)
    radix = 2*height*limit*(2*limit.bit_length()+2)+1
    packed = [h_eval(row, radix) for row in h_trans(cols)]
    look = [[packed[j] for j in row] for row in idx]
    hits = [[] for row in data]
    scanned = 0
    for m in sorted(set(range(3, stop)).union(extras)):
        if not h_fund(m) or m % p == 0:
            continue
        tabs = h_character(m)
        local = prod(t[p%len(t)] for t in tabs)
        need(local % p == pow(-m, (p-1)//2, p), ("character", p, m))
        if m not in extras and local == 1:
            continue
        scanned += 1
        value = 0
        for j in range(1, (m+1)//2):
            sign = 1
            for t in tabs:
                sign *= t[j%len(t)]
            if sign == 0:
                continue
            # Denominators of consecutive convergents, skipping infinity -> 0.
            u, v, prev, curr = m, j, 0, 1
            while v:
                r, s = divmod(u, v)
                prev, curr = curr, (r*curr+prev) % p
                value += sign * look[curr][prev]
                u, v, sign = v, s, -sign
        for i, (d, mod, e, *_) in enumerate(data):
            block = radix**d
            value, rem = divmod(value+block//2, block)
            vanishes = rem == block//2
            if e != local:
                need(vanishes, ("forced sign", p, m, i))
            elif vanishes:
                hits[i].append((-m, h_class(m)))
        need(value == 0, "digit overflow")
    return scanned, hits


def h_brandt(p):
    # Hasse polynomial in Legendre parameter and three elementary 2-quotients
    u = next(k for k in range(2, p) if pow(k, (p-1)//2, p) == p-1)
    k = (p-1)//2
    poly = [comb(k, j)**2 % p for j in range(k+1)]

    def plus(x, y, r=1):
        return (x[0]+r*y[0])%p, (x[1]+r*y[1])%p

    def times(x, y):
        a, b = x
        c, d = y
        return (a*c+u*b*d)%p, (a*d+b*c)%p

    def jinv(A, B):
        t = times(A, A)
        s = plus(t, B, -3)
        a,b = times(times(B, B), plus(t, B, -4))
        q = (a*a-u*b*b)%p
        need(q != 0, "singular Legendre curve")
        w = 256*pow(q, p-2, p)
        return times((a*w, -b*w), times(times(s, s), s))

    def targets(a, b):
        x = (a,b)
        one = (1,0)
        roots = ((0,0), one, x)
        out = []
        for r in roots:
            s, t = (plus(r, z, -1) for z in roots if r != z)
            A, B = plus(s,t), times(s,t)
            out.append(jinv((-2*A[0], -2*A[1]), plus(times(A,A), B, -4)))
        return jinv(plus(one,x), x), sorted(out)

    found, ss = 0, {}
    for i in range(p*p):
        a,b = divmod(i,p)
        s,t = 0,0
        for z in poly:
            s, t = (a*s+u*b*t+z)%p, (a*t+b*s)%p
        if s == t == 0:
            found += 1
            j, edges = targets(a,b)
            need(ss.setdefault(j,edges) == edges, "inconsistent isogenies")
            if found == k:
                break
    need(found == k, "missing Hasse roots")
    verts = sorted(ss)
    return [[ss[x].count(y) for x in verts] for y in verts]


def h_aug(matrix):
    # Basis of the integral kernel by successive primitive single equations.
    b = h_id(len(matrix[0]))
    for row in matrix:
        t = [sum(x*y for x,y in zip(row, v)) for v in b]
        while any(t):
            j = min((i for i, x in enumerate(t) if x), key=lambda i: abs(t[i]))
            if sum(bool(x) for x in t) == 1:
                b.pop(j)
                break
            for i in range(len(t)):
                if i != j:
                    q = t[i]//t[j]
                    t[i] -= q*t[j]
                    b[i] = [x-q*y for x,y in zip(b[i], b[j])]
    return gcd(*(sum(v) for v in b))


def h_global(p, data, t2):
    b = h_brandt(p)
    poly = h_mul([-3,1], h_ch(t2))
    need(h_ch(b) == poly and all(sum(c) == 3 for c in zip(*b)), "Deuring vs symbols")
    aug = []
    for d, m, e, _, cp, _ in data:
        q = h_divides(poly, cp[2])
        need(q is not None, "eigenfactor")
        need(any(h_prime(r) and h_gcd(h_mod(q,r), h_mod(cp[2],r), r) == [1]
                 for r in range(2, 60)), "T2 overlap")
        unit = h_id(len(b))
        a = unit
        for c in q[-2::-1]:
            a = h_combine(h_times(a, b), c, unit)
        aug.append(h_aug(a))
    return aug


def h_sturm(f, a, b):
    seq = [f, h_der(f)]
    while len(seq[-1]) > 1:
        s, t = seq[-2][:], seq[-1]
        while len(s) >= len(t):
            q = HQ(s[-1], t[-1])
            for i in range(1, len(t)+1):
                s[-i] -= q*t[-i]
            h_trim(s)
        need(bool(s), "Sturm multiple root")
        den = lcm(*(x.denominator for x in s))
        seq.append([h_exact(-x*den) for x in s])

    def changes(t):
        vals = [h_eval(g, t) for g in seq]
        need(vals[0] != 0, "Sturm endpoint")
        signs = [v > 0 for v in vals if v]
        return sum(i != j for i, j in zip(signs, signs[1:]))

    return changes(a)-changes(b)


def h_fields(p, data):
    certs = {
        (157, 5): (24217, {2:(5,), 149:(1,1,1,2)}),
        (157, 7): (390366232, {3:(7,), 5:(2,5)}),
        (193, 8): (1376335366973, {3:(8,), 31:(1,7), 941:(1,1,1,1,1,1,2)}),
    }
    for d, _, _, _, C, _ in data:
        if (p, d) not in certs:
            continue
        f = C[2]
        D, tests = certs[p, d]
        need(h_disc(f) == D and all(h_prime(r) and h_dedekind(f, r) == t for r, t in tests.items()),
             "discriminant or Frobenius")
        g = h_mul(f, [c*((-1)**j) for j, c in enumerate(f)])
        need(not any(g[1::2]), "odd term")
        squared = [((-1)**d)*x for x in g[::2]]
        need(h_sturm(squared, 0, 8) == h_sturm(f, -8, 8) == d, "Ramanujan")
        print("field", p, "T2", f, "disc", h_factor(D), "Frob", tests,
              "S", d, factorial(d), "Sturm squared,positive", d, h_sturm(f, 0, 8))
        if d == 5:
            need(h_factor(D) == {61:1,397:1}, "quintic index")
        if d == 7:
            need(h_factor(D) == {2:3,48795779:1} and (D//4)%4 == 2, "septic index")
        if d == 8:
            need(h_sturm(f, 0, 8) == 4, "octic positive roots")
            need(f == [1,27,-11,-44,21,18,-9,-2,1] and h_eval(f, 3) == 496, "193c")
            first = {}
            for r in range(2, 1500):
                if h_prime(r):
                    typ = h_dedekind(f, r)
                    if typ:
                        first.setdefault(typ, r)
            need(len(first) == 17 and all(first[t] == r for r,t in tests.items()), "octic census")
            # Multiplication by a primitive integer beta in the alpha basis.
            t = [22,-54,-110,165,61,-79,-8,9]
            cols = []
            for _ in range(d):
                cols.append([HQ(x,7) for x in t])
                t = [a-t[-1]*c for a,c in zip([0]+t, f[:-1])]
            beta = h_ch(h_trans(cols))
            disc = h_disc(beta)
            need(disc*49 == D and h_factor(disc) == {103:1,401:1,680059:1}, "maximal octic order")
            z = [0]*(2*d+1)
            for j, c in enumerate(f):
                for k in range(j+1):
                    z[d-j+2*k] += c*comb(j,k)*(2**k)
            need(z[0] == 1 and all(z[2*d-i] == z[i]*(2**(d-i)) for i in range(d+1)), "FE")
            print("193c first", first, "integral generator", beta, "field disc", disc, "Bass", z)


def h_earlier_levels():
    # Prime level, trivial character, weight two. Below 97, g <= (p+1)/12 < 8.
    checked = []
    for p in range(97, 193):
        if not h_prime(p):
            continue
        _, _, W, T = h_edges(p, 3)
        A = T[3] if p == 113 else T[2]
        need(h_times(W, A) == h_times(A, W), "earlier level Fricke sign")
        degrees = []
        fac = []
        for sign in (1, -1):
            inds, K = h_kernel(h_combine(W, -sign, T[1]), len(W))
            if inds:
                group = h_split(h_ch(h_times([A[j] for j in inds], K)))
                fac.extend(group)
                degrees.extend(sorted((len(f)-1)*sign for f in group))
        check = [1]
        for f in fac:
            check = h_mul(check, f)
        need(h_ch(A) == check and len(fac) == len(set(map(tuple, fac))), "earlier splitting")
        need(all(abs(d) != 8 for d in degrees), "earlier octic")
        if p < 157:
            need(sum(abs(d) >= 5 for d in degrees) <= 1, "earlier dual candidate")
        checked.append((p, degrees))
    need(len(checked) == 19, "prior prime count")
    print("earlier levels (degrees signed by Fricke)", checked)


def audit_hecke():
    h_earlier_levels()
    expected = {
        17: [(1,4)], 37: [(-1,1),(1,3)], 41: [(3,10)], 43: [(-1,1),(2,7)],
        47: [(4,23)], 53: [(-1,1),(3,13)], 59: [(5,29)], 61: [(-1,1),(3,5)],
        67: [(1,1),(-2,1),(2,11)], 71: [(3,5),(3,7)], 73: [(1,2),(-2,1),(2,3)],
        79: [(-1,1),(5,13)], 83: [(-1,1),(6,41)], 89: [(-1,1),(1,2),(5,11)],
        97: [(-3,1),(4,8)], 101: [(-1,1),(7,25)], 109: [(1,1),(-3,1),(4,9)],
        113: [(1,2),(2,2),(-3,1),(3,7)], 193: [(-2,1),(-5,1),(8,16)],
        157: [(-5,1),(7,13)]
    }
    scans = {
        71:(1400, (), 204, [5,1]), 73:(700, (), 107, [19,0,10]),
        97:(5000, (727,1487), 753, [2,2]), 109:(1424, (), 213, [41,0,4]),
        113:(600, (1163,), 92, [19,4,0,3])
    }
    for p in H_LEVELS+(157,):
        need(h_prime(p), "not prime")
        idx, B, W, T = h_edges(p)
        data = h_isolate(p, W, T, B)
        split = [(-e*d,m) for d,m,e,*_ in data]
        need(split == expected[p], ("signed factor split", p))
        aug = h_global(p, data, T[2])
        need(aug == [t[1] for t in data], "class number lattice")
        mp = (p-1)//gcd(12,p-1)
        need(prod(aug) == mp and all(m == 1 or e == -1 for _,m,e,*_ in data), "localization")
        for i,(d,m,e,norms,cp,_) in enumerate(data):
            g = gcd(*norms)
            # At higher powers in m, the Hecke order is locally maximal.
            discr_multiple = gcd(*(h_disc(f) for f in cp.values()))
            need(all(a == 1 or discr_multiple % (r*r) != 0
                     for r,a in h_factor(m).items()), "local Hecke order")
            if (p,d) == (157,7):
                n7 = h_eval(cp[7],8)
                need(g == 26 and n7 == 1412567 and gcd(g,n7) == m, "extra two")
                print("157 counterexample", norms, "norm at 7", n7)
            else:
                need(g == m, "three norm claim")
            if (p,d) == (109,4):
                need(gcd(*norms[:2]) == 18, "109 false positive")
            if p == 113:
                print("113 separating T3", cp[3])
            print("level", p, "dim,W,T2,norms,index,augmentation", d,e,cp[2],norms,m,aug[i])
        print("m_p", p, mp)
        if p in (157,193):
            h_fields(p, data)

        if p in scans:
            stop, extras, total, counts = scans[p]
            num, hits = h_wind(p, idx, data, stop, extras)
            need(num == total and list(map(len,hits)) == counts, "twist census")
            need(all(h % m == 0 for (_,m), block in zip(split,hits) for _,h in block), "class divisibility")
            if p == 71:
                need(hits == [[(-119,10),(-671,30),(-739,5),(-1271,40),(-1367,25)],[(-287,14)]], "71 hits")
            if p == 73:
                need(hits[2][:5] == [(-x,3) for x in (31,59,307,331,379)]
                     and not any(h_prime(-a) for a,_ in hits[0]), "73 hits")
            if p == 97:
                need(hits == [[(-727,13),(-1487,37)],[(-2739,16),(-4767,32)]], "97 hits")
            if p == 109:
                need(hits[2] == [(-x,9) for x in (199,367,419,1423)]
                     and {(-8,1),(-67,1)} <= set(hits[0]), "109 hits")
            if p == 113:
                need(hits[3] == [(-71,7),(-431,21),(-1163,7)] and (-123,2) in hits[0]
                     and not any(h_prime(-a) for a,_ in hits[0]), "113 hits")
            print("twists", p, num, hits)


def audit_eichler():
    """Supersingular level coordinates, cyclic lifts and binary CSS certificates."""
    from collections import Counter
    from hashlib import sha256
    from itertools import permutations, product
    from math import comb

    def order(p, q):
        # F_(p^2) element a + b sqrt(d) is stored as a + p*b.
        d = next(t for t in range(2, p) if pow(t, (p - 1) // 2, p) == p - 1)

        def add(*args):
            return sum(i % p for i in args) % p + p * (sum(i // p for i in args) % p)

        def mul(*args):
            v = 1
            for z in args:
                b, a = divmod(v, p)
                f, e = divmod(z, p)
                v = (a * e + d * b * f) % p + p * ((a * f + b * e) % p)
            return v

        def power(x, n):
            y = 1
            while n:
                if n & 1:
                    y = mul(x, y)
                n //= 2
                x = mul(x, x)
            return y

        def inv(x):
            need(x != 0, "zero level-coordinate divisor")
            return power(x, p * p - 2)

        def j(t):
            if q == 3:
                return mul(add(t, 27 % p), power(add(t, 243 % p), 3), power(inv(t), 3))
            u = add(mul(t, t), mul(250 % p, t), 3125 % p)
            return mul(power(u, 3), power(inv(t), 5))

        def hasse_zero(y):
            if y == 0:
                a, b = 0, 1
            elif y == 1728 % p:
                a, b = 1, 0
            else:
                k = mul(y, inv(add(1728 % p, mul(p - 1, y))))
                a, b = mul(3, k), mul(2, k)
            m = (p - 1) // 2
            terms = []
            for i in range(m + 1):
                u = p - 1 - 3 * i
                if 0 <= u <= m - i:
                    terms.append(mul(comb(m, i) * comb(m - i, u) % p,
                                     power(a, u), power(b, m - i - u)))
            return add(*terms) == 0

        ss = [y for y in range(p) if hasse_zero(y)]
        verts = [t for t in range(1, p * p) if j(t) in ss]
        h = len(verts)
        for y in ss:
            size = (q + 1) // (3 if y == 0 else 2 if y == 1728 % p else 1)
            need(sum(j(t) == y for t in verts) == size, "supersingular fibre")
        need(12 * h == (p - 1) * (q + 1), "Eichler mass")
        wp = [verts.index(power(i, p)) for i in verts]
        wq = [verts.index(mul(pow(q, 12 // (q - 1), p), inv(i))) for i in verts]
        # Elementary symmetric functions of t(2 tau), t(tau/2), t((tau+1)/2).
        a, c = (-12, -76) if q == 3 else (-6, 10)
        mat = []
        for t in verts:
            poly = [power(t, 3), mul(t, add(mul(2 * a % p, t), (2 * c - 1 - 4 * a * a) % p)),
                    mul(t, add(mul(p - 1, t), 2 * a % p)), 1]
            row = []
            for u in verts:
                count = 0
                while len(poly) > 1:
                    quot = [poly[-1]]
                    for coeff in poly[-2::-1]:
                        quot.append(add(coeff, mul(quot[-1], u)))
                    if quot[-1]:
                        break
                    count += 1
                    poly = quot[:-1][::-1]
                row.append(count)
            need(poly == [1] and sum(row) == 3, "level T2 roots with multiplicity")
            mat.append(row)
        idx = range(h)

        def preserves(s):
            return all(mat[s[i]][s[jj]] == mat[i][jj] for i in idx for jj in idx)

        need(all(list(col) == row for col, row in zip(zip(*mat), mat)), "T2 symmetry")
        need(all(wp[i] != i and wp[wp[i]] == wq[wq[i]] == i and
                 wp[wq[i]] == wq[wp[i]] for i in idx), "Atkin-Lehner action")
        need(preserves(wp) and preserves(wq), "bad involutions")
        aut = [s for s in permutations(idx) if preserves(s)]
        need(len(aut) == {(13, 3): 2, (13, 5): 4, (17, 5): 4, (19, 3): 12}[p, q],
             "wrong base automorphism order")
        if p in (17, 19):
            need(all(mat[i][i] == 0 and max(mat[i]) == 1 for i in idx), "simple base")
            # Positive definiteness of 8 I - M^2 + J by scaled Schur complements.
            r = [[1 + 8 * (i == b) - sum(x*y for x, y in zip(mat[i], mat[b]))
                  for b in idx] for i in idx]
            while r:
                need(r[0][0] > 0, "Ramanujan gap")
                r = [[r[0][0] * x - v[0] * y for x, y in zip(v[1:], r[0][1:])]
                     for v in r[1:]]
        if p == 19:
            need(all(mat[i][b] == int(i != b and (i // 3 == b // 3 or b == 5 - i))
                     for i in idx for b in idx), "prism identification")
        print("Eichler", (p, q), "SS", ss, "t", verts, "Wp", wp, "Wq", wq,
              "Aut", len(aut), "T2", ["".join(map(str, row)) for row in mat])
        return mat, wp, wq

    def bits(v):
        while v:
            b = v & -v
            yield b.bit_length() - 1
            v ^= b

    def six(rows):
        need(all((r & t).bit_count() <= 1 for i, r in enumerate(rows) for t in rows[:i]),
             "four-cycle in purported girth-six Tanner graph")
        for i, r in enumerate(rows):
            for j, s in enumerate(rows[:i]):
                if r & s:
                    for k, t in enumerate(rows[:j]):
                        if r & t and s & t and not r & s & t:
                            return (i, (r & s).bit_length() - 1, j, (s & t).bit_length() - 1,
                                    k, (r & t).bit_length() - 1)
        raise ValueError("no Tanner six-cycle")

    order(19, 3)
    order(17, 5)
    mat, w, z = order(13, 5)
    klein = [list(range(6)), w, z, [w[i] for i in z]]
    square = set(product((1, 3), (2, 4)))
    need({(s[1], s[2]) for s in klein} == square and
         all(mat[i][j] == 1 for i, j in square) and
         len({(s[1], s[2]) for s in klein[:2]}) == 2, "Klein square orbit")
    # Removing W_5 really allows girth six in the first block alone.
    edges = [[] for _ in mat]
    for i in range(3):
        for j, k in enumerate(mat[i]):
            for _ in range(k):
                t = (0, 0, 2)[len(edges[i])]
                edges[i].append((j, t))
                edges[w[i]].append((w[j], t))
    split_rows = [sum(1 << (3*j + (a+t) % 3) for j, t in row) for row in edges for a in range(3)]
    need(all(r.bit_count() == 3 for r in split_rows), "split lift")
    print("Klein orbit", sorted(square), "W13-only six-cycle", six(split_rows))

    def echelon(rows):
        piv = {}
        for row in rows:
            while row:
                i = row.bit_length() - 1
                if i not in piv:
                    piv[i] = row
                    break
                row ^= piv[i]
        return piv

    def outside(v, piv):
        while v:
            j = v.bit_length() - 1
            if j not in piv:
                return True
            v ^= piv[j]
        return False

    def kernel(rows, n):
        piv = echelon(rows)
        order = sorted(piv)
        for i in range(n):
            if i not in piv:
                v = 1 << i
                for j in order:
                    if (v & piv[j]).bit_count() & 1:
                        v |= 1 << j
                yield v

    def words(basis):
        vals = [0]
        for v in basis:
            vals += [v ^ u for u in vals]
        return vals[1:]

    def translations(shape):
        g = list(product(*(range(c) for c in shape)))
        return [[g.index(tuple((a+b) % d for a, b, d in zip(x, y, shape)))
                 for y in g] for x in g]

    def two_orbit(shape):
        plus = translations(shape)
        n = len(plus)
        counts, screened = Counter(), Counter()
        for i, u in enumerate(plus):
            for j, v in enumerate(plus):
                # Translations and swapping the two halves act transitively.
                first = 1 ^ (1 << i) ^ (1 << (n+j))
                clean = first.bit_count() == 3 and all(
                    (first & ((1 << (side+t)) ^ (1 << (side+u[t])) ^
                              (1 << (n-side+v[t])))).bit_count() <= 1
                    for side in (0, n) for t in range(n) if side or t)
                need(clean == (u[i] != 0 and v[j] not in (0, i, u[i])),
                     "direct four-cycle screen")
                # Eliminate y. The equations on x have just three terms.
                sys = [(1 << t) ^ (1 << a) ^ (1 << b)
                       for t, (a, b) in enumerate(zip(plus[u[i]], plus[v[j]]))]
                nu = n - len(echelon(sys))
                if nu == 0:
                    continue
                # The minimum is realized in one coset of <i,j>.
                sub = {0}
                todo = [0]
                while todo:
                    t = todo.pop()
                    for a in (u[t], v[t]):
                        if a not in sub:
                            todo.append(a)
                            sub.add(a)
                basis = []
                for x in kernel(sys + [1 << t for t in range(n) if t not in sub], n):
                    y = sum((((x >> t) ^ (x >> a)) & 1) << b
                            for t, (a, b) in enumerate(zip(u, v)))
                    need(all(((((y >> t) ^ (y >> a) ^ (x >> b)) & 1) == 0)
                             for t, (a, b) in enumerate(zip(u, v))), "orbit elimination")
                    basis.append(x | (y << n))
                need(len(basis) * n == nu * len(sub), "coset dimension")
                d = min(x.bit_count() for x in words(basis))
                counts[nu, d] += 1
                if clean:
                    screened[nu, d] += 1
        print("two-orbit", shape, "nonzero (nullity,d) frequencies", sorted(counts.items()))
        print("two-orbit", shape, "weight three, girth >= 6", sorted(screened.items()))
        return tuple(max((d for nu, d in c if nu == 8), default=0) for c in (counts, screened))

    for shape, target in [((12,), 6), ((2, 6), 6), ((15,), 0), ((18,), 0), ((3, 6), 0),
                          ((24,), 12), ((2, 12), 12), ((2, 2, 6), 0), ((36,), 18),
                          ((2, 18), 18), ((3, 12), 18), ((6, 6), 18)]:
        need(two_orbit(shape) == (target, target), "distance at nullity eight")

    def css(plus, a, b):
        n = len(plus) * len(a)
        x, z = [], [0] * n
        for i in range(len(a)):
            for trans in plus:
                mask = 0
                for side, block in enumerate((a, b)):
                    for j, s in block[i]:
                        t = len(plus) * j + trans[s]
                        mask ^= 1 << (side*n + t)
                        z[t] ^= 1 << ((1-side)*n + len(x))
                x.append(mask)
        need(all(r.bit_count() == 6 for r in x + z) and
             all((r & t).bit_count() % 2 == 0 for r in x for t in z), "CSS checks")
        return x, z

    def light(rows):
        # Enumerate all nonzero kernel words of weight at most six.
        columns = [sum(1 << i for i, r in enumerate(rows) if (r >> j) & 1)
                   for j in range(2 * len(rows))]
        need(all(c.bit_count() == 3 for c in columns), "CSS column weight")
        found = set()

        def extend(mask, parity, available, left):
            if not parity:
                found.add(mask)
            elif left and parity.bit_count() <= 3 * left:
                for j in bits(rows[parity.bit_length() - 1] & available & ~mask):
                    extend(mask | (1 << j), parity ^ columns[j], available, left - 1)

        for j, v in enumerate(columns):
            extend(1 << j, v, -(2 << j), 5)
        return found

    def check_code(x, z, k):
        cycles = []
        for side, dual in ((x, z), (z, x)):
            need(len(echelon(side)) == len(side) - k // 2, "CSS rank")
            cycles.append(six(side))
            need(len(set(dual)) == len(dual) and light(side) == set(dual),
                 "low-weight kernel equals opposite list of checks")
        print("CSS n,k", len(x)*2, k, "six-cycles X,Z", cycles)

    def logical(mate, own, offset):
        coords = [offset + j for j in range(144) if j // 36 in (0, 3)]
        cut = [sum(((r >> j) & 1) << i for i, j in enumerate(coords)) for r in mate]
        basis = list(kernel(cut, 72))
        piv = echelon(own)
        need(len(basis) == 8, "local nullity")
        all_words = [sum(1 << coords[i] for i in bits(v)) for v in words(basis)]
        survivors = [v for v in all_words if outside(v, piv)]
        need(len(survivors) == 252 and min(t.bit_count() for t in all_words) == 18,
             "incorrect projected minimum")
        witness = min(survivors, key=int.bit_count)
        need(witness.bit_count() == 18 and all((witness & r).bit_count() % 2 == 0 for r in mate),
             "logical syndrome")
        return list(bits(witness))

    def triangles(rows):
        # Diagonal of the cube of the check-intersection graph adjacency.
        nbr = [sum(1 << j for j, t in enumerate(rows) if r != t and r & t) for r in rows]
        return {sum((u & nbr[j]).bit_count() for j in bits(u)) for u in nbr}

    def aut(x, z, shape):
        # Colored graph with qubits, X checks and Z checks. Pin one X check.
        supports = [list(bits(r)) for r in x + z]
        adj = [[288 + i for i, s in enumerate(supports) if j in s] for j in range(288)] + supports
        base = [0]*288 + [1]*144 + [2]*144
        colors = []
        for pin in range(288, 432, 36):
            c = base[:]
            c[pin] = 3
            colors.append(c)
        for _ in range(10):
            ids = {}
            colors = [[ids.setdefault((a, tuple(sorted(c[j] for j in nbr))), len(ids))
                       for a, nbr in zip(c, adj)] for c in colors]
        origin = colors[0]
        need(len(set(origin)) == 576, "pin stabilizer")
        reps = []
        for c in colors:
            if sorted(c) == sorted(origin):
                s = [c.index(t) for t in origin]
                if all(base[i] == base[s[i]] and
                       sorted(s[j] for j in nbr) == sorted(adj[s[i]]) for i, nbr in enumerate(adj)):
                    reps.append(s)
        a = 36 * len(reps)
        if shape == (6, 6):
            need(a == 144, "qubit automorphism order")
            s = reps[1]
            tr = [i - i % 6 + (i + 1) % 6 for i in range(576)]
            need(any(s[tr[i]] != tr[s[i]] for i in range(288)), "noncommuting qubit actions")
            # Positive certificate of a bicycle over a nonabelian group.
            group = {}
            for shift in translations(shape):
                for rep in reps:
                    g = [36 * (j // 36) + shift[j % 36] for j in rep]
                    group[g[288]-288] = g
            need(len(group) == 144 and all({g[r] for g in group.values()} ==
                 set(range(start, start+144)) for r, start in ((0, 0), (150, 144),
                 (288, 288), (438, 432))), "four regular actions")
            u, v = (97, 109, 117), (23, 30, 119)
            def products(c, d):
                return sorted(group[i][group[j][288]]-288 for i in c for j in d)
            need(products(u, v) == products(v, u), "group-ring commutation")
            for g in group.values():
                rx = [g[group[i][0]] for i in u] + [g[group[j][150]] for j in v]
                rz = [g[group[j].index(0)] for j in v] + [g[group[i].index(150)] for i in u]
                need(sorted(rx) == supports[g[288]-288] and sorted(rz) == supports[g[438]-288],
                     "nonabelian bicycle check supports")
        else:
            need(a == 72, "qubit automorphism order")
        print("permutation Aut", shape, a, "X0 image representatives", [s[288]-288 for s in reps])

    mat, wp, _ = order(13, 3)
    label = [1, 0, 3, 2]
    w = [label.index(wp[i]) for i in label]
    for shape, data, uv in [((6, 6), (1, 1, 9, 10, 13, 30), (29, 17)),
                            ((2, 18), (16, 12, 11, 31, 17, 21), (34, 23))]:
        shifts = iter(data)
        a = [[] for _ in label]
        for i in (0, 1):
            for j in range(4):
                for _ in range(mat[label[i]][label[j]]):
                    s = next(shifts)
                    a[i].append((j, s))
                    a[w[i]].append((w[j], s))
        b = [[(i, 0), (i, uv[0]), (w[i], uv[1])] for i in range(4)]
        x, z = css(translations(shape), a, b)
        if shape == (6, 6):
            raw = " ".join(str(j) for r in x + z for j in bits(r)).encode("ascii")
            need(sha256(raw).hexdigest() ==
                 "6ace591709265d42e17b0cd375c4284c94baeafc98ab517b29f1fb1e82615a55",
                 "published 288 supports")
            # With variables first, the supplied witness is a Z-check cycle.
            cycle = ((29, 0), (29, 120), (120, 120), (120, 133), (0, 133), (0, 0))
            need(all(z[i] >> j & 1 for i, j in cycle) and not all(x[i] >> j & 1 for i, j in cycle),
                 "published cycle side")
        check_code(x, z, 12)
        print(shape, "logical X", logical(z, x, 0), "logical Z", logical(x, z, 144))
        aut(x, z, shape)
        need(triangles(x) == triangles(z) == {18}, "lift check intersections")

    ibmx, ibmz = css(translations((12, 12)), [[(0, 36), (0, 2), (0, 7)]],
                     [[(0, 3), (0, 12), (0, 24)]])
    print("Two-Gross comparison")
    check_code(ibmx, ibmz, 12)
    need(triangles(ibmx) == triangles(ibmz) == {24}, "BB check intersections")
    print("check intersection cubic diagonals 18 vs 24")

    divs = [d for d in range(1, 46) if 45 % d == 0]
    need(divs == [1, 3, 5, 9, 15, 45] and all(d % 2 for d in divs), "odd divisors")
    for h in (3, 5):
        rows = [r for r in product(range(4), repeat=h) if sum(r) == 3 and r[0] != 3
                and all(r[j] == r[-j] for j in range(h))]
        need(len(rows) == h // 2 and all(r[0] == 1 for r in rows), "forced circulants")
        print("Cayley first rows", h, rows)

    # A fixed-point-free element of composite order need not be transitive.
    pi = (1, 0, 3, 4, 2)
    counter = [[int((i < 2) != (j < 2) or i == j >= 2) for j in range(5)] for i in range(5)]
    need(all(pi[i] != i and sum(counter[i]) == 3 and
             all(counter[pi[i]][pi[j]] == counter[i][j] for j in range(5)) for i in range(5))
         and len({counter[i][i] for i in range(5)}) == 2, "nontransitive FPF counterexample")
    print("order-six FPF on five vertices, non-Cayley", pi)

    # A genuine boundary example with an order-three permutation on nine vertices.
    def rot(v, i):
        return 3 * (v // 3) + (v + i) % 3

    proto = [[(0, 3), (3, 4), (6, 3)], [(0, 2), (4, 4), (5, 2)], [(0, 1), (7, 3), (8, 1)]]
    a = [[(rot(v, i), s) for v, s in proto[i // 3]] for i in range(9)]
    b = [[(i, 0), (rot(i, 1), 1), (rot(i, 1), 4)] for i in range(9)]
    x, z = css(translations((5,)), a, b)
    check_code(x, z, 8)
    for mate, own, supp in [(x, z, (0, 8, 25, 40, 46, 47, 49, 50)),
                            (z, x, (0, 1, 2, 4, 7, 9, 10, 11))]:
        v = sum(1 << i for i in supp)
        need(v.bit_count() == 8 and all((v & t).bit_count() % 2 == 0 for t in mate)
             and outside(v, echelon(own)), "length-90 logical")
    print("nine vertices over C5 exact dX=dZ=8")


def audit_cfi():
    """Enumerate uncolored graph automorphisms and exact binary relation closures."""
    from itertools import combinations, product
    from collections import Counter

    def bip(a, b):
        return tuple(product(range(a), range(a, a + b)))

    def build(edges, twist=0, subdiv=False):
        size = max(max(e) for e in edges) + 1
        centers = []
        groups = []
        for v in range(size):
            inc = [i for i, e in enumerate(edges) if v in e]
            for bits in product((0, 1), repeat=len(inc)):
                if not sum(bits) % 2:
                    centers.append(dict(zip(inc, bits[::-1])))
                    groups.append(v)
        n = len(centers)
        labels = groups + ([size + i for i in range(len(edges)) for _ in (0, 1)] if subdiv else [])
        adj = [0] * len(labels)

        def connect(x, y):
            adj[x] |= 1 << y
            adj[y] |= 1 << x

        if subdiv:
            for x, pattern in enumerate(centers):
                for e, z in pattern.items():
                    flip = twist if e == 0 and groups[x] == edges[0][1] else 0
                    connect(x, n + 2 * e + (z ^ flip))
        else:
            for x, y in combinations(range(n), 2):
                if groups[x] != groups[y]:
                    for e in centers[x].keys() & centers[y].keys():
                        if centers[x][e] ^ centers[y][e] == (twist if e == 0 else 0):
                            connect(x, y)
        return tuple(adj), tuple(labels)

    octa = tuple(e for e in combinations(range(6), 2) if sum(e) != 5)
    square = ((0, 1), (1, 2), (2, 3), (3, 0))
    wheel = bip(1, 4) + tuple((x + 1, y + 1) for x, y in square)
    cube = tuple((a, b) for a, b in combinations(range(8), 2) if (a ^ b).bit_count() == 1)
    controls = {
        "C4": square,
        "K23": bip(2, 3),
        "K24": bip(2, 4),
        "W4": wheel,
        "K33": bip(3, 3),
        "K34": bip(3, 4),
        "Q3": cube,
    }

    def bit_ids(mask):
        while mask:
            bit = mask & -mask
            yield bit.bit_length() - 1
            mask -= bit

    def aut(A, prescribed=()):
        # Exact stabilizer chain on an uncolored graph. A state pairs
        # two ordered partitions representing allowed domain/image cells.
        n = len(A)

        def refine(state):
            while True:
                if len(state) == n:
                    return state
                for U, V in state:
                    update = []
                    for X, Y in state:
                        if X & (X - 1) == 0:
                            update.append((X, Y))
                            continue
                        pieces = {}
                        for j, T, N in ((0, X, U), (1, Y, V)):
                            for x in bit_ids(T):
                                pieces.setdefault((A[x] & N).bit_count(), [0, 0])[j] |= 1 << x
                        for u, v in pieces.values():
                            if u.bit_count() != v.bit_count():
                                return None
                            update.append((u, v))
                    if len(update) != len(state):
                        state = update
                        break
                else:
                    return state

        def choose(state):
            return min(
                (pair for pair in state if pair[0].bit_count() > 1),
                key=lambda pair: pair[0].bit_count(),
            )

        def pin(state, pair, x, y):
            U, V = pair
            return refine(
                [(1 << x, 1 << y), (U ^ (1 << x), V ^ (1 << y))] + [p for p in state if p != pair]
            )

        def complete(state):
            if not state:
                return None
            if len(state) == n:
                f = [0] * n
                for U, V in state:
                    f[U.bit_length() - 1] = V.bit_length() - 1
                if all(sum(1 << f[y] for y in bit_ids(A[x])) == A[f[x]] for x in range(n)):
                    return tuple(f)
                return None
            pair = choose(state)
            x = next(bit_ids(pair[0]))
            for y in bit_ids(pair[1]):
                w = complete(pin(state, pair, x, y))
                if w is not None:
                    return w
            return None

        generators = []

        def stabilizer(state):
            if len(state) == n:
                return 1
            pair = choose(state)
            x = next(bit_ids(pair[0]))
            size = stabilizer(pin(state, pair, x, x))

            def close(points):
                todo = list(points)
                for k in todo:
                    for h in generators:
                        if h[k] not in points:
                            todo.append(h[k])
                            points.add(h[k])

            orbit, excluded = {x}, set()
            for y in bit_ids(pair[1]):
                if y in orbit or y in excluded:
                    continue
                w = complete(pin(state, pair, x, y))
                if w is None:
                    excluded.add(y)
                    close(excluded)
                else:
                    generators.append(w)
                    close(orbit)
            need(orbit.isdisjoint(excluded), "automorphism orbit contradiction")
            return size * len(orbit)

        allbits = (1 << n) - 1
        if prescribed:
            used = sum(1 << x for x, y in prescribed)
            images = sum(1 << y for x, y in prescribed)
            anchors = [(1 << x, 1 << y) for x, y in prescribed]
            return complete(refine(anchors + [(allbits ^ used, allbits ^ images)]))
        return stabilizer(refine([(allbits, allbits)])), generators

    def orbit_parts(n, k, generators):
        # All injective ordered k-tuples. Coordinates are distinguished.
        from itertools import permutations

        seen = set()
        reps = {}
        for root in permutations(range(n), k):
            if root in seen:
                continue
            seen.add(root)
            queue = [root]
            for seq in queue:
                for f in generators:
                    nxt = tuple(f[x] for x in seq)
                    if nxt not in seen:
                        queue.append(nxt)
                        seen.add(nxt)
            reps[root] = len(queue)
        return reps

    def compare(A, p, B, q, counting=False, identity=False):
        from operator import add

        n = len(A)
        need(n == len(B) and len(p) == len(q), "comparison arity")
        identity = counting or identity

        # Flat row-major colors. Only pinned elements have named atoms.
        def start(M, pins):
            table = [int((r >> j) & 1) for r in M for j in range(n)]
            if identity:
                table[:: n + 1] = [2] * n
            for i, u in enumerate(pins, 3):
                table[(n + 1) * u] = i
            return table

        def refine(t):
            stride = 1 << (n * n).bit_length()
            left = [x * stride for x in t]
            rows = [left[i : i + n] for i in range(0, n * n, n)]
            cols = [t[i::n] for i in range(n)]
            if counting:
                signatures = [
                    (z, tuple(sorted(map(add, row, col))))
                    for i, row in enumerate(rows)
                    for z, col in zip(t[i * n : (i + 1) * n], cols)
                ]
            else:
                signatures = [
                    (z, frozenset(map(add, row, col)))
                    for i, row in enumerate(rows)
                    for z, col in zip(t[i * n : (i + 1) * n], cols)
                ]
            return signatures

        a, b = start(A, p), start(B, q)

        def profile(t):
            return Counter(t) if counting else set(t)

        aa, bb = profile(a), profile(b)
        if aa != bb:
            return False, 0, len(aa), len(bb)
        rounds = 0
        while True:
            rounds += 1
            u, v = refine(a), refine(b)
            c, d = profile(u), profile(v)
            if c != d:
                return False, rounds, len(c), len(d)
            if len(c) == len(aa):
                return True, rounds, len(c), len(d)
            code = {s: j for j, s in enumerate(dict.fromkeys(u))}
            a, b = [code[s] for s in u], [code[s] for s in v]
            aa = c

    def rank(A):
        basis = {}
        for x in A:
            while x:
                j = x.bit_length()
                if j not in basis:
                    basis[j] = x
                    break
                x ^= basis[j]
        return len(basis)

    def verify_perm(A, f):
        need(f is not None and sorted(f) == list(range(len(A))), "CFI bijection")
        for x, y in combinations(range(len(A)), 2):
            need(((A[x] >> y) & 1) == ((A[f[x]] >> f[y]) & 1), "CFI adjacency")

    def census(name, A, labels, expected):
        size, gen = aut(A)
        for f in gen:
            verify_perm(A, f)
        # Orbit of the entire partition as an unlabeled set of blocks.
        initial = frozenset(frozenset(x for x, b in enumerate(labels) if b == i) for i in set(labels))
        orbit = [initial]
        found = set(orbit)
        for partition in orbit:
            for f in gen:
                new = frozenset(frozenset(f[x] for x in block) for block in partition)
                if new not in found:
                    orbit.append(new)
                    found.add(new)
        preserving, remainder = divmod(size, len(orbit))
        need(remainder == 0 and (size, preserving) == expected, "partition stabilizer " + name)
        print(
            "CFI", name, "vertices/aut/preserving/mixing", len(A), size, preserving, size - preserving
        )
        return gen

    totals = {
        "C4": (128, 16),
        "K23": (384, 48),
        "K24": (49152, 384),
        "W4": (128, 128),
        "K33": (1152, 1152),
        "K34": (9216, 9216),
        "Q3": (23040, 1536),
    }
    for name, edges in controls.items():
        A, g = build(edges)
        census(name, A, g, totals[name])
        if name in ("C4", "K23", "K24"):
            y = g.index(2 if name == "C4" else 1)
            f = list(range(len(A)))
            f[0], f[y] = y, 0
            verify_perm(A, f)
            need(A[0] == A[y] and g[f[0]] != g[f[1]], "mixing twin swap")
            print("CFI", name, "twin transposition", 0, y)
        if name == "Q3":
            need(len(A) == len(set(A)), "Q3 expanded twins")
            # Lexicographic edge order on the base.
            f = aut(A, ((0, 0), (1, 25)))
            verify_perm(A, f)
            need(
                g[f[0]] != g[f[1]] and all(f[f[x]] == x for x in range(len(A))), "Q3 twin-free mixer"
            )
            print("CFI Q3 involution", f)

    def separates(A, p, B, pairs):
        # p must defeat every reply. The caller has computed the complete
        # partition of B's ordered pairs under verified permutations.
        rounds = Counter()
        for q in pairs:
            tied, r, _, _ = compare(A, p, B, q)
            need(not tied, ("bare separation", p, q))
            rounds[r] += pairs[q]
        need(sum(rounds.values()) == len(B) * (len(B) - 1), "reply count")
        return sorted(rounds.items())

    for name, edges, aut0, preserving in (
        ("Oct", octa, 18432, 6144),
        ("K44", bip(4, 4), 20643840, 589824),
        ("Sub", bip(4, 4), 589824, 589824),
    ):
        A, g = build(edges, 0, name == "Sub")
        B, h = build(edges, 1, name == "Sub")
        n = len(A)
        need(g == h and n == {"Oct": 48, "K44": 64, "Sub": 96}[name], "CFI labeling")
        need(len(set(A)) == len(set(B)) == n, "CFI repeated neighborhoods")
        ga = census(name + "^0", A, g, (aut0, preserving))
        gb = census(name + "^1", B, h, (preserving, preserving))
        singles = {(0,): 64, (64,): 32} if name == "Sub" else {(0,): n}
        for gs in (ga, gb):
            need(orbit_parts(n, 1, gs) == singles, "vertex orbits")
        for pin in [()] + list(singles):
            need(compare(A, pin, B, pin, counting=True)[0], "CFI fewer than two pins")
        pa, pb = orbit_parts(n, 2, ga), orbit_parts(n, 2, gb)
        print("CFI", name, "pair orbit sizes", list(pa.values()), list(pb.values()))
        w = (0, 40 if name == "Oct" else 8)
        print("CFI", name, "1 to 0 bare", w, separates(B, w, A, pa))
        if name == "Sub":
            need(len(pa) == len(pb) == 14, "subdivision reply classes")
            print("CFI", name, "0 to 1 bare", w, separates(A, w, B, pb))
            continue

        pins = w if name == "Oct" else (0, 8, 16, 24)
        reply = tuple(range(len(pins)))
        f = aut(A, tuple(zip(pins, reply)))
        verify_perm(A, f)
        need(tuple(f[x] for x in pins) == reply, "gadget collapse")
        print("CFI", name, "collapse map", f)
        t = compare(A, w, B, (0, 1), counting=True)
        u = compare(A, (0, 1), B, w, counting=True)
        v = compare(A, (0, 1), B, w)
        print("CFI", name, "forward/reverse counting, reverse bare", t, u, v)
        if name == "Oct":
            need(t == (True, 5, 209, 209) and u == v == (False, 3, 181, 189), "Oct comparison")
            print("CFI Oct 0 to 1 bare adjacent", (0, 8), separates(A, (0, 8), B, pb))
            continue
        need(
            t == (True, 4, 101, 101) and u == (False, 3, 101, 103) and v == (False, 4, 101, 130),
            "K44 comparison",
        )
        need((rank(A), rank(B)) == (12, 14), "K44 binary ranks")
        print("CFI K44 binary ranks", rank(A), rank(B))
        need(pa == {(0, 1): 1920, (0, 7): 64, (0, 32): 1024, (0, 33): 1024}, "K44 pairs")

        def answer(p):
            return tuple((x ^ 1) if g[x] == 4 else x for x in p)

        for p, card in pa.items():
            q = answer(p)
            result = compare(A, p, B, q, counting=True)
            need(result[0] and compare(A, p, B, q, identity=True)[0], "K44 forward pair")
            print("CFI K44 blind", card, p, q, result)
        # A stronger lower bound. The same response works on every orbit
        # representative of ordered triples, including both-side triples.
        triples = orbit_parts(n, 3, ga)
        need(len(triples) == 22 and sum(triples.values()) == 249984, "K44 triples")
        for p in triples:
            need(compare(A, p, B, answer(p), counting=True)[0], ("K44 triple", p))
        need(compare(A, pins, B, reply, counting=True) == (True, 4, 329, 329), "K44 four collapse")

        # In B every pair from different gadgets on the same side belongs
        # to w's orbit, already proved impossible as a two-pin reply.
        need(
            pb[w]
            == sum(g[x] != g[y] and x // 32 == y // 32 for x in range(n) for y in range(n))
            == 1536,
            "K44 pair class",
        )
        for f in gb:
            need(
                all(f[x] // 32 == f[side] // 32 for side in (0, 32) for x in range(side, side + 32)),
                "K44 sides",
            )
        path = (0, 1, 32, 48)

        def rectangle(M, p):
            a, b, c, d = p
            return sum((M[x] >> y) & 1 for x in (a, b) for y in (c, d))

        need(
            rectangle(A, path) == 3 and not (A[0] >> 1) & 1 and not (A[32] >> 48) & 1,
            "K44 induced path",
        )
        for a in range(0, 32, 8):
            for b in range(32, 64, 8):
                for x, y in product(
                    combinations(range(a, a + 8), 2), combinations(range(b, b + 8), 2)
                ):
                    need(rectangle(B, x + y) % 2 == 0, "K44 rectangle parity")
        print("CFI K44 all 249984 triples blind, forward minimum 4 via", path)


if __name__ == "__main__":
    audit_arcs()
    audit_hecke()
    audit_eichler()
    audit_cfi()
    print("ALL_CHECKS_PASSED")
