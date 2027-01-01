"""verify_higher_clocks.py: exact certificates."""
from fractions import Fraction


def check(test, detail):
    if not test:
        raise RuntimeError(detail)


def power(a, n):
    z = 1
    while n:
        if n & 1:
            z *= a
        a *= a
        n //= 2
    return z


def gcd(a, b):
    while b:
        a, b = b, a % b
    return abs(a)


def grid(ranges):
    if not ranges:
        yield ()
        return
    for x in grid(ranges[:-1]):
        for a in ranges[-1]:
            yield x + (a,)


def mul(x):
    return (x[-1],) + tuple(t + x[-1] for t in x[:-1])


def mod(x, q):
    return tuple(t % q for t in x)


def scale(x, p):
    return tuple(t * p for t in x)


def shift(x, k):
    return (x[0] + k,) + x[1:]


def cycles(d, q):
    seen = set()
    for u in grid([range(q)] * d):
        if u in seen:
            continue
        v, k = u, 0
        while v not in seen:
            seen.add(v)
            v = mod(mul(v), q)
            k += 1
        check(v == u, 'permutation')
        yield u, k
    check(len(seen) == power(q, d), 'coverage')


B = 1 << 512


def isolate(d):
    def f(x):
        return (2 * B - x) * power(x, d) - power(B, d+1)
    l, h = B, 2 * B
    while h - l > 1:
        m = (l + h) // 2
        if f(m) > 0:
            l = m
        else:
            h = m
    check(f(l) > 0 > f(h), 'root')
    w = [B] + [power(l, i) // power(B, i-1) for i in range(1, d)]
    for i in range(1, d):
        check(power(h, i) < (w[i]+64)*power(B, i-1), 'root precision')
    check(B > power(5000000, 4)*1000000000, 'norm separation')
    return w


def contraction(w):
    # Scaled interval columns of A^n. Each pair encloses B times an entry.
    m = len(w)-1
    cols = [[(B*int(i == j),)*2 for i in range(m)] for j in range(m)]
    total = [0]*m
    for _ in range(100):
        total = [s + max(-l, h) for s, (l, h) in zip(total, cols[0])]
        new = []
        for c in cols:
            a, b = c[-1]
            for (l, h), t in zip(c, w[1:]):
                vals = (l*t, h*t, l*(t+64), h*(t+64))
                a -= -(-max(vals)//B)
                b -= min(vals)//B
            new.append([(a, b)] + [(l+c[-1][0], h+c[-1][1]) for l, h in c[:-1]])
        cols = new
    r = max(sum(max(-l, h) for l, h in row) for row in zip(*cols))
    check(r < B and max(total) < 8*(B-r), 'contraction bound')
    return [100000*t//B+1 for t in total], 100000*r//B+1


def value(x, w):
    if max(map(abs, x)) > 10000:
        raise RuntimeError('coefficient bound')
    return sum(i*j for i, j in zip(x, w))


def seeds(u, p, w):
    ranges = [range(a-8*p+(p if not a else 0), 8*p, p) for a in u[1:]]
    for tail in grid(ranges):
        x = (u[0],)+tail
        v = value(x, w)
        k, r = divmod(v, p*B)
        if r:
            yield shift(x, -k*p)
            yield shift(x, -(k+1)*p)


def children(x, p, w):
    y = mul(x)
    v = value(y, w)
    if abs(v) < p*B:
        yield y
    if abs(v) != p*B:
        yield shift(y, -p if v > 0 else p)


def tube(u, p, k, w):
    # One seed section, then k steps per return.
    S = set(seeds(u, p, w))
    while True:
        T = S
        for _ in range(k):
            T = {y for x in T for y in children(x, p, w)}
        if T == S:
            return S
        S = T


def integral(d, w):
    S = tube((0,)*d, 1, 1, w)
    while True:
        T = {x for x in S if any(y in S for y in children(x, 1, w))}
        if S == T:
            return S
        S = T


def counts(d, w, gaps, q):
    def step(x):
        y = mul(x)
        v = value(y, w)
        check(0 <= v < 2*q*B, 'state')
        return shift(y, -q) if v >= q*B else y

    hist = {}
    for u, k in cycles(d, q):
        # Find a periodic base point over this representative.
        x = shift(u, -(value(u, w)//(q*B))*q)
        seen = set()
        while x not in seen:
            seen.add(x)
            for _ in range(k):
                x = step(x)
        S = {x}
        for g in gaps:
            y = tuple(a+q*b for a, b in zip(x, g))
            if 0 <= value(y, w) < q*B:
                S.add(y)
        # Any periodic point in the fibre has its entire return orbit in S.
        while True:
            T = S
            for _ in range(k):
                T = {step(y) for y in T}
            if T == S:
                break
            S = T
        check(bool(S), 'empty fibre')
        hist[len(S)] = hist.get(len(S), 0) + k
        if d == 3 and q == 2 and len(S) > 1:
            check((u, k, sorted(S)) == ((1, 0, 1), 1,
                  [(-3, 0, 1), (1, -2, 1), (1, 2, -1)]), 'triple')
    check(sum(hist.values()) == power(q, d), 'residue counts')
    return sum(i*j for i, j in hist.items()), sorted(hist.items())


def build_gaps(d, p, w, G, reps):
    U, mv = {}, {0: 0}
    H = {p*value(x, w) for x in G if value(x, w) > 0}
    for x in G:
        mv[p*value(x, w)] = p*value(mul(x), w)
    for u, k in reps:
        if u in U:
            continue
        S = tube(u, p, k, w)
        for _ in range(k):
            R = set()
            for x in S:
                v, z = value(x, w), value(mul(x), w)
                R.add(v)
                mv[v], mv[-v] = z, -z
            if u in U:
                check(U[u] == R, 'overlap')
            U[u] = R
            U[mod(scale(u, -1), p)] = {-i for i in R}
            S = {y for x in S for y in children(x, p, w)}
            u = mod(mul(u), p)
    check(all(mv.get(-x) == -v for x, v in mv.items()), 'signed table')
    check(len(U) == power(p, d)-1, 'all directions')
    # Check closure, including the wraparound section for every direction.
    for u, R in U.items():
        V = U[mod(mul(u), p)]
        for x in R:
            z = mv[x]
            check((abs(z) >= p*B or z in V) and
                  z-(p*B if z > 0 else -p*B) in V, 'gap closure')
    return U, H, mv


def configurations(U, H, u, p):
    # The globally least point is zero after translation; its pair is first.
    V = [None]+[U[mod(scale(u, i), p)] for i in range(1, p)]
    S = {(0, h) for h in H}
    widths = [len(S)]
    for i in range(1, p):
        choices = [(z, z+h) for z in V[i] if z > 0 for h in H if z+h in V[i]]
        good = {}
        for j in range(2*i):
            D = V[i-j//2]
            for x in {s[j] for s in S}:
                good[j, x] = {t for t in choices if t[0]-x in D and t[1]-x in D}
        S = {s+t for s in S for t in set.intersection(
            *(good[j, x] for j, x in enumerate(s)))}
        widths.append(len(S))
    return S, widths


def advance(S, H, mv, P):
    T = set()
    for s in S:
        r = tuple(mv[x] for x in s)
        a = sorted(r)
        # Either no cut, or threshold t with r >= t shifted by -P.
        for i, t in enumerate(a):
            if i == 0:
                if a[-1] >= P:
                    continue
                y = r
            else:
                if a[i-1] >= P or a[-1]-t >= P or t <= a[i-1]:
                    continue
                base = min(t, P)
                y = tuple(x-base if x >= t else x+P-base for x in r)
            z = []
            for j in range(0, len(y), 2):
                b, c = y[j], y[j+1]
                if abs(c-b) not in H:
                    break
                z.extend((b, c) if b < c else (c, b))
            else:
                j = z.index(0)
                T.add(tuple(z[j:]+z[:j]))
    return T


def identity(d):
    return tuple(tuple(int(i == j) for j in range(d)) for i in range(d))


def companion(c):
    return tuple(row[1:] + (a,) for row, a in zip(identity(len(c)), c))


def product(A, C, q):
    cols = list(zip(*C))
    return tuple(tuple(sum(x*y for x, y in zip(row, col)) % q
                       for col in cols) for row in A)


def mp(A, n, q):
    Z = identity(len(A))
    while n:
        if n & 1:
            Z = product(Z, A, q)
        A = product(A, A, q)
        n //= 2
    return Z


def rank(A, p):
    rows = [list(row) for row in A]
    r = 0
    for col in range(len(A)):
        for j in range(r, len(A)):
            if rows[j][col] % p:
                rows[r], rows[j] = rows[j], rows[r]
                a = rows[r][col]
                for i in range(r+1, len(A)):
                    b = rows[i][col]
                    rows[i] = [(a*y-b*x) % p for x, y in zip(rows[r], rows[i])]
                r += 1
                break
    return r


def carry(A, n, p):
    Z = mp(A, n, p*p)
    I = identity(len(A))
    check(tuple(mod(row, p) for row in Z) == I, 'order bound')
    W = tuple(tuple((v-e)//p % p for v, e in zip(row, eye))
              for row, eye in zip(Z, I))
    return W, rank(W, p)


def factors(n):
    t = 2
    while t*t <= n:
        if n % t == 0:
            yield t
            while n % t == 0:
                n //= t
        t += 1
    if n > 1:
        yield n


def order(A, bound, p):
    I = identity(len(A))
    n = bound
    for t in factors(bound):
        while n % t == 0 and mp(A, n//t, p) == I:
            n //= t
    check(all(mp(A, n//t, p) != I for t in factors(n)), 'minimality')
    return n


def prime(p):
    return p >= 2 and next(factors(p)) == p


def census():
    # Cubic discriminant for x^3 + a x^2 + b x + c.
    a, b, c = -1, -1, -1
    check(a*a*b*b-4*b*b*b-4*a*a*a*c-27*c*c+18*a*b*c == -44, 'disc')
    A = companion((1, 1, 1))
    stats = {}
    exceptions = {}
    for p in range(2, 2001):
        if not prime(p):
            continue
        roots = [i for i in range(p) if (((i-1)*i-1)*i-1) % p == 0]
        case = 'ram' if 44 % p == 0 else len(roots)
        bound = {'ram': 4 if p == 2 else 110, 0: p*p+p+1, 1: p*p-1, 3: p-1}[case]
        n = order(A, bound, p)
        W, r = carry(A, n, p)
        check(sum(W[i][i] for i in range(3)) % p == 0, 'trace')
        check((mp(A, n, p*p) == identity(3)) == (r == 0), 'lift')
        c = tuple(row[0] for row in W)
        check(gcd_degree((-1, -1, -1, 1), c, p) == 3-r, 'gcd')
        if r < 3:
            check(mp(A, p*n, p*p) == identity(3), 'lifted order')
            exceptions[p] = n, r, c
            print('deficient', p, roots, n, W, r, power(p, 6-r))
        key = (str(case), r)
        stats[key] = stats.get(key, 0)+1
    check(stats == {('0', 3): 98, ('1', 3): 157, ('3', 3): 46,
                    ('ram', 1): 1, ('ram', 2): 1}, 'census')
    check(exceptions == {2: (4, 2, (0, 1, 1)), 11: (110, 1, (10, 2, 4))},
          'exceptions')
    print('census', sum(stats.values()), sorted(stats.items()))


def orbit(a, b, digits):
    k = len(digits)
    N = 0
    for i, v in enumerate(digits):
        N = N*a + v*power(b, i+1)
    D = power(a, k) - power(b, k)
    x = Fraction(N, D)
    out = []
    for v in digits:
        if not 0 <= x < 1:
            return ()
        out.append(x)
        z = x * Fraction(a, b)
        if z.numerator//z.denominator != v:
            return ()
        x = z-v
    check(x == out[0], 'word closure')
    return tuple(out)


def rational():
    a, b = 3722, 2705
    check(gcd(a, b) == 1 and b == 5*541 and prime(541), 'ratio')
    x, den = Fraction(1, 2), 1
    for _ in range(100):
        x = Fraction(a, b)*x
        x -= x.numerator//x.denominator
        den *= b
        check(x.denominator == den, 'escape')
    check([power(a, i)*(a-b)-power(b, i+1) for i in (3, 4)] ==
          [-1100379110809, 50353404332654527], 'minimality')
    for k in range(1, 7):
        total, primitive = 0, []
        for w in grid([range(2)]*k):
            x = orbit(a, b, w)
            if x:
                total += 1
                if len(set(x)) == k and x[0] == min(x):
                    primitive.append((''.join(map(str, w)), x))
        expected = ['0'] if k == 1 else ['0'*(k-1)+'1'] if k >= 5 else []
        check([z[0] for z in primitive] == expected and
              total == (1 if k < 5 else k+1), 'enumeration')
        for word, orbit_points in primitive:
            D = power(a, k)-power(b, k)
            if k > 1:
                check(all(x.denominator == D and x.numerator ==
                          power(a, j)*power(b, k-j) for j, x in enumerate(orbit_points)),
                      'rational certificate')
            print('primitive', word, orbit_points[0].denominator,
                  [x.numerator for x in orbit_points])
        print('fixed', k, total)
    check(gcd(3*2, 5) == 1 and all(any((r*t % 5) % 2 for t in (1, 4))
          for r in range(1, 5)), '3/2 denominator 5 obstruction')
    for a, b in ((3, 2), (7, 3), (3722, 2705)):
        for q in range(2, 60):
            for r in range(1, q):
                if gcd(r, q) != 1:
                    continue
                z = Fraction(a*r, b*q)
                check(z.denominator == (q//gcd(a, q))*(b//gcd(r, b)), 'denominator')
                if gcd(a*b, q) == 1:
                    inv = next(i for i in range(1, q) if b*i % q == 1)
                    t, x = r, Fraction(r, q)
                    for _ in range(q):
                        y = x*Fraction(a, b)
                        x = y - y.numerator//y.denominator
                        if t % b:
                            check(gcd(x.denominator, b) > 1, 'failure')
                            break
                        t = t*a*inv % q
                        check(x == Fraction(t, q), 'residue action')
                        if t == r:
                            break
                    else:
                        raise RuntimeError('residue order')


def gcd_degree(f, g, p):
    def trim(x):
        while x and not x[-1]:
            x.pop()
        return x
    x, y = trim(list(mod(f, p))), trim(list(mod(g, p)))
    while y:
        while len(x) >= len(y):
            x = trim([(y[-1]*a-x[-1]*b) % p for a, b in
                      zip(x, [0]*(len(x)-len(y))+y)])
        x, y = y, x
    return len(x)-1


def metallic():
    for p in range(2, 101):
        if not prime(p):
            continue
        for m in range(3, 41):
            A = companion((-1, m))
            n = order(A, p*(p-1)*(p+1), p)
            W, r = carry(A, n, p)
            D = m*m-4
            if p == 2:
                expected = [2, 2, 1, 0][m % 4]
            elif D % p == 0:
                expected = int(p != 3 or m*m % 9 != 1)
            else:
                e = p-1 if any((i*i-D) % p == 0 for i in range(p)) else p+1
                a, b = 0, 1
                for _ in range(e):
                    a, b = b, (m*b-a) % (p*p)
                expected = 2*int(a != 0)
            check(r == expected, ('metallic', m, p, n, W))
    for m in range(1, 21):
        A = companion((1, m))
        for p in range(2, 51):
            if not prime(p):
                continue
            n = order(A, p*(p-1)*(p+1), p)
            check((carry(A, n, p)[1] == 1) == (p != 2 and (m*m+4) % p == 0),
                  'minus rank one')
    for m, p, n in ((2, 13, 28), (2, 31, 30), (3, 241, 484)):
        A = companion((1, m))
        check(order(A, n, p) == n and carry(A, n, p)[1] == 0, 'minus unit')
    for m, p, n, r in ((4,3,6,1), (8,3,3,0), (3,3,4,2), (9,3,4,0)):
        A = companion((-1, m))
        check(order(A, n, p) == n and carry(A, n, p)[1] == r, 'examples')
    print('metallic ranks checked, 3 <= m <= 40 and primes <= 100; minus witnesses OK')


LOOPS = {
    3: [('010010', '100100'), ('01101011010010010', '10110100101100100')],
    4: [('10100010', '11000100'), ('01110101010', '10011011100')],
    5: [('1101000010', '1110000100'), ('10110111001000010', '11001000110110100')]
}


def words(d):
    g = (0, 2, -1)+(0,)*(d-3)
    for a, b in LOOPS[d]:
        check(len(a) == len(b) and set(a+b) == {'0', '1'}, 'word alphabet')
        for s in (a, b):
            check(s[-1] == '0' and '1'*d not in s and
                  s.count('1') % (d-1) == 0 and
                  d*s.count('1') < (d-1)*len(s), 'loop digits')
        h = g
        for i, j in zip(a, b):
            h = shift(mul(h), int(i)-int(j))
        check(h == g, 'loop closure')
    check(gcd(*(len(a) for a, b in LOOPS[d])) == 1, 'coprime lengths')


DATA = {
    3: (3, 13, (1, 0, 0), [1, 10, 27, 70, 125, 218, 343, 518, 729, 1002, 1341],
        [1, 4, 2], 122, [((1, 0, 0), [4, 6, 6], [0])]),
    4: (5, 312, (3, 0, 1, 0), [1, 26, 89, 286, 625, 1334, 2401, 4186],
        [1, 14, 30, 19, 6, 1], 6975,
        [((1, 0, 0, 0), [14, 145, 605, 1796, 5415], [961, 70, 0]),
         ((4, 1, 0, 0), [14, 126, 382, 657, 1119], [170, 24, 15, 0])]),
    5: (5, 781, (2, 4, 1, 4, 3), [1, 71, 243, 1346, 3125, 7815, 16807, 35168],
        [1, 42, 264, 590, 674, 502, 260, 92, 20, 2], 87887,
        [((0, 2, 0, 4, 4), [42, 361, 1294, 2774, 3440], None)])
}


def certify(d):
    p, k, col, numbers, shapes, ng, tests = DATA[d]
    w = isolate(d)
    G = integral(d, w)
    H = {value(x, w) for x in G if value(x, w) > 0}
    check(G == {scale(x, -1) for x in G}, 'symmetry')
    if d == 3:
        check({x for x in G if value(x, w) > 0} ==
              {(2,-1,0), (1,-2,1), (2,1,-1), (0,2,-1)}, 'four gaps')
    C = [()]
    for count in shapes:
        check(len(C) == count, 'shape counts')
        C = [s+(x,) for s in C for x in H if all(x-y in H for y in s)]
    check(not C, 'shape cutoff')
    print('degree', d, 'bounds', contraction(w), 'shapes', shapes)
    words(d)
    if d == 5:
        pair = [(-5, -16, -6, 16, -4), (-5, 22, 13, -3, -4)]
        check(mod(pair[0], 19) == mod(pair[1], 19) and pair[0] != pair[1], 'odd pair')
        for x in pair:
            y = x
            for _ in range(18):
                check(0 <= value(y, w) < 19*B, 'odd pair interval')
                y = mul(y)
                if value(y, w) >= 19*B:
                    y = shift(y, -19)
            check(x == y, 'odd return')
    for q, target in enumerate(numbers, 1):
        n, hist = counts(d, w, G, q)
        check(n == target, ('count', d, q, n))
        print('q, total, defect, histogram', q, n, n-power(q, d), hist)
    reps = list(cycles(d, p))[1:]
    check(all(t == k for u, t in reps), 'lengths')
    W, r = carry(companion((1,)*d), k, p)
    check(r == d and tuple(row[0] for row in W) == col, 'lift rank')
    print('prime', p, 'nonzero cycles', len(reps), 'length', k, 'W', W)
    covered = set()
    for u, widths, expected in tests:
        for _ in range(k):
            for i in range(1, p):
                covered.add(mod(scale(u, i), p))
            u = mod(mul(u), p)
    check(len(covered) == power(p, d)-1 and (0,)*d not in covered, 'lines')
    U, H, mv = build_gaps(d, p, w, G, reps)
    check(len(H)+sum(map(len, U.values()))//2 == ng, 'positive gaps')
    print('positive gaps', ng)
    for u, widths, expected in tests:
        S, stages = configurations(U, H, u, p)
        check(widths == stages, 'initial configurations')
        L = []
        while S and len(L) < 131:
            S = advance(S, H, mv, p*B)
            L.append(len(S))
        check(not S, 'extinction')
        if expected is None:
            check(len(L) == 131 and L[:3] == [4747, 4394, 5642]
                  and L[-3:] == [8, 2, 0], 'pentanacci')
        else:
            check(L == expected, 'layers')
        print('direction', u, 'widths', widths, 'steps', len(L), 'layers', L)


def box_test(d, w, q, expected):
    # Independent computation of the degree of the functional-graph determinant.
    tails = [range(1-8*q, 8*q)]*(d-1)
    V = set()
    for tail in grid(tails):
        v = value((0,)+tail, w)
        low = -(v//B)
        for i in range(q):
            V.add((low+i,)+tail)
    check(len(V) == q*power(16*q-1, d-1), 'list size')
    edges = {}
    incoming = dict.fromkeys(V, 0)
    for x in V:
        y = mul(x)
        if value(y, w) >= q*B:
            y = shift(y, -q)
        if y in V:
            edges[x] = y
            incoming[y] += 1
    stack = [x for x in V if not incoming[x]]
    while stack:
        x = stack.pop()
        V.remove(x)
        if x in edges:
            y = edges[x]
            incoming[y] -= 1
            if not incoming[y]:
                stack.append(y)
    fibres = {}
    for x in V:
        u = mod(x, q)
        fibres[u] = fibres.get(u, 0)+1
    check(len(fibres) == power(q, d) and len(V) == expected, 'determinant degree')
    for n in range(1, 9):
        M = mp(companion((1,)*d), n, q)
        fixed_res = sum(all((sum(a*b for a, b in zip(row, u))-v) % q == 0
                            for row, v in zip(M, u)) for u in fibres)
        if len(V) == len(fibres):
            total = 0
            for x in V:
                y = x
                for _ in range(n):
                    y = edges[y]
                total += y == x
            check(fixed_res == total, 'age count')


def cross_checks():
    for d, limit in ((3, 4), (4, 2), (5, 1)):
        w = isolate(d)
        for q in range(1, limit+1):
            box_test(d, w, q, DATA[d][3][q-1])
    check(orbit(5, 2, (1,)) == (Fraction(2, 3),), 'missing b')
    check(mp(((-1,),), 2, 8) == ((1,),), 'binary exception')
    for p, n in ((2, 4), (11, 110)):
        A = companion((1, 1, 1))
        W, r = carry(A, n, p)
        kernel = sum(all(sum(x*y for x, y in zip(row, v)) % p == 0
                         for row in W) for v in grid([range(p)]*3))
        check(kernel*power(p, 3) == power(p, 6-r), 'kernel count')
    print('independent finite graph, age and kernel checks OK')


if __name__ == '__main__':
    cross_checks()
    for degree in (3, 4, 5):
        certify(degree)
    census()
    metallic()
    rational()
    print('PASS')
