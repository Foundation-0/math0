#!/usr/bin/env python3
"""Exact circular Costas and undirected cycle checks. Python 3.10+, no inputs."""

from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from math import comb, factorial, gcd, isqrt, prod
import json


def require(condition, reason):
    if not condition:
        raise RuntimeError(reason)


TRAPS = []


def trap(label, detected):
    require(detected, "mutation escaped: " + label)
    TRAPS.append(label)


def factors(n):
    result = Counter()
    for d in range(2, isqrt(n) + 1):
        while n % d == 0:
            n //= d
            result[d] += 1
    if n > 1:
        result[n] += 1
    return result


def order(a, p):
    require(a % p != 0, "order of zero")
    t = p - 1
    for q in factors(t):
        while t % q == 0 and pow(a, t // q, p) == 1:
            t //= q
    require(pow(a, t, p) == 1, "bad order")
    return t


def chi(x, p):
    return (0 if x % p == 0 else
            1 if pow(x, (p - 1) // 2, p) == 1 else -1)


def square(n):
    return isqrt(n) ** 2 == n


def sieve_checks():
    counts = [Counter(), Counter()]
    old, binary, conjugate, mixed, survivors = [], [], [], [], []
    for m in range(9, 2002, 2):
        fac = factors(m)
        if fac == {m: 1}:
            continue
        if square(m):
            case = "B"
            r = isqrt(m)
            require(2 ** len(fac) - 1 < 3 ** len(fac) <= r, "square bound")
        elif len(fac) > 1:
            case = "A"
            require(any(not square(m // p) for p in fac), "square classes")
        else:
            case = "C"
            p, = fac
            k = fac[p] // 2
            require(k >= 1 and m == p ** (2 * k + 1), "odd power")
        counts[1][case] += 1
        if m > 500:
            continue
        counts[0][case] += 1
        sc = any(q != p and e % 2 and order(q, p) % 2 == 0
                 for p in fac for q, e in fac.items())
        eta = (-1) ** ((m - 1) // 2)
        sign2 = (-1) ** ((m * m - 1) // 8)
        def incompatible(p):
            t = order(2, p)
            return sign2 ** t != 1 or (t % 2 == 0 and sign2 ** (t // 2) != eta)
        f2 = any(incompatible(p) for p in fac)
        if sc or len(fac) == 1:
            old.append(m)
        if f2:
            binary.append(m)
        if sc:
            conjugate.append(m)
        if sc or f2:
            mixed.append(m)
        elif not square(m):
            survivors.append(m)
    require(counts == [dict(A=141, B=10, C=4), dict(A=672, B=21, C=5)],
            "composite census")
    def sizes(seq):
        return [len(seq), sum(max(factors(m).values()) == 1 for m in seq)]
    rows = list(map(sizes, (old, binary, conjugate, mixed)))
    require(rows == [[137, 102], [99, 76], [125, 102], [138, 109]], "sieve counts")
    require(survivors == [27, 125, 171, 243, 343, 363, 387], "combined survivors")
    trap("single prime divisor can pass", square(63 // 7) and not square(63 // 3))
    trap("binary multiplier alone misses squarefree cases",
         any(m not in binary and max(factors(m).values()) == 1 for m in mixed))
    return dict(through_500=counts[0], through_2001=counts[1],
                prime_power_or_conjugation=rows[0], binary_only=rows[1],
                conjugation_only=rows[2], union=rows[3], after_squares=survivors)


def divide_monic(a, b):
    """Remainder in Z[X], coefficients in ascending order."""
    a = list(a)
    require(b[-1] == 1, "monic divisor required")
    nz = [(i, c) for i, c in enumerate(b) if c]
    for j in range(len(a) - len(b), -1, -1):
        top = a[j + len(b) - 1]
        if top:
            for i, c in nz:
                a[j + i] -= top * c
    return a[:len(b) - 1]


def twisted(p, j, x):
    m = p ** j
    step = m // p
    a = [0] * m
    for u in range(m):
        a[(-x * u) % m] += chi(u, p)
    phi = [int(i % step == 0) for i in range(m - step + 1)]
    return divide_monic(a, phi)


def character_checks():
    solved = []
    for m in range(3, 28, 2):
        h = (m - 1) // 2
        eta = (-1) ** h
        good = []
        for suffix in product((-1, 1), repeat=h - 1):
            half = (1,) + suffix
            eps = (0,) + half + tuple(eta * b for b in half[::-1])
            if sum(eps):
                continue
            if all(sum(eps[x] * eps[(x + t) % m] for x in range(m)) == -1
                   for t in range(1, h + 1)):
                good.append(eps)
        prime = factors(m) == {m: 1}
        expected = [tuple(chi(x, m) for x in range(m))] if prime else []
        require(good == expected, "flat sign vectors")
        if good:
            solved.append(m)
    # Count identity from arbitrary balanced vectors, before symmetry reduction.
    for m in range(3, 16, 2):
        for D in combinations(range(1, m), (m - 1) // 2):
            e = [0] + [1 if i in D else -1 for i in range(1, m)]
            for t in range(1, m):
                c = sum(e[x] * e[(x+t) % m] for x in range(m))
                lam = sum((x+t) % m in D for x in D)
                require(c == 4*lam - m + 2*((t in D) + (m-t in D)), "correlation")
    for p in solved:
        a = [chi(x, p) for x in range(p)]
        b = [0] * (2*p - 1)
        for x, y in product(range(p), repeat=2):
            b[x+y] += a[x] * a[y]
        require(divide_monic(b, [1]*p) == [chi(-1, p)*p]+[0]*(p-2), "Gauss square")
        for x in range(1, p):
            require(twisted(p, 1, x) == [chi(-x, p)*v for v in divide_monic(a, [1]*p)],
                    "inverse twist")
    tests = 0
    for p, j in [(p, j) for p in (3, 5, 7) for j in (2, 3)] + [(3, 4), (3, 5)]:
        for x in range(1, p ** j):
            if x % p:
                require(not any(twisted(p, j, x)), "unit twist")
                tests += 1
    trap("nonunit twist need not vanish", any(twisted(3, 2, 3)))
    for d in range(1, 501):
        def mu(u):
            f = factors(u)
            return 0 if any(b > 1 for b in f.values()) else (-1)**len(f)
        require(sum(mu(u) for u in range(1, d+1) if d % u == 0) == int(d == 1),
                "Ramanujan recurrence")
    D = {1, 2, 3, 5, 6, 9, 11}
    eps = [0] + [1 if x in D else -1 for x in range(1, 15)]
    trap("constant intersection need not give flat signs",
         {sum((x+t) % 15 in D for x in D) for t in range(1, 15)} == {3}
         and {sum(eps[x]*eps[(x+t) % 15] for x in range(15))
              for t in range(1, 15)} == {-3, -1, 1})
    return dict(flat_mod_sign=solved, unit_twists=tests)


def differences(f, d):
    return [f[(i+d) % len(f)] - x for i, x in enumerate(f)]


def circular(f):
    n = len(f)
    return (n > 0 and sorted(f) == list(range(1, n+1))
            and all(len({x % (n+1) for x in differences(f, d)}) == n
                    for d in range(1, n)))


def singly(f):
    return all(len(set(differences(f, d))) == len(f) for d in range(1, len(f)))


def paired_search(p):
    """Normalize by scaling, use antipodes only. No quadratic residue filter."""
    n = p-1
    f = [0] * n
    seen = [0] * n
    nodes = [0] * (n//2+1)
    answers = []
    def grow(i):
        nodes[i] += 1
        if 2*i == n:
            require(circular(f), "invalid circular leaf")
            answers.append(tuple(f))
            return
        for x in (range(1, p) if i else (1,)):
            if x in f:
                continue
            edits = []
            ok = True
            for j, value in ((i, x), (i+n//2, p-x)):
                for k, y in enumerate(f):
                    if not y:
                        continue
                    for d, t in (((j-k) % n, (value-y) % p), ((k-j) % n, (y-value) % p)):
                        bit = 1 << t
                        if seen[d] & bit:
                            ok = False
                            break
                        seen[d] |= bit
                        edits.append((d, bit))
                    if not ok:
                        break
                if not ok:
                    break
                f[j] = value
            if ok:
                grow(i+1)
            f[i] = f[i+n//2] = 0
            for d, bit in edits:
                seen[d] ^= bit
    grow(0)
    return sorted(answers), nodes


def check_welch():
    require(circular((1,)), "order one")
    trap("out of range circular input", not circular((2, 3)) and not circular(()))
    trap("even moduli", all(not circular(f) for m in (4, 6)
                            for f in permutations(range(1, m))))
    f = (1, 3, 2, 5, 4, 6)
    trap("Legendre parity alone insufficient",
         all(chi(x, 7) == (-1)**i for i, x in enumerate(f)) and not circular(f))
    table = {}
    for p in (3, 5, 7, 11, 13, 17, 19, 23):
        n = p-1
        found, levels = paired_search(p)
        generators = [g for g in range(1, p) if order(g, p) == n]
        expected = sorted(tuple(pow(g, i, p) for i in range(n)) for g in generators)
        require(found == expected, "normalized Welch census")
        z = generators[0]
        for f in found:
            require(all(chi(x, p) == (-1)**i for i, x in enumerate(f)), "parity")
            first = []
            for d in range(n):
                row = [pow(z, d*i, p) for i in range(n)]
                support = [j for j in range(n)
                           if sum(pow(x, j, p)*w for x, w in zip(f, row)) % p]
                require(len(support) == 1, "moment support")
                first.append(support[0])
            require(sorted(first) == list(range(n))
                    and all(first[d]+first[-d] == n for d in range(1, n)), "pivots")
        table[p] = dict(normalized=len(found), labelled=n*len(found), nodes=sum(levels))
    return table


def short_maps():
    counts = {}
    for p in (3,5,7):
        for n in range(2,p):
            hits = 0
            for f in permutations(range(p),n):
                moments = all(sum(pow(x,r,p) for x in differences(f,d)) % p == 0
                              for d in range(1,n) for r in range(1,n))
                a = sum(f)*pow(n,-1,p) % p
                b = (f[0]-a) % p
                form = False
                if b:
                    g = (f[1]-a)*pow(b,-1,p) % p
                    form = bool(g and order(g,p) == n and
                                all((a+b*pow(g,i,p)) % p == y for i,y in enumerate(f)))
                require(moments == form, "short map equivalence")
                hits += moments
            counts[f"{p}/{n}"] = hits
    return counts


def golomb_checks():
    # Express both primitive elements as powers of the validated generator X.
    sizes = {}
    for k, poly in enumerate((7, 11, 19, 37, 67, 137), 2):
        m = (1 << k) - 1
        powers = []
        x = 1
        for _ in range(m):
            powers.append(x)
            x <<= 1
            if x > m:
                x ^= poly
        require(x == 1 and sorted(powers) == list(range(1, m+1)), "field generator")
        log = {v: i for i, v in enumerate(powers)}
        units = [u for u in range(1, m) if gcd(u, m) == 1]
        tested = 0
        for u in units:
            for v in units:
                inv = pow(u, -1, m)
                r = v * inv % m
                pos = [log[1 ^ powers[v*a % m]] * inv % m for a in range(1, m)]
                n = m-1
                require(sorted(pos) == list(range(1, m)), "Golomb permutation")
                steps = [y-x for x, y in zip(pos, pos[1:])]
                require({d % m for d in steps} == set(range(1, m)) - {r}, "step cover")
                if r == 1:
                    require(pos[-1]-pos[0] == -1, "Lempel gap")
                if k == 2:
                    require(len({d % n for d in steps}) == n-1, "boundary")
                else:
                    if (pos[-1] - pos[0]) % n == n//2:
                        require(r in (n//2, n//2+1), "endpoint restriction")
                    if r in (n//2, n//2+1):
                        i, j = pos.index(1), pos.index(n)
                        s = 1 if r == n//2+1 else -1
                        require(i-j == 2*s, "two-step indices")
                        pair = steps[min(i,j):max(i,j)]
                        require(all(d*s < 0 for d in pair)
                                and sum(d % m for d in pair) == 2*r+s, "two-step signs")
                    require(len({d % n for d in steps}) != n-1, "step failure")
                tested += 1
        sizes[m+1] = tested
    return sizes


def collision_checks():
    # Fix the least entry at position zero. Endpoint locking is necessary for SP.
    ans = {}
    for n in (2, 4, 6, 8, 10):
        h = n//2
        cnt = 0
        for rest in permutations(range(2, n)):
            f = (1,) + rest[:h-1] + (n,) + rest[h-1:]
            if not singly(f):
                continue
            cnt += 1
            balance = Counter()
            for d in range(1, n):
                dif = differences(f, d)
                require({1, -1} <= set(dif), "unit displacements")
                hist = Counter(x % (n+1) for x in dif)
                C = {i for i in hist if hist[i] == 2}
                O = set(range(1, n+1)) - hist.keys()
                W = sum(x < 0 for x in dif)
                require(len(C) == len(O) and sum(C)-sum(O) == (n+1)*(W-h), "moment")
                balance.update(C)
                balance.subtract(O)
                if d == h:
                    require(W == h and len(C) % 2 == 0 and n-1 in dif, "half turn")
                else:
                    r = len(C)
                    require(abs((n+1)*(W-h)) <= r*(n-3-r), "improved bound")
            require(not any(balance.values()), "global balance")
        # Count all labeled words via the n rotations.
        ans[n] = n*cnt
    require(ans == {2: 2, 4: 8, 6: 12, 8: 0, 10: 40}, "SP census")
    bad = (1, -1, 8, -3, 9, -2, 3, -6, -5, -4)
    trap("synthetic moment passes but endpoints conflict",
         sum(bad) == 0 and {8, 9} <= set(bad)
         and not any(y-x == 8 and x != 1 and y != 10
                     for x, y in permutations(range(1, 11), 2)))
    one = (1, 10, 8, 5, 6, 2, 9, 4, 3, 7)
    dif = differences(one, 1)
    trap("one injective lag is insufficient",
         len(set(dif)) == 10 and sum(d < 0 for d in dif) == 6 and not singly(one))
    for f, target in [((0, 1, 4, 2, 7, 6, 3, 5), 9),
                      ((0, 1, 6, 4, 8, 2, 9, 13, 3, 12, 11, 5, 7, 10), 27)]:
        n = len(f)
        m = n+1
        a = [0]*3
        for i, v in enumerate(f):
            a[(v+1) % 3] += (-1)**i
        norm = sum(x*x for x in a) - sum(x*y for x,y in combinations(a, 2))
        delta = sum(sum(x % 3 == 0 for x in differences(f,d))-(m//3-1)
                    for d in range(2, n, 2))
        steps = {(f.index(x+1)-f.index(x)) % n for x in range(n-1)}
        trap(f"norm and steps insufficient at order {n}",
             len(steps) == n-1 and f[n//2] == n-1 and not singly(f)
             and delta % 2 == 0 and norm == target == m+3*delta)
    return ans


def stall_checks():
    # Cyclic products in invariant-factor order, including the trivial group.
    def groups(room, prev=1):
        yield ()
        for a in range(max(2, prev), room+1):
            if a % prev == 0:
                for tail in groups(room//a, a):
                    yield (a,) + tail

    by_size = Counter()
    for mods in groups(64):
        n = prod(mods)
        h = prod(gcd(2, a) for a in mods)
        elems = list(product(*(range(a) for a in mods)))
        def torsion(x):
            return all(2*t % a == 0 for t, a in zip(x, mods))
        count = 0
        for x, y in product(elems, repeat=2):
            s = tuple(u+v for u,v in zip(x,y))
            fail = all(any((z+i*u+j*v) % a for z,u,v,a in zip(s,x,y,mods))
                       for i,j in ((1,1), (-1,1), (1,-1)))
            require(fail == (not any(map(torsion, (x,y,s)))), "stall predicate")
            count += fail
        require(count == (n-h)*(n-2*h) and (count == 0) == (n <= 2*h), "stall count")
        if mods == (5,):
            trap("formula holds even with positive stalls", count == 12)
        by_size[n] += 1
    require(len(by_size) == 64 and sum(by_size.values()) == 117, "missing group order")
    return sum(by_size.values())


# Undirected graphs. Each simple path has a fixed first and last vertex.
def paths(n, edges, pair):
    adj = [[] for _ in range(n)]
    for i, (x,y) in enumerate(edges):
        adj[x].append((y, i))
        adj[y].append((x, i))
    start, end = pair

    def visit(x, used, seq):
        for y, i in adj[x]:
            if y == end:
                yield seq+(i,)
            elif not used >> y & 1:
                yield from visit(y, used | (1 << y), seq+(i,))

    return sorted(visit(start, 1 << start, ()), key=len)


ALLOWED = [tuple(v for v in range(5) if not b >> v & 1) for b in range(32)]
# A forbidden sum mask b becomes a forbidden last-summand mask after offset t.
SHIFT = [[sum(((b >> ((v+t) % 5)) & 1) << v for v in range(5))
          for t in range(10)] for b in range(32)]


def weightings(n, edges, scale=False):
    prior = [paths(n, edges[:i], e) for i,e in enumerate(edges)]
    w = [0]*len(edges)

    def rec(i, free):
        if i == len(edges):
            yield tuple(w)
            return
        ban = 0
        for path in prior[i]:
            s = 0
            for j in path:
                s += w[j]
            ban |= 1 << (-s % 5)
            if ban == 31:
                return
        for a in ALLOWED[ban]:
            if free and a > 1:
                break
            w[i] = a
            yield from rec(i+1, free and a == 0)

    yield from rec(0, scale)


def complete(n):
    return tuple((u,v) for v in range(n) for u in range(v))


def induced(n, edges, w):
    val = dict(zip(edges, w))
    a = [3*(val[0,1]+val[0,2]-val[1,2]) % 5]
    a += [(val[0,i]-a[0]) % 5 for i in range(1,n)]
    return all((a[u]+a[v]) % 5 == wt for (u,v),wt in val.items())


def orbit_check():
    result = {}
    for name,n,expected in (("triangle",3,(100,28,7)), ("clique4",4,(3276,220,55)),
                            ("clique5",5,(11300,220,55)), ("clique6",6,(3960,44,11)),
                            ("octahedron",6,(12324,408,102))):
        octa = name == "octahedron"
        edges = tuple((i,j) for i,j in complete(n) if not octa or i//2 != j//2)
        index = {e:i for i,e in enumerate(edges)}
        autos = []
        for pi in permutations(range(n)):
            mapped = [tuple(sorted((pi[x],pi[y]))) for x,y in edges]
            if all(e in index for e in mapped):
                autos.append(tuple(index[e] for e in mapped))
        require(len(autos) == (48 if octa else factorial(n)), "automorphism number")
        rows = set(weightings(n, edges))
        total = len(rows)
        hist = Counter()
        plain = vertex = 0
        while rows:
            w = next(iter(rows))
            orbit = {tuple(w[i] for i in perm) for perm in autos}
            full = {tuple(c*x % 5 for x in v) for v in orbit for c in range(1,5)}
            require(full <= rows and len(full) % len(orbit) == 0, "orbit closure")
            plain += len(full)//len(orbit)
            hist[len(full)] += 1
            if name == "clique6" and induced(n, edges, w):
                vertex += 1
            rows.difference_update(full)
        info = (total, plain, sum(hist.values()))
        require(info == expected, "orbit census " + name)
        result[name] = info
        if name == "clique6":
            require(vertex == 1, "vertex-induced orbits")
        if octa:
            require(hist == {12:1, 24:3, 48:9, 96:55, 192:34}, "orbit sizes")
            trap("omitting global scale changes the count", plain != 102)
            result["octahedron_sizes"] = hist
    return result


def count_cycles(n, edges, w):
    """Independent cycle walk: start at largest vertex, break reversal at its neighbors."""
    require(len(w) == len(edges), "edge count")
    adj = [[] for _ in range(n)]
    for (x,y),a in zip(edges,w):
        adj[x].append((y,a))
        adj[y].append((x,a))
    total = zero = 0
    for start in range(n):
        for first,a in adj[start]:
            if first >= start:
                continue
            stack = [(first, 1 << first, a)]
            while stack:
                x, mask, s = stack.pop()
                for y,b in adj[x]:
                    if y == start and x > first:
                        total += 1
                        zero += (s+b) % 5 == 0
                    elif y < start and not mask >> y & 1:
                        stack.append((y, mask | (1 << y), s+b))
    return total, zero


def sharpness():
    e = complete(7)
    w = (0,0,1,0,1,1,3,3,3,3,3,3,3,3,0,3,3,3,3,0)
    require(e[-1] == (5,6) and count_cycles(7,e[:-1],w) == (847,0)
            and not induced(7,e[:-1],w), "deleted edge witness")
    restored = [count_cycles(7,e,w+(a,))[1] for a in range(5)]
    trap("every restoration closes", restored == [1,12,126,138,48])
    e = complete(5)
    w = (0,0,1,0,1,1,0,1,1,1)
    shift = tuple((c+int(u == 0)) % 5 for (u,v),c in zip(e,w))
    trap("unsigned tree gauge is unsafe",
         count_cycles(5,e,w) == (37,0) and count_cycles(5,e,shift) == (37,12))
    for t, cycles in [(5,3940), (6,15390)]:
        e = [(u,v) for u in range(5) for v in range(5,5+t)]
        require(count_cycles(5+t,e,[int(u<4) for u,v in e]) == (cycles,0),
                "bipartite witness")
        if t == 5:
            trap("removing the exceptional row", count_cycles(10,e,[1]*25)[1] == 1440)
    return restored


def complement_candidates(degrees):
    """Generate to isomorphism, with possible duplicate leaves."""
    n = len(degrees)
    m = [0]*n

    def rec(i):
        if i == n:
            require(tuple(x.bit_count() for x in m) == degrees, "degree mismatch")
            yield tuple(m)
            return
        need = degrees[i]-m[i].bit_count()
        avail = [j for j in range(i+1,n) if m[j].bit_count() < degrees[j]]
        for chosen in combinations(avail, need):
            if i == 0 and degrees[1] < degrees[-1] and 1 not in chosen:
                continue
            # Equal target and identical processed neighborhood: take a prefix.
            if any(j > i+1 and degrees[j-1] == degrees[j] and m[j-1] == m[j]
                   and j-1 not in chosen for j in chosen):
                continue
            for j in chosen:
                m[i] |= 1 << j
                m[j] |= 1 << i
            yield from rec(i+1)
            for j in chosen:
                m[i] ^= 1 << j
                m[j] ^= 1 << i

    yield from rec(0)


@cache
def canonical(h):
    """Maximum triangular adjacency word, one order, number of attaining orders."""
    def rec(cells):
        if not cells:
            return (), (), 1
        top = -1
        choices = []
        for i in cells[0]:
            row = 0
            rest = []
            for cell in cells:
                yes = tuple(j for j in cell if j != i and h[i] >> j & 1)
                no = tuple(j for j in cell if j != i and not h[i] >> j & 1)
                row = ((row << len(yes)) + (1 << len(yes))-1) << len(no)
                if yes:
                    rest.append(yes)
                if no:
                    rest.append(no)
            if row > top:
                top = row
                choices = []
            if row == top:
                choices.append((i,rest))
        children = [(a, (i,)+pi, k) for i,rest in choices for a,pi,k in [rec(rest)]]
        best, pi = max((a,p) for a,p,k in children)
        return (top,)+best, pi, sum(k for a,p,k in children if a == best)

    n = len(h)
    word, pi, aut = rec([tuple(range(n))])
    rebuilt = tuple(sum(((h[pi[i]] >> pi[j]) & 1) << (n-1-j)
                        for j in range(i+1,n)) for i in range(n))
    require(word == rebuilt, "canonical relabelling")
    return word, pi, aut


@cache
def labelled_count(residual):
    """All choices at a fixed labeled vertex. Sorting only reuses the count."""
    if not residual:
        return 1
    d, *tail = residual
    choices = [j for j,a in enumerate(tail) if a]
    return sum(labelled_count(tuple(sorted(a-int(j in S) for j,a in enumerate(tail))))
               for S in combinations(choices,d))


def graph_classes(n, low):
    d = n-7
    t = len(low)
    degrees = low + (d,)*(n-t)
    reps = {}
    raw = 0
    for h in complement_candidates(degrees):
        raw += 1
        word, _, aut = canonical(h)
        reps[word] = h, aut
    # Reserve the required low-low edge and process the low vertices first.
    # The two low degrees are equal; after processing the first there must
    # be no second edge to the other one.
    if t == 2:
        count = 0
        for first in combinations(range(n-2), low[0]-1):
            tail = tuple(d-int(j in first) for j in range(n-2))
            count += labelled_count(tuple(sorted((low[1]-1,)+tail)))
    else:
        count = labelled_count(degrees)
    mass = sum(factorial(n)//aut for _,aut in reps.values())
    require(mass == comb(n,t)*count, "labelled and orbit totals differ")
    return raw, mass, [h for h,aut in reps.values()]


def split_graph(h):
    """Pick a dense induced six-set with connected exterior in the original graph."""
    n = len(h)
    best = None
    for sub in combinations(range(n), 6):
        R = sum(1 << i for i in sub)
        out = ((1 << n)-1) ^ R
        reached = out & -out
        for _ in range(n-7):
            for v in range(n):
                if reached >> v & 1:
                    reached |= out & ~h[v]
        if reached != out:
            continue
        small = tuple(sum(((h[i] >> j) & 1) << k for k,j in enumerate(sub)) for i in sub)
        c, pi, _ = canonical(small)
        edges = tuple((i,j) for i in reversed(range(6)) for j in range(i+1,6)
                      if not c[i] >> (5-j) & 1)
        core = tuple(sub[i] for i in pi)
        ext = tuple(sorted((i for i in range(n) if out >> i & 1),
                           key=lambda v: (h[v] & R).bit_count()))
        rank = (len(edges), tuple(-(h[v] & R).bit_count() for v in ext), c)
        if best is None or rank > best[0]:
            best = rank, edges, core, ext
    require(best is not None, "no eligible six-set")
    _, edges, core, ext = best
    neighbors = tuple(tuple(i for i,u in enumerate(core) if not h[v] >> u & 1)
                      for v in ext)
    outer = tuple((i,j) for i,j in complete(len(ext)) if not h[ext[i]] >> ext[j] & 1)
    require(set().union(*neighbors) == set(range(6)), "missing exterior neighbor")
    all_edges = (edges + tuple((i,x+6) for x,N in enumerate(neighbors) for i in N)
                 + tuple((i+6,j+6) for i,j in outer))
    verts = core+ext
    require(sorted(all_edges) == sorted((u,v) for u,v in complete(n)
                                        if not h[verts[u]] >> verts[v] & 1),
            "partition lost edges")
    return edges, neighbors, outer


@cache
def core_states(edges):
    route = [(i,j,paths(6,edges,(i,j))) for i,j in complete(6)]
    result = []
    for w in weightings(6,edges,scale=True):
        # Bit a means some internal path has weight -a.
        S = [0]*36
        for i in range(6):
            S[7*i] = 1
        for i,j,ps in route:
            b = 0
            for path in ps:
                s = 0
                for e in path:
                    s += w[e]
                b |= 1 << (-s % 5)
                if b == 31:
                    break
            if b == 31:
                break
            S[6*i+j] = S[6*j+i] = b
        else:
            result.append((w, tuple(S)))
    return tuple(result)


@cache
def stars(S, neighbors):
    def grow(prefix):
        if len(prefix) == len(neighbors):
            yield prefix
            return
        i = neighbors[len(prefix)]
        b = 0
        for j,y in prefix:
            b |= SHIFT[S[6*i+j]][y]
        for x in ALLOWED[b]:
            yield from grow(prefix+((i,x),))
    return tuple(grow(()))


def forbidden_between(S, a, b):
    ban = 0
    for i,x in a:
        for j,y in b:
            ban |= SHIFT[S[i*6+j]][x+y]
            if ban == 31:
                return ban
    return ban


def surviving_stars(S, neighbors):
    """Attach every exterior vertex, preserving all labels on the six-set."""
    def grow(prefix, constraints):
        i = len(prefix)
        if i == len(neighbors):
            yield prefix, constraints
            return
        for a in stars(S,neighbors[i]):
            new = []
            for b in prefix:
                forbidden = forbidden_between(S,a,b)
                if forbidden == 31:
                    break
                new.append(forbidden)
            else:
                yield from grow(prefix+(a,), constraints+tuple(new))
    yield from grow((), ())


def outer_solver(t, outer):
    # Schedule each path or cycle when its last edge receives a weight.
    pairs = complete(t)
    checks = [[] for _ in outer]
    for k,pair in enumerate(pairs):
        for p in paths(t,outer,pair):
            checks[max(p)].append((k,p))
    for i,pair in enumerate(outer):
        for p in paths(t,outer[:i],pair):
            checks[i].append((-1,p+(i,)))

    @cache
    def solve(bans):
        require(len(bans) == len(pairs), "path mask count")
        forbid = bans+(1,)  # final bit mask forbids zero on exterior cycles
        def grow(prefix):
            i = len(prefix)
            if i == len(outer):
                yield prefix
                return
            for a in ALLOWED[forbid[pairs.index(outer[i])]]:
                w = prefix+(a,)
                for k,p in checks[i]:
                    if forbid[k] >> (sum(w[e] for e in p) % 5) & 1:
                        break
                else:
                    yield from grow(w)
        return tuple(grow(()))

    return solve


def zero_cycle(n, edges, w):
    """Direct closing walk with no assumptions on how the weighting was obtained."""
    require(len(edges) == len(w), "partial assignment")
    adj = [[] for _ in range(n)]
    for (x,y),a in zip(edges,w):
        adj[x].append((y,a))
        adj[y].append((x,a))

    def visit(x, prev, mask, s):
        for y,a in adj[x]:
            if y == prev:
                continue
            if y == start:
                if (s+a) % 5 == 0:
                    return True
            elif y < start and not mask >> y & 1:
                if visit(y,x,mask | (1 << y),s+a):
                    return True
        return False

    for start in reversed(range(n)):
        if visit(start,-1,1 << start,0):
            return True
    return False


def graph_test(h):
    edges, neighbors, outer = split_graph(h)
    final = outer_solver(len(neighbors),outer)
    core = core_states(edges)
    require(core, "empty prefix list")
    assigned = checked = 0
    tail = tuple((i+6,j+6) for i,j in outer)
    for w,S in core:
        for arms,bans in surviving_stars(S,neighbors):
            assigned += 1
            for labels in final(bans):
                checked += 1
                cross = tuple((j+6,i) for j,a in enumerate(arms) for i,x in a)
                weights = w+tuple(x for a in arms for i,x in a)+labels
                require(zero_cycle(len(h),edges+cross+tail,weights),
                        f"zero-free graph {h} edges {edges+cross+tail} labels {weights}")
    final.cache_clear()
    return len(core), assigned, checked


def graph_checks():
    census = {}
    for n, low, raw_count, types in (
            (7,(),1,1), (8,(),1,1), (9,(),6,4), (9,(0,),4,3), (9,(1,1),3,2),
            (10,(),256,21), (10,(1,),30,20), (10,(1,1),25,6), (10,(2,2),34,24)):
        raw, mass, graphs = graph_classes(n,low)
        require((raw,len(graphs)) == (raw_count,types), "complement census")
        tests = [graph_test(h) for h in graphs]
        sums = [sum(col) for col in zip(*tests)]
        census[f"{n} low={low}"] = dict(types=types, labelled=mass, prefixes=sums[0],
                                        star_sets=sums[1], final_walk_tests=sums[2],
                                        zero_free=0)
    ten = [v for k,v in census.items() if k.startswith("10 ")]
    require([sum(v[k] for v in ten) for k in ("types","labelled","final_walk_tests")]
            == [71,64971795,3356], "order-ten coverage")
    return census


def positive_control():
    # K5 joined to three independent vertices. Core has four clique vertices
    # and two independent vertices. The remaining center and leaf are adjacent.
    E = complete(6)[:-1]
    w = tuple(int(i < 4)+int(j < 4) for i,j in E)
    w = tuple(3*x % 5 for x in w)
    S = dict(core_states(E)).get(w)
    require(S is not None, "positive core lost")
    N = (tuple(range(6)), tuple(range(4)))
    arms = tuple(tuple((i,3*int(i < 4)) for i in a) for a in N)
    options = [b for a,b in surviving_stars(S,N) if a == arms]
    require(len(options) == 1 and (0,) in outer_solver(2, ((0,1),))(options[0]),
            "positive extension lost")
    e = E + tuple((j+6,i) for j,a in enumerate(arms) for i,x in a) + ((6,7),)
    wt = w + tuple(x for a in arms for i,x in a) + (0,)
    require(not zero_cycle(8,e,wt) and count_cycles(8,e,wt)[1] == 0,
            "false cycle in positive control")
    trap("degree five positive control", min(sum(x in edge for edge in e)
                                            for x in range(8)) == 5)


def matrix_rep(A):
    """No exchange of the two parts in canonicalization."""
    return min(tuple(sorted(tuple(c*row[j] % 5 for j in pi) for row in A))
               for pi in permutations(range(len(A[0]))) for c in range(1,5))


def new_rows(A):
    n, m = len(A), len(A[0])
    forbid = [[0]*m for _ in range(m)]

    def visit(start, v, rows, cols, s):
        for i in range(n):
            if rows >> i & 1:
                continue
            for j in range(m):
                if cols >> j & 1:
                    continue
                a = s+A[i][v]+A[i][j]
                if j > start:
                    forbid[start][j] |= 1 << (-a % 5)
                visit(start, j, rows | (1 << i), cols | (1 << j), a)

    for start in range(m):
        visit(start,start,0,1 << start,0)

    def rec(row):
        j = len(row)
        if j == m:
            yield row
            return
        ban = 0
        for i,a in enumerate(row):
            ban |= SHIFT[forbid[i][j]][a]
        for a in ALLOWED[ban]:
            yield from rec(row+(a,))

    yield from rec(())


def bipartite_checks():
    classes = {matrix_rep((row,)) for row in product(range(5),repeat=2)}
    sizes = [len(classes)]
    for _ in range(7):
        nxt = {matrix_rep(A+(row,)) for A in classes for row in new_rows(A)}
        sizes.append(len(nxt))
        classes = {tuple(zip(*A)) for A in nxt}
    require(sizes == [5,35,199,580,413,31,25,3], "bipartite census")
    uniform = ((0,1,1,1,1),)*5
    special = ((0,0,0,0,1),)+((1,1,1,1,0),)*4
    require(nxt == {uniform, tuple(zip(*uniform)), special}, "bipartite forms")
    E = tuple((i,j+5) for i,j in product(range(5),repeat=2))

    def spectra(A):
        w = sum(A, ())
        require(count_cycles(10,E,w) == (3940,0), "matrix witness")
        return {(i,j): {sum(w[k] for k in path) % 5 for path in paths(10,E,(i,j))}
                for i,j in combinations(range(10),2)}

    U, P = spectra(uniform), spectra(special)
    full = set(range(5))
    for i,j in combinations(range(5),2):
        require(U[i,j] == full, "uniform separation")
    for (i,j), vals in P.items():
        special_count = int(i in (0,9)) + int(j in (0,9))
        if i < 5 <= j:
            expect = full if special_count == 1 else full-{4}
        else:
            expect = full-({4} if special_count else {3})
        require(vals == expect, "two-part path spectrum")
    # Exceptional vertices are 0 and 9. Replace both outside paths by edges.
    w = sum(special, ())
    for x,y in ((0,9), (0,6), (2,6), (2,9)):
        # x is paired to row 1, y to column 5.
        extra = ((x,1), (y,5))
        weights = (1 if x == 0 else 2, 1 if y == 9 else 2)
        require(zero_cycle(10,E+extra,w+weights), "outside path closure")
    return sizes


def main():
    out = dict(composites=sieve_checks(), signs=character_checks(), circular=check_welch(),
               golomb_pairs=golomb_checks(), singly=collision_checks(),
               groups=stall_checks(), orbits=orbit_check(), restorations=sharpness(),
               graphs=graph_checks(), bipartite=bipartite_checks())
    out["short_maps"] = short_maps()
    positive_control()
    require(len(TRAPS) >= 5 and len(set(TRAPS)) == len(TRAPS), "trap coverage")
    out.update(status="PASS", traps=TRAPS)
    print(json.dumps(out, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
