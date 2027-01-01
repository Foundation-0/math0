"""Exact finite checks for the flag, lattice and measurement theorems."""

from bisect import bisect_left
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, permutations, product
from math import gcd, ceil
from pathlib import Path
import re


counts = Counter()


def check(condition, tag, *data):
    if not condition:
        raise ArithmeticError(tag, data)
    counts[tag] += 1


def control(positive, negative, label):
    if not positive or negative:
        raise ArithmeticError("matched control", label, positive, negative)
    counts["matched"] += 1


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def tr(a):
    return tuple(zip(*a, strict=True))


def mm(a, b):
    return tuple(tuple(dot(row, col) for col in tr(b)) for row in a)


def diag(xs):
    return tuple(tuple(x if i == j else 0 for j in range(len(xs)))
                 for i, x in enumerate(xs))


def eye(n):
    return diag((1,) * n)


def det(a):
    if len(a) == 1:
        return a[0][0]
    return sum((-1) ** i * x * det(tuple(r[:i] + r[i+1:] for r in a[1:]))
               for i, x in enumerate(a[0]) if x)


def reduced(rows, p):
    """Canonical row space over Q for p=0, or over the prime field."""
    if not rows:
        return ()
    a = [list(x % p for x in row) if p else list(map(Q, row)) for row in rows]
    h = 0
    for j in range(len(a[0])):
        k = next((r for r in range(h, len(a)) if a[r][j]), None)
        if k is None:
            continue
        a[h], a[k] = a[k], a[h]
        c = a[h][j]
        if p:
            inv = pow(c, -1, p)
            a[h] = [x * inv % p for x in a[h]]
        else:
            a[h] = [x / c for x in a[h]]
        for i, row in enumerate(a):
            if i != h and row[j]:
                v = [x - row[j] * y for x, y in zip(row, a[h], strict=True)]
                a[i] = [x % p for x in v] if p else v
        h += 1
        if h == len(a):
            break
    return tuple(map(tuple, a[:h]))


def orthogonal(space, n, p):
    pivots = [next(j for j, x in enumerate(r) if x) for r in space]
    basis = []
    for free in set(range(n)) - set(pivots):
        v = [0] * n
        v[free] = 1
        for r, j in zip(space, pivots, strict=True):
            v[j] = -r[free]
        basis.append(v)
    return reduced(basis, p)


def spaces(n, p):
    pool = range(p) if p else range(-1, 2)
    lines = {reduced([v], p) for v in product(pool, repeat=n) if any(v)}
    return sorted(lines | {orthogonal(x, n, p) for x in lines} | {eye(n), ()})


def adapted(flag, p):
    basis, weights = (), ()
    for h in reversed(range(len(flag))):
        for v in flag[h]:
            if len(reduced(basis + (v,), p)) > len(basis):
                basis += (v,)
                weights += (h,)
    return basis, weights


def minor_data(n, p, b, c):
    """Minor supports of the change of basis b in c, before monomial weights."""
    augmented = tuple(x + y for x, y in zip(c, eye(n), strict=True))
    ci = tuple(row[n:] for row in reduced(augmented, p))
    g = mm(b, ci)
    out = []
    for k in range(1, n + 1):
        idx = list(combinations(range(n), k))
        nonzero = []
        for rows, cols in product(idx, repeat=2):
            d = det(tuple(tuple(g[i][j] for j in cols) for i in rows))
            if (d % p if p else d):
                nonzero.append((rows, cols))
        out.append(nonzero)
    return out


def positions(n, p):
    sub = spaces(n, p)
    dim = {(a, b): len(a) + len(b) - len(reduced(a + b, p))
           for a, b in product(sub, repeat=2)}
    flags = [(eye(n), a, b, ()) for a, b in product(sub, repeat=2)
             if dim[a, b] == len(b)]
    flags.sort(key=lambda f: (sum(map(len, f[1:])), f))
    dual = [flags.index((eye(n), orthogonal(b, n, p), orthogonal(a, n, p), ()))
            for _, a, b, _ in flags]
    bases = [adapted(f, p) for f in flags]
    cache, table = {}, {}
    ids = range(len(flags))
    for x, y in product(ids, repeat=2):
        f, g = flags[x], flags[y]
        d = [[dim[a, b] for b in g] for a in f]
        cells = [((i, j), d[i][j] - d[i+1][j] - d[i][j+1] + d[i+1][j+1])
                 for i, j in product(range(3), repeat=2)]
        check(min(m for _, m in cells) >= 0, "rectangle")
        jumps = tuple(sorted((j-i for (i, j), m in cells for _ in range(m)), reverse=True))
        check(len(jumps) == n and sum(jumps) == sum(map(len, g)) - sum(map(len, f))
              and (any(jumps) == (x != y)), "degree")
        table[x, y] = jumps
        (b, u), (c, v) = bases[x], bases[y]
        if (b, c) not in cache:
            cache[b, c] = minor_data(n, p, b, c)
        minima = [0]
        for layer in cache[b, c]:
            minima.append(min(sum(v[j] for j in cols) - sum(u[i] for i in rows)
                              for rows, cols in layer))
        smith = tuple(minima[i+1] - minima[i] for i in range(n))
        check(smith == jumps[::-1], "Laurent_minors", x, y)
    for (x, y), a in table.items():
        check(table[dual[x], dual[y]] == table[y, x] == tuple(-z for z in reversed(a)),
              "dual")
    return ids, table


def exterior(row, k):
    return tuple(sorted(map(sum, combinations(row, k)), reverse=True))


def weyl(a, b, c):
    for k in range(1, len(a) + 1):
        u, v, w = (exterior(row, k) for row in (a, b, c))
        for i, x in enumerate(u):
            for j in range(len(u) - i):
                if w[i+j] > x + v[j]:
                    return False
    return True


def blocks(word):
    for k in range(1, len(word[0]) + 1):
        w = [exterior(a, k) for a in word]
        n = len(w[0])
        for q in range(1, n+1):
            # Minimum over index choices with a fixed total number of skipped entries.
            best = {0: 0}
            for row in w:
                nxt = {}
                for d, cost in best.items():
                    for i in range(n-q-d+1):
                        v = cost + sum(row[i:i+q])
                        nxt[d+i] = min(nxt.get(d+i, v), v)
                best = nxt
                if min(best.values()) < 0:
                    return False
    return True


def flag_language(ids, table, steps):
    """Enumerate actual flag paths, aggregating endpoints at equal words."""
    frontier = {(): {0}}
    for _ in range(steps):
        nxt = {}
        for word, ends in frontier.items():
            for x in ends:
                for y in ids:
                    if x != y:
                        nxt.setdefault(word + (table[x, y],), set()).add(y)
        frontier = nxt
    return {w for w, ends in frontier.items() if 0 in ends}


def route(word, cap=None, prefix=True):
    zero = (0,) * len(word[0])
    states = {zero}
    for row in word:
        choices = set(permutations(row))
        nxt = set()
        for h, b in product(states, choices):
            z = tuple(sorted(x + y for x, y in zip(h, b, strict=True)))
            if (not prefix or z[0] >= 0) and (cap is None or z[-1] <= cap):
                nxt.add(z)
        states = nxt
        if not states:
            break
    return zero in states


def symmetric_count(word):
    coeff = Counter({(0,) * len(word[0]): 1})
    for row in word:
        nxt = Counter()
        for h, b in product(coeff, set(permutations(row))):
            z = tuple(x + y for x, y in zip(h, b, strict=True))
            if min(z) >= 0:
                nxt[z] += coeff[h]
        coeff = nxt
    return coeff[(0,) * len(word[0])]


def signed_gap(word):
    gaps = [max(row)-min(row) for row in word]
    for eps in product((-1, 1), repeat=len(word)):
        d = total = 0
        for row, gap, sign in zip(word, gaps, eps, strict=True):
            d += sign * gap
            total += sum(row)
            if abs(d) > total:
                break
        else:
            if total == 0:
                return True
    return False


def test_geometry():
    for n, p, size in ((2, 0, 15), (2, 2, 12), (2, 3, 15), (3, 2, 66)):
        ids, table = positions(n, p)
        check(len(ids) == size, "flags", n, p, len(ids))
        triples = {(table[x, y], table[y, z], table[x, z])
                   for x, y, z in product(ids, repeat=3)}
        for a, b, c in triples:
            check(weyl(a, b, c), "exterior_Weyl", a, b, c)
        if p == 2:
            alphabet = [r[::-1] for r in combinations_with_replacement(range(-2, 3), n)
                        if any(r)]
            steps = 4 if n == 2 else 3
            actual = flag_language(ids, table, steps)
            for w in product(alphabet, repeat=steps):
                ok = route(w, 2)
                check(ok == (w in actual), "bounded_words", w)
                if ok:
                    check(blocks(w) and blocks([tuple(-x for x in a) for a in reversed(w)]),
                          "subset_blocks", w)
                if n == 2:
                    check(route(w) == signed_gap(w), "rank_two", w)
                if sum(map(sum, w)) == 0:
                    check(route(w) == bool(symmetric_count(w)), "symmetric", w)

    parity = ((0, 2), (-1, 1), (-2, 0))
    good = parity[:-1] + ((-1, -1),)
    prefix = ((0, 1), (-2, 2), (-1, 1), (-1, 0))
    control(route(good) and blocks(parity), route(parity), "odd column")
    control(route(prefix, prefix=False), route(prefix), "step two")
    control(route(((1,), (-1,))), route(((-1,), (1,))), "initial tail")
    control(route(((1,), (-1,))), route(((1,),)) or route(((-1,),)), "orbit")
    a, b = (2, 2, 0, 0), (0, -1, -1, -2)
    control(sum(a+b) == 0 and max(a)+min(b) == max(b)+min(a) == 0,
            blocks((a, b)), "second exterior power")
    control(weyl((1, 0), (0, -1), (1, -1)), weyl((1, 0), (0, -1), (2, -2)),
            "damaged endpoint")
    for cuts in ((1, 2, 4), (3, 5, 11)):
        states = ((0, 0), (1, 0), (0, 1), (0, 0))
        types = ((0, 1), (-1, 1), (-1, 0))
        for t in (Q(4, 3), Q(3, 2), Q(101, 100)):
            bounds = sorted({Q(0), Q(50), *cuts, *(t*a for a in cuts)})
            probes = bounds[1:] + [Q(x+y, 2) for x, y in zip(bounds, bounds[1:])]
            for mu in probes:
                f = states[bisect_left(cuts, Q(mu) / t)]
                g = states[bisect_left(cuts, mu)]
                jump = tuple(sorted(y-x for x, y in zip(f, g, strict=True)))
                hits = [i for i, a in enumerate(cuts) if a < mu <= t*a]
                check(len(hits) <= 1 and (jump == types[hits[0]] if hits else f == g),
                      "dilation")
                if mu in cuts or mu in [t*a for a in cuts]:
                    control(bool(hits) == any(jump),
                            any(a <= mu < t*a for a in cuts) == any(jump), "cut ownership")


def vp(x, p):
    if not x:
        raise ValueError("valuation of zero")
    x = Q(x)
    a, b = abs(x.numerator), x.denominator
    v = 0
    while a % p == 0:
        a //= p
        v += 1
    while b % p == 0:
        b //= p
        v -= 1
    return v


def length(size, p):
    e = vp(size, p)
    check(p**e == size, "prime_power")
    return e


def integral(x, p):
    return Q(x).denominator % p != 0


def residue(x, m):
    x = Q(x)
    return x.numerator * pow(x.denominator, -1, m) % m


def clear(m, j):
    a = m // gcd(m, 24*j)
    d = 1
    p = 2
    while a > 1:
        e = 0
        while a % p == 0:
            a //= p
            e += 1
        d *= p ** ((e+1)//2)
        p += 1
    return d


def test_smith():
    for p in (2, 3, 5):
        for e, s, r in product(range(6), range(1, 4), range(1, 4)):
            q, up = p**s, p**(s+r)
            down = {x for x in range(q) if (p**e * x) % q == 0}
            lift = {x % q for x in range(up) if (p**e * x) % up == 0}
            killed = [x for x in range(p**e) if p**r * x % p**e == 0]
            check(lift == {x for x in down if all(x*b % q == 0 for b in killed)},
                  "lift", p, e, s, r)
            check(length(len(down), p) == min(e, s), "Hom")
            if e and r >= e:
                control(0 in lift, max(down) in lift, "torsion does not lift")
        bound = 3 if p == 5 else 4
        for e, f in combinations_with_replacement(range(bound + 1), 2):
            # Apply invertible shears to both sides of a diagonal presentation.
            mat = mm(mm(((1, 1), (0, 1)), diag((p**e, p**f))), ((1, 0), (1, 1)))
            check(vp(det(mat), p) == e+f, "determinant")
            index = []
            for b in range(bound + 1):
                q = p**b
                # Columns of the image and annihilating row functionals.
                annihilators = 0
                images = set()
                precision = b
                for x in product(range(q), repeat=2):
                    y = tuple(dot(row, x) % q for row in mat)
                    images.add(y)
                    if y == (0, 0):
                        precision = min(precision, *(vp(t or q, p) for t in x))
                    if all(dot(row, x) % q == 0 for row in tr(mat)):
                        annihilators += 1
                ib = length(annihilators, p)
                index.append(ib)
                check(ib == min(e, b) + min(f, b) == 2*b - length(len(images), p),
                      "Smith_Hom", p, e, f, b)
                check(precision == max(0, b-f), "sharp_precision")
                if b:
                    check(Q(length(len(images), p), b) == 2 - Q(ib, b), "normalized_loss")
            index.append(e+f)
            drops = [y-x for x, y in zip(index, index[1:])]
            check(drops == [int(e > b)+int(f > b) for b in range(bound + 1)]
                  and drops.index(0) == f, "recover_profile")
        for k in (1, 2, 3):
            splits = ((0, 2*k), (k, k))
            value = lambda a, b: sum(min(x, b) for x in a)
            control(len({value(a, 2*k) for a in splits}) == 1,
                    len({value(a, k) for a in splits}) == 1, "determinant collision")
    for row in combinations_with_replacement(range(-3, 4), 3):
        plus = [max(x, 0) for x in row]
        minus = [max(-x, 0) for x in row]
        shift = max(-min(row), 0)
        values = [sum(min(x + shift, i) for x in row) for i in range(9)]
        increments = [3] + [b-a for a, b in zip(values, values[1:])]
        recovered = tuple(i-shift for i in range(8)
                          for _ in range(increments[i] - increments[i+1]))
        check(sum(plus) - sum(minus) == sum(row) and recovered == row, "signed_shift")
    for m in range(1, 161):
        for j in range(-12, 13):
            d = clear(m, j)
            check(d == next(x for x in range(1, m+1) if 24*j*x*x % m == 0),
                  "cyclotomic_min", m, j)
            if d > 1:
                control(24*j*d*d % m == 0, 24*j*(d-1)**2 % m == 0,
                        "clearance at preceding integer")
    control(clear(25, 1) == 5, clear(25, 25) == 5, "marked target")


def submodules(q):
    """Intermediate submodules over B in C via all subsets of its four cosets."""
    reps = ((0, 0), (0, 2), (1, 0), (1, 2))
    for mask in range(1, 16, 2):
        chosen = {x for i, x in enumerate(reps) if (mask >> i) & 1}
        if all(((x+u) % 2, (y+v) % 4) in chosen
               for (x, y), (u, v) in product(chosen, repeat=2)):
            yield frozenset((x, y) for x, y in product(range(q), repeat=2)
                            if (x % 2, y % 4) in chosen)


def swap(s):
    return frozenset((y, x) for x, y in s)


def in_box(x, y):
    return integral(2*x, 2) and integral(y, 2)


def matvec(a, x):
    return tuple(dot(row, x) for row in a)


def inverse2(g):
    (a, b), (c, d) = g
    return tuple(tuple(Q(x, det(g)) for x in row) for row in ((d, -b), (-c, a)))


def lattice_contained(x, y, p=2):
    return all(integral(t, p) for row in mm(inverse2(y), x) for t in row)


def span_product(a, c, x, y):
    u, v = x
    s, t = y
    return (u*s - v*t*c, v*s + t*u + v*t*a)


def gram_trace(a, c):
    def entry(x, y):
        z = span_product(a, c, x, y)
        return sum(span_product(a, c, z, e)[i] for i, e in enumerate(eye(2)))
    return tuple(tuple(entry(x, y) for y in eye(2)) for x in eye(2))


def test_lattices():
    for a in range(2, 6):
        q = 2**a
        choices = list(submodules(q))
        lower = min(choices, key=len)
        upper = max(choices, key=len)
        fixed = [s for s in choices if swap(s) == s]
        hull = {((x+u) % q, (y+v) % q) for (x, y), (u, v)
                in product(lower, swap(lower))}
        kernel = upper & swap(upper)
        expected = frozenset(product(range(0, q, 2), repeat=2))
        check(hull == kernel == expected and fixed == [expected], "unique_box")
        control(len(fixed) == 1 and len(choices) == 5, len(choices) == 1, "identity swap")
        slack = [s for s in choices if all((2*y % q, 2*x % q) in s for x, y in s)]
        control(lower in slack and upper in slack, lower in fixed or upper in fixed,
                "displacement one")
        for level in range(-2, a+2):
            flag = {x for x in product(range(q), repeat=2)
                    if all(t % (2**max(0, level+1)) == 0 for t in x)}
            dual = {y for y in product(range(q), repeat=2)
                    if all(dot(x, y) % q == 0 for x in flag)}
            predicted = {x for x in product(range(q), repeat=2)
                         if all(t % (2**max(0, a-level-1)) == 0 for t in x)}
            check(dual == predicted and swap(flag) == flag, "flag_annihilator")
            if a > 2:
                half = q//2
                image = {(x % half, y % half) for x, y in flag}
                check(image == {x for x in product(range(half), repeat=2)
                                if all(t % (2**max(0, level+1)) == 0 for t in x)},
                      "flag_reduction")
    lower, upper = diag((1, 2)), diag((Q(1, 2), 1))
    op = ((0, 1), (1, 0))
    check(not lattice_contained(diag((2, Q(1, 2))), eye(2)), "infeasible")
    table = {(1, 0): (True, True), (0, -1): (True, False),
             (1, Q(1, 2)): (False, True), (1, Q(1, 8)): (False, False)}
    results = {}
    for a, c in product(range(-2, 3), (Q(i, 8) for i in range(-11, 12))):
        g = gram_trace(a, c)
        check(g == ((2, a), (a, a*a-2*c)) and det(g) == a*a-4*c, "trace")
        if not det(g):
            continue
        prod_basis = [span_product(a, c, u, v) for u, v in product(eye(2), repeat=2)]
        closed = all(integral(t, 2) for z in prod_basis for t in z)
        stays_in_box = all(in_box(*z) and in_box(*z[::-1]) for z in prod_basis)
        check(closed == stays_in_box == (integral(a, 2) and integral(c, 2)),
              "product_hull")
        gi = inverse2(g)
        adj = mm(mm(gi, tr(op)), g)
        dual_solution = (lattice_contained(lower, gi) and lattice_contained(gi, upper)
                         and lattice_contained(adj, eye(2)))
        perfect = lattice_contained(gi, eye(2)) and lattice_contained(eye(2), gi)
        whole = all(integral(x, 2) for row in g for x in row)
        check(perfect == dual_solution == (whole and vp(det(g), 2) == 0),
              "trace_selector")
        results[a, c] = (closed, perfect)
        if whole:
            for q in (2, 4, 8):
                images = {tuple(residue(x, q) for x in matvec(g, v))
                          for v in product(range(q), repeat=2)}
                check((len(images) == q*q) == perfect, "trace_mod")
        if closed:
            for q in (2, 4):
                xs = tuple(product(range(q), repeat=2))
                for x, y in product(xs, repeat=2):
                    z = span_product(a, c, x, y)
                    xy = span_product(a, c, (x[0]+q, x[1]-q), y)
                    check(all(residue(i-j, q) == 0 for i, j in zip(z, xy, strict=True)),
                          "product_mod")
    check({key: results[key] for key in table} == table, "four_outcomes")
    for key, (mul, dual) in table.items():
        if mul:
            control(results[key][0], results[next(k for k in table
                    if table[k] == (False, dual))][0], "fixed duality")
        if dual:
            control(results[key][1], results[next(k for k in table
                    if table[k] == (mul, False))][1], "fixed multiplication")
    for d in range(-3, 4):
        scale = Q(2)**d
        check((integral(1 / scale, 2) and integral(scale, 2)) ==
              (integral(scale**2, 2) and integral(1 / scale**2, 2)) == (d == 0),
              "rank_one")
    for a in range(1, 6):
        q = 3**a
        for b in (1, 2, 4, 10):
            candidates = [x for x in range(0, q, 3) if b*x % q == x]
            check((candidates == [0]) == (a == 1 or (b-1) % 3 != 0), "graphs")
            if a > 1 and b != 1 and (b-1) % 3 == 0:
                control(q//3 in candidates, Q(b*q, 3) == Q(q, 3), "rational vs finite")
    for s, t in product((Q(i, 3) for i in range(-8, 9)), repeat=2):
        check(ceil(s) + ceil(t) >= ceil(s+t), "real_steps")


def test_extra_structure():
    # Conjugation on w^2 = w-c, with bounds changed from the swap example.
    f = ((1, 1), (0, -1))
    b, d = diag((2, 1)), diag((1, Q(1, 2)))
    check(mm(f, f) == eye(2), "involution")
    check(lattice_contained(b, eye(2)) and lattice_contained(eye(2), d)
          and not lattice_contained(mm(f, b), b)
          and not lattice_contained(mm(f, d), d), "strict_bounds")
    # Each strict inclusion has length one, so the hull and core must meet.
    for c in (0, Q(1, 2)):
        g = gram_trace(1, c)
        check(mm(mm(tr(f), g), f) == g and vp(det(g), 2) == 0,
              "trace_isometry")
        for x, y in product(eye(2), repeat=2):
            check(matvec(f, span_product(1, c, x, y)) ==
                  span_product(1, c, matvec(f, x), matvec(f, y)), "automorphism")
        if c:
            dc = inverse2(mm(tr(d), g))
            check(lattice_contained(dc, b) and lattice_contained(b, dc), "dual_bounds")
    control(integral(span_product(1, 0, (0, 1), (0, 1))[0], 2),
            integral(span_product(1, Q(1, 2), (0, 1), (0, 1))[0], 2), "conjugation")
    f = diag((1, -1))
    b = ((1, 0), (1, 3))
    d = ((Q(1, 3), 0), (Q(1, 3), 1))
    check(lattice_contained(b, eye(2), 3) and lattice_contained(eye(2), d, 3)
          and vp(det(b), 3) == -vp(det(d), 3) == 1
          and not lattice_contained(mm(f, b), b, 3)
          and not lattice_contained(mm(f, d), d, 3), "strict_bounds")
    for square in (1, 3):
        g = gram_trace(0, -square)
        check(mm(mm(tr(f), g), f) == g == diag((2, 2*square)), "trace_isometry")
        for x, y in product(eye(2), repeat=2):
            z = span_product(0, -square, x, y)
            check(all(integral(t, 3) for t in z) and
                  matvec(f, z) == span_product(0, -square, matvec(f, x), matvec(f, y)),
                  "automorphism")
    control(vp(det(gram_trace(0, -1)), 3) == 0, vp(det(gram_trace(0, -3)), 3) == 0,
            "unimodularity at three")


def axis_action(axis):
    a, b, c = axis
    return ((0, -c, b), (c, 0, -a), (-b, a, 0))


def test_measurements():
    axes = [(0, 0, 1), (Q(3, 5), 0, Q(4, 5)), (1, 0, 0),
            (Q(2, 3), Q(2, 3), Q(1, 3))]
    masses, ranks = [], []
    for u in axes:
        j = axis_action(u)
        check(dot(u, u) == 1 and tr(j) == tuple(tuple(-x for x in r) for r in j), "skew")
        for x in (-1, 0, 1, 2):
            poly = tuple(tuple(int(a == b)*x - j[a][b] for b in range(3)) for a in range(3))
            check(det(poly) == x*(x*x+1), "polynomial")
        vs = [eye(3)[0]]
        for _ in range(6):
            vs.append(matvec(j, vs[-1]))
        moments = [dot(vs[0], v) for v in vs]
        gram = tuple(tuple((-1)**a * moments[a+b] for b in range(4)) for a in range(4))
        check(gram == mm(vs[:4], tr(vs[:4])) and not any(moments[1::2]), "moments")
        rank = len(reduced(gram, 0))
        check(rank == len(reduced(vs, 0)), "cyclic")
        ranks.append(rank)
        stationary = tuple(x+y for x, y in zip(vs[0], vs[2], strict=True))
        mass = dot(stationary, stationary)
        check(not any(matvec(j, stationary)) and mass == dot(vs[0], u)**2
              and not dot(stationary, vs[2]) and mass+dot(vs[2], vs[2]) == 1,
              "projections")
        masses.append(mass)
        # Adjoin a skew block of independently variable speed.
        for speed in (0, 2):
            larger = tuple(row+(0, 0) for row in j) + ((0, 0, 0, 0, speed),
                                                        (0, 0, 0, -speed, 0))
            start = vs[0]+(0, 0)
            v = start
            for m in moments:
                check(dot(start, v) == m, "invisible_block")
                v = matvec(larger, v)
    check(ranks == [2, 3, 1, 3] and masses[:2] == [0, Q(9, 25)], "directions")
    control(masses[0] == 0, masses[1] == 0, "fixed polynomial")
    control(dot((1, -1), (1, 1)) == 0, dot((1, 1), (1, 1)) == 0, "positivity")

    swap_matrix = ((0, 1), (1, 0))
    identity = eye(2)
    trace = lambda x: x[0][0] + x[1][1]
    check(trace(mm(identity, identity)) == 2 and trace(mm(identity, swap_matrix)) == 0
          and mm(swap_matrix, swap_matrix) == identity, "scalar_tests")
    scalar = identity[0] + identity[1]
    extra = swap_matrix[0] + swap_matrix[1]
    control(len(reduced([scalar], 0)) == 1, len(reduced([scalar, extra], 0)) == 1,
            "missing direction")
    for p in (2, 3, 5):
        for t in range(3):
            left, right = p**t, p**(2-t)
            total = left*right
            # Quotient representatives in the restricted dual, mod p^2.
            kernel = {x for x in range(total) if x % right == 0}
            check(total == p**2 and len(kernel) == left and length(len(kernel), p) == t,
                  "marked_embedding")
    control(Q(5, 5).denominator == 1, Q(1, 5).denominator == 1, "denominator")


def test_sources():
    root = Path(__file__).resolve().parent
    doc = (root / "SHTUKA_BEDROCK_INTEGRAL_SPECTRAL_THEORY.md").read_bytes()
    ranges = re.findall(rb"`(refs/[^`\n]+):(\d+)-(\d+)`\n\n```text\n(.*?)```\n", doc, re.S)
    expected = {f"refs/curve389/{k}/paper.tex" for k in ("I", "XI", "XVIII", "XXV", "XXIX")}
    expected.add("refs/ComparatorChallenges/GrothendieckElementaryExpansion.lean")
    expected.add("refs/definition_convergence/DEFINITION_DEC31_CONVERGENCE_ATLAS.md")
    check(len(ranges) == 14 and {r[0].decode() for r in ranges} == expected, "coverage")
    if not (root / "refs").is_dir():
        return
    for path, lo, hi, literal in ranges:
        lines = (root / path.decode()).read_bytes().splitlines(keepends=True)
        check(0 < int(lo) <= int(hi) <= len(lines)
              and literal == b"".join(lines[int(lo)-1:int(hi)]), "verbatim", path, lo, hi)


def main():
    for test in (test_geometry, test_smith, test_lattices, test_extra_structure,
                 test_measurements, test_sources):
        test()
    for name, total in sorted(counts.items()):
        print(f"{name}={total}")
    print(f"PASS checks={sum(counts.values())} matched={counts['matched']} failures=0")
    print("NO_FORCED_LINK")


if __name__ == "__main__":
    main()

