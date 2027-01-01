#!/usr/bin/env python3
"""Finite exact certificates for Finite defects and the price of positivity.

A problem is (H, P, E). Vectors, bases and lists of covectors use rows.
Linear maps use output rows, acting on input columns. Only integer and
Fraction arithmetic is used. No files, imports from the project or randomness.
"""

from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, permutations, product

counts = {}
mutations = []
section = "initial"


class Rejection(Exception):
    """A failed mathematical certificate, including deliberate bad inputs."""


def check(condition, why):
    if not condition:
        raise Rejection(why)
    counts[section] = counts.get(section, 0) + 1


def reject(name, reason, operation, *args):
    try:
        operation(*args)
    except Rejection as err:
        check(str(err) == reason, "wrong mutation diagnostic " + name)
        check(name not in mutations, "duplicate mutation")
        mutations.append(name)
        return
    raise Rejection("mutation accepted " + name)


def unit(n, j):
    return tuple(int(i == j) for i in range(n))


def eye(n):
    return tuple(unit(n, j) for j in range(n))


def diag(values):
    return tuple(tuple(a * x for x in e) for a, e in zip(values, eye(len(values))))


def zero(n):
    return diag((0,) * n)


def tr(a):
    return tuple(zip(*a))


def dot(a, b):
    if len(a) != len(b):
        raise Rejection("pairing width")
    return sum(x * y for x, y in zip(a, b))


def act(a, x):
    return tuple(dot(r, x) for r in a)


def mul(a, b):
    cols = tr(b)
    return tuple(act(cols, r) for r in a)


def add(x, y, weight=1):
    if len(x) != len(y):
        raise Rejection("vector width")
    return tuple(a + weight * b for a, b in zip(x, y))


def scale(x, c):
    return tuple(c * t for t in x)


def linear(coeff, rows):
    return act(tr(rows), coeff)


def pair(h, x, y):
    return dot(x, act(h, y))


def gram(h, basis):
    return mul(mul(basis, h), tr(basis)) if basis else ()


def reduced(rows, n):
    a = list(rows)
    piv = []
    for j in range(n):
        i = len(piv)
        k = next((k for k in range(i, len(a)) if a[k][j]), None)
        if k is None:
            continue
        a[i], a[k] = a[k], a[i]
        a[i] = scale(a[i], Q(1, a[i][j]))
        for k in range(len(a)):
            if k != i and a[k][j]:
                a[k] = add(a[k], a[i], -a[k][j])
        piv.append(j)
    return tuple(a[:len(piv)]), tuple(piv)


def rank(rows):
    return len(reduced(rows, len(rows[0]))[0]) if rows else 0


def kernel(rows, n):
    a, piv = reduced(rows, n)
    return tuple(tuple(-a[piv.index(i)][j] if i in piv else int(i == j)
                       for i in range(n)) for j in range(n) if j not in piv)


def extra(base, candidates):
    # Greedy complement in the order supplied.
    out = ()
    k = rank(base)
    for v in candidates:
        if rank(base + out + (v,)) > k:
            out += (v,)
            k += 1
    return out


def split(h, basis):
    """Congruence decomposition, retaining witnesses in ambient coordinates."""
    todo = list(basis)
    pos, neg = [], []
    while todo:
        k = next((j for j, v in enumerate(todo) if pair(h, v, v)), None)
        if k is None:
            link = next(((i, j) for i, j in combinations(range(len(todo)), 2)
                         if pair(h, todo[i], todo[j])), None)
            if link is None:
                break
            k, j = link
            todo[k] = add(todo[k], todo[j])
        v = todo.pop(k)
        q = pair(h, v, v)
        (pos if q > 0 else neg).append(v)
        todo = [add(w, v, -Q(pair(h, w, v), q)) for w in todo]
    return tuple(pos), tuple(neg), tuple(todo)


def det(a):
    # Expansion by minors for the small certificate matrices.
    if not a:
        return 1
    return sum((-1)**j * t * det(tuple(r[:j] + r[j+1:] for r in a[1:]))
               for j, t in enumerate(a[0]) if t)


def principal(a, ids):
    return det(tuple(tuple(a[i][j] for j in ids) for i in ids))


def psd(a):
    return all(principal(a, ids) >= 0 for k in range(1, len(a) + 1)
               for ids in combinations(range(len(a)), k))


def negdef(a):
    return all((-1)**k * principal(a, range(k)) > 0 for k in range(1, len(a)+1))


def validate(data, levels):
    h, p, e = data
    n = len(h)
    rows = h + p + e + sum(levels, ())
    check(all(len(r) == n for r in rows), "width")
    check(all(type(t) in (int, Q) for r in rows for t in r), "exact scalar")
    check(tr(h) == h, "symmetric form")
    check(len(levels) >= 2 and not levels[0], "levels")
    check(all(rank(a + b) == rank(b) for a, b in zip(levels, levels[1:])),
          "nested tests")


def border(h, e, k):
    hk = gram(h, k)
    ek = tuple(act(k, row) for row in e)
    return (tuple(row + tuple(t[j] for t in ek) for j, row in enumerate(hk))
            + tuple(row + (0,) * len(e) for row in ek))


def verify_bad(data, rows, bad, size):
    # This lower test uses leading minors, independently of the sign pivots.
    h, p, e = data
    check(len(bad) == rank(bad) == size, "unsafe dimension")
    check(all(not any(act(p + rows, v)) for v in bad), "unsafe visibility")
    eq = tuple(act(bad, r) for r in e)
    silent = tuple(linear(c, bad) for c in kernel(eq, size))
    check(negdef(gram(h, silent)), "unsafe sign")


def verify_safe(data, rows):
    h, p, e = data
    k = kernel(p + rows, len(h))
    check(all(not any(act(e, v)) for v in k), "unpaid equation")
    check(psd(gram(h, k)), "unsafe remainder")


def check_purchase(data, levels, profile, buys):
    for i, row in buys:
        check(0 < i < len(levels) and rank(levels[i] + (row,)) == rank(levels[i]),
              "unavailable row")
    verify_safe(data, tuple(row for i, row in buys))
    tails = tuple(sum(i > j for i, row in buys) for j in range(len(levels)))
    check(tails == profile, "nonoptimal tails")


def solve(data, levels=None):
    """Construct both extremisers. A positive last index certifies infeasibility."""
    h, p, e = data
    n = len(h)
    if levels is None:
        levels = ((), eye(n))
    validate(data, levels)
    profile, spaces = (), []
    for rows in levels:
        k = kernel(p + rows, n)
        exact = kernel(p + rows + e, n)
        pos, neg, rad = split(h, exact)
        charge = extra(exact, k)
        d = len(charge) + len(neg)
        check(len(charge) == rank(tuple(act(e, v) for v in k)), "charge")
        check(len(k) - len(pos) - len(rad) == d, "codimension")
        b = border(h, e, k)
        check(len(split(b, eye(len(b)))[1]) == d, "border index")
        verify_bad(data, rows, charge + neg, d)
        check(not profile or d <= profile[-1], "monotone profile")
        spaces.append((k, pos, rad))
        profile += (d,)
    if profile[-1]:
        return profile, None

    # Work backwards. Add the radical, then the part of the positive
    # space orthogonal to the inherited subspace, even at zero contact.
    safe = ()
    for i in reversed(range(len(spaces))):
        k, pos, rad = spaces[i]
        safe += extra(safe, rad)
        constraints = tuple(tuple(pair(h, v, w) for w in pos) for v in safe)
        safe += tuple(linear(c, pos) for c in kernel(constraints, len(pos)))
        check(rank(safe) == len(safe) == len(k) - profile[i], "extension size")
        check(all(not any(act(p + levels[i] + e, v)) for v in safe), "extension domain")
        check(psd(gram(h, safe)), "extension positivity")

    # Lift the adapted basis directly from each available row space.
    buys = ()
    span = p
    for i, rows in enumerate(levels[1:], 1):
        coefficients = kernel(tuple(act(rows, v) for v in safe), len(rows))
        lifts = tuple(linear(c, rows) for c in coefficients)
        new = extra(span, lifts)
        span += new
        buys += tuple((i, v) for v in new)
        check(len(new) == profile[i-1] - profile[i], "level count")
    check_purchase(data, levels, profile, buys)
    return profile, buys


def cost(result, prices):
    profile, buys = result
    check(buys is not None and len(prices)+1 == len(profile), "price input")
    check(tuple(sorted(prices)) == prices and prices[0] >= 0, "ordered prices")
    value = sum(prices[i-1] for i, row in buys)
    check(value == sum(c * (a-b) for c, a, b in zip(prices, profile, profile[1:])),
          "cost differences")
    check(value == sum(d * (b-a) for d, a, b in zip(profile, (0,) + prices, prices)),
          "price lower bound")
    return value


def index(data):
    return solve(data)[0][0]


def transport(source, target, a, b, d):
    h, p, e = source
    g, pp, ee = target
    check(gram(g, tr(a)) == h, "form transport")
    check(mul(pp, a) == mul(b, p), "observation transport")
    check(mul(ee, a) == mul(d, e), "charge transport")
    check(index(source) == index(target), "invariant index")


def algebra():
    check(index(((), (), ())) == 0, "zero dimension")
    check(index((zero(3), ((1, 1, 0),), eye(3))) == 2, "quotient")
    check(index((zero(2), ((1, 1),), ((1, 0),))) == 1, "shared decoder")
    check(index((zero(2), ((1, 1),), ((1, 1),))) == 0, "matched decoder")
    tests = ((), ((1, 0),), ((1, 1),), ((1, -1),))
    for a, b, c in product(range(-1, 2), repeat=3):
        h = ((a, b), (b, c))
        expected = 1 if a*c < b*b else (int(a+c < 0) * (1 + int(a*c > b*b)))
        check(index((h, (), ())) == expected, "two dimensional inertia")
        for e, cheap in product(tests, repeat=2):
            result = solve((h, (), e), ((), cheap, eye(2)))
            for prices in ((0, 0), (1, 1), (Q(1, 3), 2)):
                cost(result, prices)
            restricted = solve((h, (), e), ((), cheap))
            check(restricted[0] == result[0][:2], "partial flag")
            check((restricted[1] is None) == bool(result[0][1]), "restricted feasibility")
    # An isotropic line and an independent radical in the same extension.
    h = ((0, 1, 0, 0), (1, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, -1))
    p = ((0, 0, 0, 1),)
    e = ((0, 0, 0, 2), (0, 0, 0, 0))
    check(solve((h, p, e), ((), ((1, 0, 0, 0),)))[0] == (1, 0), "isotropic")
    mixed = (((0, 1, 2), (1, 0, 1), (2, 1, 0)), (), ((1, 0, 1), (2, 0, 2)))
    check(index(mixed) == 2, "dependent border")
    # Non-orthogonal congruence, a zero diagonal pivot and redundant tests.
    for t in (-3, Q(-1, 3), 0, Q(1, 2), 5):
        a = ((1, t, t*t), (0, 1, t), (0, 0, 1))
        g, p, e = mixed
        transformed = (gram(g, tr(a)), (), mul(e, a))
        transport(transformed, mixed, a, (), eye(2))
        solve(transformed, ((), (a[0], a[0]), a[:2], a))
    reject("asymmetry", "symmetric form", solve, (((1, 2), (0, 1)), (), ()))
    reject("width", "width", solve, (eye(2), ((1,),), ()))
    reject("inexact", "exact scalar", solve, (((True,),), (), ()))
    reject("incomparable", "nested tests", solve, (eye(2), (), ()),
           ((), ((1, 0),), ((0, 1),)))
    reject("individual negative lines", "unsafe sign", verify_bad,
           (((-1, 2), (2, -1)), (), ()), (), eye(2), 2)
    reject("hidden charge", "unpaid equation", verify_safe, (eye(2), (), eye(2)), ())
    reject("lost negative", "unsafe remainder", verify_safe, (diag((-1, 1)), (), ()), ())
    reject("wrong adjoint", "form transport", transport, (eye(2), (), ()),
           (eye(2), (), ()), ((1, 1), (0, 1)), (), ())



def leg_problem(rows):
    if not rows:
        return ((), (), ()), ()
    n = len(rows[0])
    check(all(len(r) == n and all(type(t) is int for t in r) for r in rows),
          "integral jumps")
    at = (0,) * n
    heights = ()
    for r in rows:
        at = add(at, r)
        heights += (at,)
    proper = sum(heights[:-1], ())
    h = diag((0,) * n + proper)
    e = tuple(scale(unit(len(h), i), v) for i, v in enumerate(at))
    return (h, (), e), heights


def labelled(rows):
    data, heights = leg_problem(rows)
    if not rows:
        return index(data)
    d = (sum(x != 0 for x in heights[-1])
         + sum(x < 0 for r in heights[:-1] for x in r))
    check(index(data) == d, "slot defect")
    if d == 0:
        old = (0,) * len(rows[0])
        for r, new in zip(rows, heights):
            # Rebuild the rectangle table of the split model by intersections.
            cap = max((0,) + old + new)

            def dim(i, j):
                return sum(a >= i and b >= j for a, b in zip(old, new))

            jumps = []
            for i, j in product(range(cap+1), repeat=2):
                count = dim(i, j) - dim(i+1, j) - dim(i, j+1) + dim(i+1, j+1)
                check(count == tuple(zip(old, new)).count((i, j)), "mixed difference")
                jumps.extend([j-i] * count)
            check(sorted(jumps) == sorted(r), "adjacent types")
            old = new
    return d


def assignment_count(rows):
    choices = tuple(tuple(sorted(set(permutations(r)))) for r in rows)
    count = sum(labelled(array) == 0 for array in product(*choices))
    # A second enumeration, killing negative exponents after each row.
    origin = (0,) * len(rows[0])
    polynomial = {origin: 1}
    for possible in choices:
        updated = {}
        for a, coefficient in polynomial.items():
            for r in possible:
                b = add(a, r)
                if all(v >= 0 for v in b):
                    updated[b] = updated.get(b, 0) + coefficient
        polynomial = updated
    check(count == polynomial.get(origin, 0), "label assignments")
    return count


def check_square(l, m, n, t):
    check(mul(m, l) == mul(t, n), "flatness")
    for a in (l, m, n, t):
        value = Q(det(a))
        check(value.numerator % 2 and value.denominator % 2, "unit determinant")


def legs():
    check(labelled(()) == labelled(((),)) == 0, "empty flags")
    bad = ((-1,), (1,))
    check(labelled(bad) == 1 and labelled(bad[::-1]) == 0, "first failure")
    for j in range(-4, 5):
        check(labelled(((j,), (-j,))) == int(j < 0), "rank one")
    for r in product(range(-1, 2), repeat=2):
        for s in product(range(-1, 2), repeat=2):
            assignment_count((r, s))
    check(assignment_count(((0, 2), (-1, 1), (-2, 0))) == 0, "parity")
    check(assignment_count(((0, 2), (-1, 1), (-1, -1))) == 2, "parity control")
    rows = ((1, 0), (-1, 1), (0, -1))
    check(labelled(rows) == 0, "balanced middle")
    for array in (rows, ((1, 0), (-2, 1), (0, -1))):
        a = tuple(eye(6)[i ^ 1] for i in range(6))
        d = eye(2)[::-1]
        transport(leg_problem(array)[0], leg_problem(tuple(r[::-1] for r in array))[0],
                  a, (), d)
        check(mul(a, a) == eye(6) and mul(d, d) == eye(2), "column composition")
    l = diag((Q(1, 2), 2))
    i = eye(2)
    check_square(l, i, l, i)
    check(tuple(Q(2)**j for j in rows[1]) == (l[0][0], l[1][1]), "orientation")
    test = tuple(tuple(j**r for r in range(3)) for j in rows[1])
    moments = mul(tr(test), test)
    check(moments == ((2, 0, 2), (0, 2, 0), (2, 0, 2)), "trace moments")
    check(index((moments, (), ())) == 0 and rank(moments) == 2, "square trace")
    reject("reverse order", "unsafe remainder", verify_safe, leg_problem(bad)[0], ())
    reject("fractional jump", "integral jumps", leg_problem, ((Q(1, 2),),))
    reject("unbalanced edge", "unit determinant", check_square, diag((1, 2)), i,
           diag((1, 2)), i)
    reject("different transports", "flatness", check_square, l, i, i, i)


def surface():
    one, h, e, t = basis = eye(4)
    degrees = (0, 1, 1, 2)

    def times(x, y):
        a, b, c, d = x
        u, v, w, z = y
        return (a*u, a*v+b*u, a*w+c*u, a*z+b*v-c*w+d*u)

    def pairing(x, y):
        return times(x, y)[-1]

    f = diag(tuple(3**r for r in degrees))
    involution = diag((1, 1, -1, 1))
    for x, y in product(basis, repeat=2):
        check(times(x, y) == times(y, x) and times(one, x) == x, "unital product")
        for operator in (f, involution):
            check(act(operator, times(x, y)) == times(act(operator, x), act(operator, y)),
                  "algebra map")
        for z in basis:
            check(times(x, times(y, z)) == times(times(x, y), z), "associativity")
    b = tuple(tuple(pairing(x, y) for y in basis) for x in basis)
    check(rank(b) == 4 and times(h, h) == t and not any(times(h, e)), "Lefschetz")
    check(times(e, e) == scale(t, -1) and pairing(one, t) == -pairing(e, e) == 1,
          "primitive signs")
    for form in (((pairing(one, t),),), ((-pairing(e, e),),)):
        check(index((form, (), ())) == 0 and rank(form) == 1, "strict primitive")
    check(index((zero(1), (), ())) == rank(zero(1)) == 0, "primitive radical")
    g = [0] * 4
    for u, r in ((one, 0), (e, 1)):
        m = 2-2*r
        v, w = u, 1
        for j in range(m+1):
            if j:
                w *= j * (m-j+1)
            g[basis.index(v)] = w
            v = times(h, v)
        check(not any(v), "primitive exponent")
    check(tuple(g) == (1, 2, 1, 4), "weighted metric")
    for image in ((one, h, t), basis):
        check(all(not any(times(u, v)) or rank(image + (times(u, v),)) == len(image)
                  for u, v in product(image, repeat=2)), "closed image")
        for r in range(3):
            domain = tuple(v for v, j in zip(basis, degrees) if j == r)
            tests = tuple(v for v, j in zip(basis, degrees) if j == 2-r and v in image)
            for selected in (domain, tuple(v for v in domain if v in image)):
                p = tuple(tuple(pairing(x, y) for x in selected) for y in tests)
                data = (gram(diag(g), selected), p, eye(len(selected)))
                check(index(data) == len(selected)-len(tests), "complementary tests")
                if selected != domain:
                    check(index(data) == 0, "perfect image")
                if r == 1 and selected == domain and image != basis:
                    small = data
    check(act(f, e) == scale(e, 3) and act(small[1], (0, 1)) == (0,), "missing class")
    check(index(small) == 1 and index((small[0], diag((1, -1)), eye(2))) == 0,
          "ambient control")
    verify_safe(small, ((0, 1),))
    a = diag((1, -1))
    transport(small, small, a, eye(1), a)
    check(mul(a, a) == eye(2), "surface composition")
    for top in (0, 1, 2):
        # Enumerate ambient grade dimensions of total rank at most four.
        for dims in product(range(1, 5), repeat=top+1):
            if sum(dims) > 4 or dims[0] != 1 or dims != dims[::-1]:
                continue
            powers = top+1
            check(sum(dims) == powers or dims == (1, 2, 1), "first possible omission")
    reject("unsigned primitive", "unsafe remainder", verify_safe, (((pairing(e, e),),),
           (), ()), ())
    reject("fullness from perfect tests", "unpaid equation", verify_safe, small, ())
    return small


def traces(c, limit):
    m = len(c)-1
    s = [m]
    for k in range(1, limit+1):
        s.append(-sum(c[j]*s[k-j] for j in range(1, min(m, k-1)+1))
                 - (k*c[k] if k <= m else 0))
    return tuple(s)


def weil_data(q, c, limit):
    m = len(c)-1
    check(type(q) is int and q > 1 and m > 0 and m % 2 == 0 and c[0] == 1,
          "Weil input")
    check(all(c[m-j] == q**(m//2-j)*c[j] for j in range(m//2+1)), "reciprocity")
    s = traces(c, max(limit*2, m))
    w = tuple(tuple(q**min(i, j)*s[abs(i-j)] for j in range(m)) for i in range(m))
    # Successive powers of X reduced in the monomial basis.
    powers = [unit(m, 0)]
    for k in range(2*limit):
        v = powers[-1]
        powers.append(add((0,) + v[:-1], c[:0:-1], -v[-1]))
    li = []
    for k in range(1, limit+1):
        v = add(powers[0], powers[2*k], -Q(1, q**k))
        value = m-Q(s[2*k], q**k)
        check(pair(w, v, v) == 2*value, "Li square")
        li.append(value)
    return (w, (), ()), s, tuple(li)


def hermite(coeff):
    # Coefficients supplied in increasing order, including binomial factors.
    c = tuple(Q(a, coeff[-1]) for a in coeff[::-1])
    d = len(c)-1
    s = traces(c, 2*d-2)
    return tuple(tuple(s[i+j] for j in range(d)) for i in range(d))


def weil():
    bad, s, li = weil_data(2, (1, -3, 4, -6, 4), 12)
    h = bad[0]
    check(s[:5] == (4, 3, 1, 9, 25), "quartic traces")
    check(li[:2] == (Q(7, 2), Q(-9, 4)), "first Li obstruction")
    f, g = (-6, 4, -3, 2), (2, -3, 1, 0)
    check((pair(h, f, f), pair(h, f, g), pair(h, g, g)) == (-36, 0, 36), "node split")
    check(tuple(principal(h, range(j)) for j in range(1, 4)) == (4, 23, 252),
          "first three minors")
    check(index(bad) == 1, "one exchanged pair")
    verify_safe(bad, (unit(4, 3),))
    good, _, values = weil_data(2, (1, -2, 4, -4, 4), 12)
    check(index(good) == 0 and min(values) >= 0, "circle control")
    for q in range(2, 8):
        for a in range(-8, 9):
            data, _, values = weil_data(q, (1, -a, q), 6)
            check(values[0] == Q(4*q-a*a, q), "degree two")
            check(index(data) == int(values[0] < 0), "quadratic minimality")
    # New basis in the same marked quotient algebra, including marked probes.
    a = ((1, 0, 0, 0), (0, 1, 1, 0), (0, 0, 1, 0), (0, 0, 0, 1))
    inv = ((1, 0, 0, 0), (0, 1, -1, 0), (0, 0, 1, 0), (0, 0, 0, 1))
    new = (gram(h, tr(a)), (), ())
    transport(new, bad, a, (), ())
    transport(bad, new, inv, (), ())
    check(mul(a, inv) == mul(inv, a) == eye(4), "presentation composition")
    check(pair(new[0], act(inv, f), act(inv, f)) == -36, "transported witness")
    check(index((hermite((1, 2, 1)), (), ())) == 0, "Jensen double root")
    check(index((hermite((2, 2, 1)), (), ())) == 1, "Jensen nonreal pair")
    reject("nonreciprocal", "reciprocity", weil_data, 2, (1, -3, 4, -5, 4), 2)
    reject("Li prefix", "unsafe remainder", verify_safe, bad, ())
    reject("wrong negative line", "unsafe sign", verify_bad, bad, (), (g,), 1)
    return bad, f, g



def tensor(atom):
    return tuple(a*b*c for a, b, c in product(*atom))


def evaluation(state):
    return tuple(map(sum, zip(*(tensor(a) for a in state))))


def flip(first, second, i, w):
    j, k = (i+1) % 3, (i+2) % 3
    if first[i] != second[i] or w not in (-1, 1):
        return None
    u, v = list(first), list(second)
    u[j] = add(u[j], v[j], w)
    v[k] = add(v[k], u[k], -w)
    if not any(u[j]) or not any(v[k]):
        return None
    return tuple(u), tuple(v)


def verify_move(parent, child):
    check(len(parent) == len(child), "flip length")
    check(all(all(any(factor) for factor in term) for term in child), "zero factor")
    check(evaluation(parent) == evaluation(child), "changed coefficient")


def graph(library, length):
    states = tuple(combinations_with_replacement(range(len(library)), length))
    edges = {s: set() for s in states}
    for state in states:
        for a, b in permutations(range(length), 2):
            pair0 = library[state[a]], library[state[b]]
            for i, w in product(range(3), (1, -1)):
                child = flip(*pair0, i, w)
                if child is None:
                    continue
                verify_move(pair0, child)
                check(flip(*child, i, -w) == pair0, "reversible move")
                if not all(x in library for x in child):
                    continue
                new = list(state)
                new[a], new[b] = map(library.index, child)
                target = tuple(sorted(new))
                if target != state:
                    edges[state].add(target)
    check(all(s in edges[t] for s in states for t in edges[s]), "undirected graph")
    return edges


def component(edges, start):
    reached = {start}
    todo = [start]
    while todo:
        for v in sorted(edges[todo.pop()]):
            if v not in reached:
                reached.add(v)
                todo.append(v)
    return reached


def require_path(edges, s, t):
    check(t in component(edges, s), "unreachable state")


def count_vector(s):
    return tuple(s.count(i) for i in range(4))


def target222():
    school = tuple((unit(4, 2*i+j), unit(4, 2*j+k), unit(4, 2*k+i))
                   for i, j, k in product(range(2), repeat=3))
    target = tuple(int(i % 2 == j//2 and j % 2 == k//2 and k % 2 == i//2)
                   for i, j, k in product(range(4), repeat=3))
    check(evaluation(school) == target, "multiplication target")
    changed = flip(*school[:2], 0, 1) + school[2:]
    verify_move(school, changed)
    check(evaluation(changed) == target, "all multiplication entries")
    e0, e1 = eye(2)
    terms = ((e1, e0, e0), (e0, e1, e0), (e0, e0, e1))
    z = evaluation(terms)
    check(z == (0, 1, 1, 0, 1, 0, 0, 0), "three-term target")
    for x, y, u in product(eye(2), repeat=3):
        a = ((x[1], x[0]), (x[0], 0))
        b = ((y[0], 0), (y[1], 0))
        c = ((u[0], u[1]), (0, 0))
        abc = mul(mul(a, b), c)
        check(abc[0][0] + abc[1][1] == dot(tensor((x, y, u)), z), "trace restriction")
    for mode in range(3):
        slices = tuple(tuple(z[4*i+2*j+k] for i, j, k in product(range(2), repeat=3)
                             if (i, j, k)[mode] == v) for v in range(2))
        check(index((zero(2), (), tr(slices))) == 2, "flattening")
        check(slices == ((0, 1, 1, 0), (1, 0, 0, 0)), "slice permutation")
    # Coefficients of the homogeneous binary determinant polynomial.
    def minor(v):
        return v[0]*v[3] - v[1]*v[2]
    a, b = slices
    check((minor(a), minor(add(a, b))-minor(a)-minor(b), minor(b)) == (-1, 0, 0),
          "one singular projective point")
    changed = flip(*terms[:2], 2, 1)
    verify_move(terms, changed + terms[2:])
    reject("one sided shear", "changed coefficient", verify_move, terms,
           (changed[0],) + terms[1:])
    reject("dropped term", "flip length", verify_move, terms, terms[:2])
    reject("zero output", "zero factor", verify_move, terms,
           (((0, 0), e0, e0),) + terms[1:])


def tensors():
    target222()
    library = tuple(((1,), (b,), (c,)) for b, c in ((1, 1), (1, 2), (1, 3), (2, 1)))
    x, u, v, y = library
    check(flip(x, u, 0, 1) == (y, x) and flip(x, v, 0, 1) == (y, u), "library moves")
    check(all(flip(u, u, i, w) is None for i, w in product(range(3), (1, -1))),
          "repeated pair")
    edges = graph(library, 2)
    s, t = (0, 2), (1, 1)
    p = ((1,)*4,) + tr(tuple(map(tensor, library)))
    check(act(p, count_vector(s)) == act(p, count_vector(t)) == (2, 4), "same target")
    rel = tuple(add(count_vector(a), count_vector(b), -1)
                for a in edges for b in sorted(edges[a]) if a < b)
    r1, r2 = (0, 1, 0, -1), (1, -1, 1, -1)
    delta = add(count_vector(s), count_vector(t), -1)
    check(len(rel) == 2 and rank(rel) == rank(rel + (r1, r2)) == 2,
          "signed flip span")
    check(add(r2, r1, -1) == delta == (1, -2, 1, 0), "signed cancellation")
    check(rank(p) == 2 and all(not any(act(p, row)) for row in rel), "flip invariants")
    full = (zero(4), p, kernel(rel, 4))
    sub = (zero(4), p, kernel((r1,), 4))
    check(index(full) == 0 and index(sub) == 1, "linear invariant quotient")
    check(any(act(sub[2], delta)) and not any(act(full[2], delta)), "marked move set")
    check(not edges[t] and component(edges, t) == {t}, "isolation")
    reject("false cancellation", "unreachable state", require_path, edges, s, t)
    large = graph(library, 3)
    check((0, 1, 3) in large[(0, 0, 2)] and (0, 1, 1) in large[(0, 1, 3)],
          "one extra copy")
    require_path(large, (0, 0, 2), (0, 1, 1))
    # Edge differences on whole states retain exactly the components.
    states = tuple(edges)
    incidence = tuple(add(unit(len(states), states.index(a)), unit(len(states), states.index(b)), -1)
                      for a in states for b in sorted(edges[a]) if a < b)
    invariant = kernel(incidence, len(states))
    for i, j in combinations(range(len(states)), 2):
        check(all(r[i] == r[j] for r in invariant) == (states[j] in component(edges, states[i])),
              "component separation")
    for length in (0, 1):
        canonical = tuple(st for st in graph(library, length) if 3 not in st)
        check(len({act(p, count_vector(st)) for st in canonical}) == len(canonical),
              "canonical length")
    # Relabel the library, preserving the quotient by transporting its rows.
    a = eye(4)[::-1]
    new = (zero(4), mul(p, a), mul(sub[2], a))
    transport(sub, new, a, eye(2), eye(3))
    check(mul(a, a) == eye(4), "library composition")
    reject("deleted invariant", "unpaid equation", verify_safe, sub, ())
    return sub, delta


def pullback(parts, n):
    h, p, e = zero(n), (), ()
    for (g, r, s), a in parts:
        check(len(a) == len(g) and all(len(v) == n for v in a), "pullback shape")
        h = tuple(add(x, y) for x, y in zip(h, gram(g, tr(a))))
        p += mul(r, a)
        e += mul(s, a)
    return h, p, e


def simultaneous(surface_data, reciprocal, library):
    x, y, z = eye(3)
    leg = leg_problem(((-2,), (2,)))[0]
    w, f, g = reciprocal
    sub, delta = library
    empty = (0,)*3
    parts = ((leg, (empty, x)), (surface_data, (empty, x)),
             (w, tr(((0,)*4, scale(f, Q(1, 6)), scale(g, Q(1, 6))))),
             (sub, tuple(scale(x, c) for c in delta)))
    data = pullback(parts, 3)
    h, p, e = data
    check(rank(p) == 0 and rank(e) == 1 and rank(e + (x,)) == 1, "shared equation")
    check(h == diag((-1, -1, 1)), "shared square")
    check(tuple(index(pullback((part,), 3)) for part in parts) == (1, 1, 1, 1),
          "four separate losses")
    check(index(data) == 2, "joint loss")
    # Independent grades use different inputs and sum to four.
    separate = tuple((d, tuple((0,)*(3*i) + row + (0,)*(9-3*i) for row in a))
                     for i, (d, a) in enumerate(parts))
    check(index(pullback(separate, 12)) == 4, "independent sum")
    cheap = add(y, z, -1)
    good = ((), (cheap,), (cheap, x))
    failed = ((), (z,), (z, x))
    restored = failed + (eye(3),)
    low = solve(data, good)
    check(low[0] == (2, 1, 0) and cost(low, (1, 3)) == 4, "isotropic price")
    check(solve(data, failed) == ((2, 2, 1), None), "frozen negative axis")
    high = solve(data, restored)
    check(high[0] == (2, 2, 1, 0) and cost(high, (1, 3, 5)) == 8, "restored price")
    check_purchase(data, good, low[0], ((1, cheap), (2, x)))
    check_purchase(data, restored, high[0], ((2, x), (3, y)))
    verify_bad(data, (), (x, y), 2)
    verify_bad(data, (cheap,), (x,), 1)
    reject("overpriced rows", "nonoptimal tails", check_purchase, data, good,
           low[0], ((2, cheap), (2, x)))
    reject("underpriced rows", "unavailable row", check_purchase, data, good,
           low[0], ((1, x), (2, cheap)))
    reject("wrong cheap row", "unsafe remainder", verify_safe, data, (x, z))
    reject("wrong price order", "ordered prices", cost, low, (3, 1))


def main():
    global section
    section = "obstruction duality"
    algebra()
    section = "labelled modifications"
    legs()
    section = "graded images"
    a = surface()
    section = "finite Weil and Li"
    b = weil()
    section = "tensor invariants"
    c = tensors()
    section = "joint pullback"
    simultaneous(a, b, c)
    for title, count in counts.items():
        print(f"{title}  {count}")
    print("profiles  (2,1,0) cost 4  (2,2,1) infeasible  (2,2,1,0) cost 8")
    print(f"PASS  {sum(counts.values())} checks  {len(mutations)} mutations rejected")
    print("4 realisations  4 minimal failures  NO_FORCED_LINK")


if __name__ == "__main__":
    main()
