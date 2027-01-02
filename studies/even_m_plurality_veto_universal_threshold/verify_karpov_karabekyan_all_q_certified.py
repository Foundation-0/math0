#!/usr/bin/env python3
"""Exact regression tests for the even plurality-with-veto theorem.

Only the accompanying mathematical proof quantifies over arbitrary q.
This file uses independent fixed-electorate and sumset tests, with no input files.
All cut positions are counted from the low-score end. Bit j denotes integer j.
"""

from functools import cache
from itertools import combinations
from math import gcd, lcm

LAST_Q = 16
FULL_Q = 8


def check(ok, *details):
    if not ok:
        raise ArithmeticError(details)


def bits(word):
    while word:
        low = word & -word
        yield low.bit_length() - 1
        word -= low


def classes(m, cuts):
    return tuple(b - a for a, b in zip((0,) + cuts, cuts + (m,)))


def positions(levels):
    if not levels or any(type(w) is not int or w < 1 for w in levels):
        raise ValueError("expected positive integer class sizes")
    m = sum(levels)
    if m < 3:
        raise ValueError("at least three alternatives required")
    return m, tuple(sum(levels[:j]) for j in range(1, len(levels)))


def bounds(q):
    h = q * (q + 1) // 2
    two = q * q - (4 if q % 2 else 1)
    three = (q - 1) * (q + 3) // 2 if q % 2 else h - 1
    return 2, two, three, h


def oracle(m):
    """Minimize positive mass over every possible location of zero.

    A side with positive gaps at widths W has generating series
    product_{w in W} z^w/(1-z^w). Solve each geometric recurrence by
    fixed-point iteration with shifts of width w, truncating above cap.
    """
    cap = m * m // 4
    mask = (2 << cap) - 1

    @cache
    def side(widths):
        if not widths:
            return 1
        if sum(widths) > cap:
            return 0
        w = widths[-1]
        reached = (side(widths[:-1]) << w) & mask
        while True:
            more = reached | ((reached << w) & mask)
            if more == reached:
                return reached
            reached = more

    def minimum(cuts):
        if not cuts:
            return 2  # positive electorates only
        rev = tuple(m - w for w in reversed(cuts))
        common = 0
        for j in range(1, len(cuts) + 1):
            # Negative prefix ends at cuts[j-1]. Either the next class
            # is zero, or positive scores start at this same boundary.
            neg = side(cuts[:j])
            common |= neg & (side(rev[:-j]) | side(rev[:len(cuts) + 1 - j]))
        check(common > 0, "mass cap exhausted", m, cuts)
        return (common & -common).bit_length() - 1

    return minimum, side


def direct_ballots():
    """Enumerate all profiles up to score permutation using every bottom/top pair."""
    tests = 0
    for m in range(3, 9):
        minimum, _ = oracle(m)
        patterns = (tuple(i + 1 for i in bits(w)) for w in range(1 << (m - 1)))
        mins = {s: minimum(s) for s in patterns}
        states = {(0,) * m}
        for n in range(1, 7):
            after = set()
            for row in states:
                for bot in range(m):
                    for top in range(m):
                        if bot == top:
                            continue
                        d = list(row)
                        d[bot] -= 1
                        d[top] += 1
                        after.add(tuple(sorted(d)))
            states = after
            seen = set()
            for row in states:
                check(sum(row) == 0 and sum(max(x, 0) for x in row) <= n, row)
                seen.add(tuple(i for i in range(1, m) if row[i - 1] < row[i]))
            check(seen == {s for s in mins if mins[s] <= n}, "ballot DP", n, m)
            if n == 1:
                check(seen == {(1, m - 1)}, "one voter", m)
            tests += len(mins)
    return tests


def survivors(q, side):
    """Exact batched certification below H = q(q+1)/2.

    A pattern is uniquely (left subset, central cut flag, reflected right
    subset). For each left subset, keep an entire row of right subsets in
    one integer. Remove a pair only with a common positive mass < H.
    A central cut may be used on either side or both. In its absence
    the central class is assigned zero. Return all unresolved patterns.
    """
    h = q * (q + 1) // 2
    mass_mask = (1 << h) - 2
    size = 1 << (q - 1)
    half = [tuple(i + 1 for i in bits(w)) for w in range(size)]
    plain = [side(a) & mass_mask for a in half]
    extra = [side(a + (q,)) & mass_mask for a in half]

    def transpose(rows):
        columns = [0] * h
        # Pool identical attainable masses before transposing.
        labels = {}
        for j, row in enumerate(rows):
            labels[row] = labels.get(row, 0) | (1 << j)
        for row, label in labels.items():
            for u in bits(row):
                columns[u] |= label
        return columns

    right = transpose(plain)
    extended = transpose(extra)
    full = (1 << size) - 1

    @cache
    def hits(row, use_extra=False):
        columns = extended if use_extra else right
        union = 0
        for u in bits(row):
            union |= columns[u]
        return union

    remaining = set()
    count = 0
    reflected = [tuple(2 * q - i for i in reversed(a)) for a in half]
    for j, a in enumerate(half):
        absent = hits(plain[j])
        present = hits(extra[j]) | hits(plain[j] | extra[j], True)
        count += absent.bit_count() + present.bit_count()
        for left, done in ((a, absent), (a + (q,), present)):
            for b in bits(full ^ done):
                remaining.add(left + reflected[b])
    check(count + len(remaining) == 2 * size * size == 1 << (2 * q - 1), q)
    hits.cache_clear()
    return remaining


def census(q):
    m = 2 * q
    minimum, side = oracle(m)
    remaining = survivors(q, side)
    h = q * (q + 1) // 2
    num = 1 << (m - 1)
    if q <= FULL_Q:
        for w in range(num):
            s = tuple(i + 1 for i in bits(w))
            n = minimum(s)
            check(s in remaining or n < h, "false pruning", q, s)
            if len(s) >= 3:
                check(n <= h, "four or more", q, s, n)
    # Every small T is evaluated directly, even when already certified.
    small = {s for r in range(3) for s in combinations(range(1, m), r)}
    need = remaining | small
    maxima = [0] * 4
    peak = 0
    champions = set()
    for s in need:
        # Negating all scores and reversing the blocks preserves the minimum.
        if len(s) >= 3 and s[0] + s[-1] > m:
            mate = tuple(m - i for i in reversed(s))
            check(mate in remaining and mate[0] + mate[-1] < m, "reversal", s)
            continue
        n = minimum(s)
        kind = min(len(s), 3)
        if len(s) == 1:
            check(n == lcm(s[0], m - s[0]), "two levels", s)
        if n > peak:
            peak = n
            champions.clear()
        if n == peak:
            pattern = classes(m, s)
            champions.add(pattern)
            if len(s) >= 3 and s[0] + s[-1] < m:
                champions.add(pattern[::-1])
        maxima[kind] = max(maxima[kind], n)
    # Every omitted pattern costs < H, and this one achieves H.
    strict = tuple(range(1, m))
    check(strict in remaining and minimum(strict) == h, "strict", q)
    check(tuple(maxima) == bounds(q), "strata", q, maxima)
    check(minimum((q - 1, q)) == maxima[2], "three-level witness", q)
    delta = 2 if q % 2 else 1
    pair = (q - delta, q + delta)
    expected = {pair, pair[::-1]}
    if q == 2:
        expected.add((1,) * m)
    if q == 3:
        expected = {(1,) * m, (2, 1, 3), (3, 1, 2)}
    check(champions == expected, "universal maximizers", q, champions)
    check(peak == (6 if q == 3 else q * q - delta * delta), "universal", q)
    print(m, num, len(remaining), *maxima, peak)
    side.cache_clear()
    return num


def polynomial_tests():
    """Integer Newton coefficients on nonnegative orthants.

    All expressions below have degree at most three in each variable by
    inspection. Their forward differences at zero are their coefficients
    in the products of binomial polynomials. Zero coefficients certify an
    identity. Nonnegative coefficients certify a nonnegative polynomial.
    """
    def test(name, arity, f, mode="zero"):
        def coefficients(xs):
            if len(xs) == arity:
                return [f(*xs)]
            rows = [coefficients(xs + (j,)) for j in range(4)]
            out = []
            while rows:
                out.extend(rows[0])
                rows = [[y - x for x, y in zip(a, b)] for a, b in zip(rows, rows[1:])]
            return out

        c = coefficients(())
        check(all(type(x) is int for x in c), name)
        if mode == "zero":
            check(not any(c), name, c)
        else:
            check(min(c) >= 0 and (mode == "weak" or c[0] > 0), name, c)

    test("balanced product", 2, lambda q, d: (q-d)*(q+d) - q*q + d*d)
    test("central two-level comparison", 1, lambda x: (x+2)**2 - 1 - (x+2), "strict")
    test("odd central comparison", 1, lambda x: (x+3)**2 - 4 - (x+3), "strict")
    test("odd adjacent comparison", 1,
         lambda x: 2*((x+3)**2 - 4) - ((x+3)**2 - 1), "strict")
    test("next distance", 1, lambda x: (x+3)**2 - 4, "strict")
    test("kernel sum", 2, lambda b, c: b*(b+1)*c + b*c*(c-1) - (b+c)*b*c)
    test("kernel peak", 2, lambda q, d: q*q - (q-d)*(q+d) - d*d)
    test("dense remainder", 1, lambda d: (d+1)**2 - (d+1), "weak")
    test("sumset squeeze", 2, lambda r, t: 2*(r+t-1) - 2*(r+1) - 2*(t-2))
    test("short route squeeze", 2,
         lambda r, q: 2*(r+1) + 2*(2*q-2-r-2) - (4*q-6))
    test("short route contradiction", 1, lambda u: 4*(u+4)-6 - 2*(u+4), "strict")
    test("short route cost", 1, lambda u: (u+4)**2-4 - (u+4)*(u+3), "weak")
    test("atom contradiction", 3, lambda h, k, z: 2*(h+k) - (z+k) - (2*h+k-z))
    test("distance floor before rounding", 1, lambda q: (q-1)**2 - 4*(q-2) - (q-3)**2)
    test("boundary loss", 3, lambda q, d, f:
         (q+2)*d*d + (q-d)*f - q*(q-2)
         - ((q+2)*d*(d-1) + 4*d + (q-d)*(f-q+2)))
    test("positive displacement", 2,
         lambda u, v: (u+2)*(v+1)*v + 4*(v+1), "strict")
    test("collision b=2a", 2, lambda q, a: (q-2)*2*a + a + 3*a - 2*q*a)
    test("three-level even peak", 1,
         lambda q: q*q-1 + q-1 - (q*(q+1)-2))
    test("three-level odd peak", 1,
         lambda q: q*q-1 + 2*(q-1) - (q-1)*(q+3))
    test("odd peak vs strict", 1,
         lambda q: (q-1)*(q+3) - q*(q+1) - (q-3))
    test("strict separation", 1,
         lambda u: 2*((u+4)**2-4) - (u+4)*(u+5), "strict")
    test("odd separation", 1,
         lambda u: 2*((u+4)**2-4) - (u+3)*(u+7), "strict")


def arithmetic_tests():
    polynomial_tests()
    for q in range(2, 257):
        m = 2*q
        _, two, three, h = bounds(q)
        gap = 1 + q % 2
        check(gcd(q-gap, q+gap) == 1, "coprime", q)
        for a in range(1, m):
            b = m-a
            d = abs(q-a)
            value = a*b // gcd(a, b)
            check(value == lcm(a, b) <= two and (value == two) == (d == gap), q, a)
        check(max(three, h) == (h if not q % 2 or q == 3 else three), q)
        if q >= 4:
            check(max(three, h) < q*q-4, "separation", q)
            f = (q-1)**2 // 4
            check(f == q-2 + (q-3)**2 // 4 and (f == q-2) == (q == 4), q)
            for d in range(q):
                loss = (q+2)*d*d + (q-d)*f
                check(loss >= q*(q-2) and (loss == q*(q-2)) == (q == 4 and d == 0), q, d)
        for r in range(2, q-1):
            t = q+1-r
            check(t >= 3 and m - 2*(r+1) == 2*(t-2), q, r)
        if q <= 18:
            for b in range(m+1):
                row = [kernel(m, b, a) for a in range(m)]
                d = abs(q-b)
                check(max(row) == q*q-d*d and 2*sum(row) == m*b*(m-b), q, b)
                check(2*row[q] == m*(q-d), q, b)
                for a, v in enumerate(row):
                    check(v >= 0 and v + (q-d)*abs(a-b) <= q*q-d*d, q, a, b)
                    check(all(v+w >= row[(a+c) % m] for c, w in enumerate(row)), "subadditivity")
    for q in (10**6, 10**6+1, 10**50, 10**50+1):
        _, two, three, h = bounds(q)
        a = q-1
        y = 1 + q % 2
        check(lcm(q-y, q+y) == two > max(three, h), q)
        check((a*q + y*q) % (2*q) == 0 and gcd(a, q) == 1, q)
        check(q*kernel(2*q, a, a) + y*kernel(2*q, a, q) == 2*q*three, q)


def kernel(m, b, a):
    """m times the contribution to minus the prefix sum."""
    return min(a, b) * (m - max(a, b))


def atom_tests():
    """Test the minimal expansion argument on every generating B up to order 9."""
    tested = 0
    for m in range(3, 10):
        group = frozenset(range(m))
        subsets = [frozenset(bits(w)) for w in range(1, 1 << m)]
        for b in subsets:
            if 0 not in b or len(b) == m or gcd(m, *b) != 1:
                continue
            # Translation permits minimization among X containing zero.
            images = {x: {(u+v) % m for u in x for v in b} for x in subsets if 0 in x}
            k, size = min((len(z)-len(x), len(x)) for x, z in images.items() if z != group)
            for a, z in images.items():
                if len(a) != size or len(z) != size+k or z == group:
                    continue
                dual = frozenset(-v % m for v in group - z)
                dual_image = {(u+v) % m for u in dual for v in b}
                check(dual_image.isdisjoint({-v % m for v in a}), "dual")
                check(len(dual_image) == len(dual)+k and len(dual) >= size, "minimal")
                for j in group:
                    other = frozenset((u+j) % m for u in a)
                    if a & other:
                        check(a == other, "overlap", m, b, a, j)
                check(m >= 2*size+k and k >= size and k % size == 0, "atom", m, b)
                check(len(b) <= size+k, "cover")
                if len(b) >= 4 and k <= 2:
                    check(m % 2 == 0 and a == {0, m//2} and b == z and len(b) == 4, b)
            tested += 1
    return tested


def shortest(m, s):
    """A shortest additive completion of the mandatory unit gaps."""
    x = -sum(s) % m
    paths = {0: ()}
    layer = {0}
    while x not in paths:
        nxt = set()
        for p in layer:
            for a in s:
                y = (p+a) % m
                if y not in paths:
                    paths[y] = paths[p] + (a,)
                    nxt.add(y)
        check(nxt, "unreachable residue", m, s)
        layer = nxt
    return paths[x]


def proof_instance(q, s):
    m = 2*q
    r = len(s)
    _, _, three, h = bounds(q)
    x = -sum(s) % m
    extra = shortest(m, s)
    t = len(extra)
    g = gcd(m, *s)
    base = {0, *s}
    if r >= q:
        check(t <= 2, "dense", s)
        if t == 2:
            missing = set(range(m)) - base
            check(x in missing and (sum(missing)-x) % m == q, "missing residue", s)
            for b in range(m+1):
                check(sum(kernel(m, b, a) for a in missing if a != x) >= kernel(m, b, q), s)
    elif g > 1:
        check(t+r <= m//g <= q, "proper subgroup", s)
    elif r == 2:
        a, c = s
        if t > q-1:
            double = {(u+v) % m for u in base for v in base}
            check(len(double) <= 5 and q in s, "collision", q, s)
            u = a+c-q
            check(q % 2 == 1 and u % 2 == 0 and gcd(u, q) == 1, "parity", q, s)
            check(extra.count(u) == q-1 and extra.count(q) == 1, "forced jumps", s)
        if (a+c) % m == 0:
            check(t == 0, "opposite cuts")
        for u, v in ((a, c), (c, a)):
            if 2*u % m == v:
                check(((q-2)*v + u) % m == x and t <= q-1, "doubling")
            if u == q:
                y = 1 + (v+1) % 2
                check((v*q + q*y) % m == 0, "central parity")
        if c-a == q:
            check((x-(q-2)*a) % q == 0 and t <= q-2, "opposite lifts")
    elif r == q-1:
        check(t <= 3, "half size", q, s)
        if t == 3:
            check(s != (3, 4, 5) or q != 4, "equality")
            for b in range(m+1):
                check(sum(abs(a-b) for a in s) >= r*r//4, "distinct", s)
    else:
        limit = q+1-r
        check(limit >= 3 and t <= limit, "sparse", q, s)
        if r == 3 and q in s and s[2] == s[0]+q:
            check((x-(q-2)*s[0]) % q == 0 and t <= q-2, "two cosets", s)
    jumps = s + extra
    check(sum(jumps) % m == 0, "integrality")
    score = sum(jumps)//m - len(jumps)
    row = []
    for i in range(m):
        score += jumps.count(i)
        row.append(score)
    check(sum(row) == 0 and tuple(i for i in range(1, m) if row[i] > row[i-1]) == s, row)
    mass = sum(max(0, v) for v in row)
    check(max(map(abs, row)) <= mass <= (three if r == 2 else h), "cost", q, s, mass)
    # Prefix identity on all small examples and at both peaks for larger triples.
    for b in (range(m+1) if q <= 6 else s):
        check(sum(kernel(m, b, a) for a in jumps) == -m*sum(row[:b]), "prefix", q, b)
    if s == (q-1, q):
        check(mass == three, "lower bound", q)
    if r == m-1:
        check(mass == h, "strict lower bound", q)


def proof_tests():
    total = 0
    for q in range(2, 21):
        m = 2*q
        for r in (range(2, m) if q <= 6 else (2,)):
            for s in combinations(range(1, m), r):
                proof_instance(q, s)
                total += 1
        if q >= 5:
            proof_instance(q, (1, q, q+1))
            total += 1
    for q in (97, 128, 257):
        for s in ((q-1, q), (1, q, q+1), (2, 4, 6),
                  tuple(range(1, q)), tuple(range(1, q+1)), tuple(range(1, 2*q))):
            proof_instance(q, s)
            total += 1
    return total


def traps():
    def cost(*levels):
        m, s = positions(levels)
        return oracle(m)[0](s)

    def rejected(levels):
        try:
            positions(levels)
        except ValueError:
            return True
        return False

    tests = (
        ("zero and empty classes", rejected((1, 0, 3)) and rejected(())),
        ("one-voter tie impossible", cost(4) == 2),
        ("one-voter middle tie essential", cost(1, 2, 1) == 1),
        ("a central zero is optional", cost(2, 2) == 2),
        ("LCM can be below product", cost(4, 6) == 12 < 24),
        ("coprime jump multiplicity", cost(3, 7) == cost(7, 3) == 21 > 20),
        ("strict order also extremal at four", cost(1, 1, 1, 1) == 3),
        ("six defeats odd shortcut", cost(*([1]*6)) == cost(2, 1, 3) == cost(3, 1, 2) == 6 > 5),
        ("symmetry alone misses odd obstruction", cost(4, 1, 5) == cost(5, 1, 4) == 16 > 15),
        ("even adjacent triple falls short", cost(5, 1, 6) == 20 < 21),
        ("two extra cuts need not suffice", len(shortest(8, (1, 3, 5))) == 3),
        ("diameter exception for two cuts", len(shortest(10, (4, 5))) == 5),
        ("sorting blocks destroys the order", cost(1, 2, 3) == 3 < cost(2, 1, 3) == 6),
    )
    for name, fired in tests:
        check(fired, "missed trap", name)
    return len(tests)


def main():
    arithmetic_tests()
    print("Arithmetic and polynomial certificates PASS")
    print("Generating sets", atom_tests(), "gap witnesses", proof_tests())
    print("Direct ballot comparisons", direct_ballots(), "traps", traps())
    print("m patterns unresolved T1 T2 T3 T4plus universal")
    covered = sum(census(q) for q in range(2, LAST_Q + 1))
    check(covered == 8*((4**(LAST_Q-1)-1)//3), "coverage")
    print("PASS patterns", covered, "unpruned through", 2*FULL_Q, "batched through", 2*LAST_Q)


if __name__ == "__main__":
    main()
