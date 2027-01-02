#!/usr/bin/env python3
"""Deterministic finite checks, no sampling or external packages.

A relation is a tuple of row bitsets. Term primitives are NOR and product.
Independent specifications use Python predicates on the actual finite sets.
The finite examples do not model a nonempty pair-closed transitive universe.
"""
from collections import Counter
from itertools import permutations, product

counts = Counter()


def check(group, condition, *context):
    if not condition:
        raise ArithmeticError((group, context))
    counts[group] += 1


def bits(row):
    while row:
        low = row & -row
        yield low.bit_length() - 1
        row ^= low


def mask(indices):
    out = 0
    for i in indices:
        out |= 1 << i
    return out


def matrix(n, test):
    return tuple(mask(j for j in range(n) if test(i, j)) for i in range(n))


def unpack(n, k):
    return tuple((k >> (n * i)) & ((1 << n) - 1) for i in range(n))


def edges(r):
    return {(i, j) for i, row in enumerate(r) for j in bits(row)}


def nor(r, s):
    allbits = (1 << len(r)) - 1
    return tuple(allbits ^ (a | b) for a, b in zip(r, s, strict=True))


def mul(r, s):
    memo = {0: 0}
    out = []
    for row in r:
        if row not in memo:
            val = 0
            for k in bits(row):
                val |= s[k]
            memo[row] = val
        out.append(memo[row])
    return tuple(out)


def neg(r):
    return nor(r, r)


def join(r, s):
    return neg(nor(r, s))


def meet(r, s):
    return nor(neg(r), neg(s))


def sub(r, s):
    return meet(r, s) == r


def converse(r):
    # Semantic reference only.
    t = [0] * len(r)
    for i, row in enumerate(r):
        for j in bits(row):
            t[j] |= 1 << i
    return tuple(t)


def point(n, i):
    return tuple(1 << i if j == i else 0 for j in range(n))


def constants(e):
    bot = nor(e, neg(e))
    return bot, neg(bot)


def sandwich(p, r, q):
    return mul(mul(p, r), q)


def singleton(p, eye, top):
    return (sub(p, eye) and sandwich(top, p, top) == top
            and sub(sandwich(p, top, p), eye))


def weak_point(p, e, top):
    return (sandwich(top, p, top) == top and sub(mul(e, p), e)
            and sub(mul(neg(e), p), neg(e)) and sandwich(p, top, p) == p)


def star(r, s, t):
    return nor(mul(r, s), t)


class Term:
    """Store both orientations by syntax. T never transposes a result matrix."""

    def __init__(self, forward, backward):
        self.f = forward
        self.b = backward

    def T(self):
        return Term(self.b, self.f)

    def __invert__(self):
        return Term(neg(self.f), neg(self.b))

    def __or__(self, other):
        return Term(join(self.f, other.f), join(self.b, other.b))

    def __and__(self, other):
        return Term(meet(self.f, other.f), meet(self.b, other.b))

    def __matmul__(self, other):
        return Term(mul(self.f, other.f), mul(other.b, self.b))


def agree(r, s):
    return ~(r @ ~s.T()) & ~(~r @ s.T())


def HF(*args):
    return frozenset(args)


def kur(x, y):
    return HF(HF(x), HF(x, y))


o = HF()
one = HF(o)
two = HF(o, one)


def powerset(d):
    seq = tuple(d)
    return tuple(frozenset(seq[i] for i in bits(b)) for b in range(1 << len(seq)))


class Model:
    def __init__(self, d):
        self.d = d
        self.a = powerset(d)
        self.n = len(self.a)
        self.ix = {x: i for i, x in enumerate(self.a)}
        self.e = Term(self.spec(lambda x, y: x in y),
                      self.spec(lambda x, y: y in x))
        self.m = self.e.T()
        self.top = self.e | ~self.e
        self.eye = agree(self.m, self.m)
        self.live = self.eye & (self.e @ self.top)

    def spec(self, pred):
        return matrix(self.n, lambda i, j: pred(self.a[i], self.a[j]))

    def diag(self, x):
        p = point(self.n, self.ix[x])
        return Term(p, p)

    def verify(self, name, term, pred):
        expected = self.spec(pred)
        check(name, term.f == expected and term.b == converse(expected), self.n)

    def tags(self, t):
        b = agree(self.eye | (self.top @ self.diag(t)), self.m)
        k = self.live @ agree(b | (self.top @ self.diag(HF(t))), self.m)
        p = agree(self.m @ k.T(), self.m)
        return b, k, p


def finite_models():
    # Every finite transitive set can be built in a topological order.
    level = {o}
    for size in range(5):
        following = set()
        for d in level:
            check("transitive", len(d) == size and all(x <= d for x in d))
            m = Model(d)
            e, back = m.e, m.m
            m.verify("subset", ~(back @ ~e), lambda x, y: x <= y)
            m.verify("identity", m.eye, lambda x, y: x == y)
            m.verify("live", m.live, lambda x, y: x == y and x in d)
            check("finite_obstruction", (not d) == all(kur(x, x) in d for x in d))
            if not d:
                check("empty_D", m.a == (o,) and m.eye.f == m.top.f)
            for x in m.a:
                for y in m.a:
                    r = m.diag(x) @ m.top @ m.diag(y)
                    check("matrix_units", edges(r.f) == {(m.ix[x], m.ix[y])}
                          and r.b == converse(r.f))
            for t in (o, one):
                if t in d and HF(t) in m.ix:
                    verify_tags(m, t)
            for x in powerset(d):
                if x not in d:
                    following.add(d | HF(x))
        level = following


def verify_tags(m, t):
    b, k, p = m.tags(t)
    m.verify("doubleton", b, lambda x, y: y == HF(x, t))
    m.verify("fixed_tag", k, lambda x, y: x in m.d and y == kur(t, x))
    decoded = {z: frozenset(u for u in m.d if kur(t, u) in z) for z in m.a}
    m.verify("projection", p, lambda z, x: decoded[z] == x)
    for row, z in zip(p.f, m.a, strict=True):
        check("project_rows", row == 1 << m.ix[decoded[z]])
    return p


def projections():
    base = HF(o, one)
    d = base | HF(HF(one), two) | frozenset(kur(i, x) for i in base for x in base)
    check("tag_domain", len(d) == 7 and all(x <= d for x in d))
    m = Model(d)
    p, q = (verify_tags(m, i) for i in (o, one))
    both = p.T() @ q
    m.verify("paired_range", both, lambda x, y: x <= base and y <= base)
    check("truncation", both.f != m.top.f and kur(d, d) not in m.ix)
    diagonal = m.eye & (p @ m.e @ q.T())
    equality = m.eye & (p @ q.T())
    m.verify("tuple_atom", diagonal, lambda z, w: z == w and
             frozenset(u for u in base if kur(o, u) in z) in
             frozenset(v for v in base if kur(one, v) in z))
    same_first = p @ p.T()
    exists_second = m.eye & (same_first @ diagonal @ m.top)
    for x, y in product(powerset(base), repeat=2):
        z = frozenset(kur(o, u) for u in x) | frozenset(kur(one, v) for v in y)
        i = m.ix[z]
        check("roundtrip", p.f[i] == 1 << m.ix[x] and q.f[i] == 1 << m.ix[y])
        check("tuple_equality", bool(equality.f[i]) == (x == y))
        check("cylindrify", bool(exists_second.f[i]) ==
              any(x in w for w in powerset(base)))
    b, k, _ = m.tags(o)
    bad = agree(b | (m.top @ m.diag(one)), m.m)
    check("guard_trap", bad.f[m.ix[d]] != 0 and k.f[m.ix[d]] == 0)
    tiny = Model(base)
    check("no_pairing", (tiny.tags(o)[2].T() @ tiny.tags(one)[2]).f != tiny.top.f)


def closure(n, generators):
    """Least Boolean subalgebra closed under product, represented by its atoms.

    Split blocks by generators and products of blocks. Product distributes
    over finite unions, so stability of the blocks is sufficient.
    """
    parts = [((1 << n) - 1,) * n]

    def split(s):
        new = []
        for r in parts:
            for side in (s, neg(s)):
                x = meet(r, side)
                if any(x):
                    new.append(x)
        parts[:] = new

    for g in generators:
        split(g)
    while True:
        old = tuple(parts)
        for r, s in product(old, repeat=2):
            split(mul(r, s))
        if len(parts) == len(old):
            return parts


def generated_tests():
    for d in (o, HF(o), HF(o, one)):
        m = Model(d)
        n = m.n
        points = [point(n, i) for i in range(n)]
        for extra in ([], [m.m.f]):
            parts = closure(n, [m.e.f] + extra + points)
            check("full_finite", len(parts) == n * n)
            unions = [(0,) * n]
            for atom in parts:
                unions += [join(r, atom) for r in unions]
            check("all_unions", len(set(unions)) == 1 << (n * n))
    m = Model(HF(o, one))
    g = [m.e.f] + [m.diag(x).f for x in m.d]
    parts = closure(m.n, g)
    i, j = (m.ix[x] for x in m.a if x not in m.d)
    check("limited_names", all(r[i] == r[j] for r in parts)
          and m.m.f[i] != m.m.f[j] and m.eye.f[i] != m.eye.f[j])
    check("restore_converse", len(closure(m.n, g + [m.m.f])) == m.n ** 2)


def exhaustive():
    for n in (1, 2, 3, 4):
        eye = matrix(n, lambda i, j: i == j)
        bot, top = constants(eye)
        pts = {point(n, i) for i in range(n)}
        # Test all binary relations as candidate images, including non-diagonals.
        frame = {1: o, 2: HF(o), 4: HF(o, one)}
        e = Model(frame[n]).e.f if n in frame else matrix(n, lambda i, j: i < j)
        rel = [unpack(n, k) for k in range(1 << (n * n))]
        for r in rel:
            check("points", singleton(r, eye, top) == (r in pts))
            check("weak_points", weak_point(r, e, top) == (r in pts))
            check("nonempty", (sandwich(top, r, top) == top) == any(r))
            right = mul(e, r) == e and mul(neg(e), r) == neg(e)
            check("right_unit", right == (r == eye))
        if n > 3:
            continue
        for r in rel:
            rt = converse(r)
            nr = neg(r)
            extensional = len(set(rt)) == n
            for s in rel:
                ns = neg(s)
                test = (meet(mul(r, ns), eye) == bot and
                        meet(mul(nr, s), eye) == bot)
                check("transpose", test == (s == rt))
                right = mul(r, s) == r and mul(nr, s) == nr
                expected = all(rt[i] == rt[j] for i, j in edges(s)) and all(converse(s))
                check("unit_characterization", right == expected)
                if extensional:
                    check("extensional", right == (s == eye))
                expected_product = matrix(n, lambda i, j: any(
                    r[i] & (1 << k) and s[k] & (1 << j) for k in range(n)))
                check("product", expected_product == mul(r, s))


def homomorphisms():
    m = Model(HF(o))
    rel = [unpack(2, k) for k in range(16)]
    unit = [rel[1 << i] for i in range(4)]
    # A finite NOR endomorphism is inverse image by a map of the four cells.
    survivors = fixed = 0
    for f in product(range(4), repeat=4):
        table = {r: rel[mask(i for i, cell in enumerate(f) if k & (1 << cell))]
                 for k, r in enumerate(rel)}
        atom_test = all(table[mul(r, s)] == mul(table[r], table[s])
                        for r, s in product(unit, repeat=2))
        full_test = all(table[mul(r, s)] == mul(table[r], table[s])
                        for r, s in product(rel, repeat=2))
        check("cell_maps", atom_test == full_test)
        check("nor_maps", all(table[nor(r, s)] == nor(table[r], table[s])
                              for r, s in product(rel, repeat=2)))
        if not full_test:
            continue
        survivors += 1
        fixed += int(table[m.e.f] == m.e.f)
        check("injective", len(set(table.values())) == 16)
        check("hom_unit", table[m.eye.f] == m.eye.f)
        check("hom_transpose", all(table[converse(r)] == converse(table[r]) for r in rel))
        pts = [point(2, i) for i in range(2)]
        j = tuple(pts.index(table[p]) for p in pts)
        check("point_map", j in set(permutations(range(2))) and
              (j == (0, 1)) == all(table[r] == r for r in rel))
        for r in rel:
            for a, b in product(range(2), repeat=2):
                check("trace", ((a, b) in edges(r)) == ((j[a], j[b]) in edges(table[r])))
    check("hom_totals", (survivors, fixed) == (2, 1))
    for r, s in product(rel, repeat=2):
        bot, top = constants(r)
        check("one_operation", star(bot, bot, star(r, s, bot)) == mul(r, s)
              and star(m.eye.f, r, s) == nor(r, s))
        check("forced_constants", (star(s, s, r) == r and star(r, r, r) == s)
              == (r == bot and s == top))


def traps():
    m = Model(HF(o))
    e, eye = m.e.f, m.eye.f
    bot, top = constants(e)
    partial = point(2, m.ix[one])
    check("missing_empty", mul(e, partial) == e and mul(neg(e), partial) != neg(e))
    # Both left and right equations can fail to pin I on a nonextensional frame.
    check("twins", all(mul(top, r) == r == mul(r, top) for r in (bot, top))
          and top != eye)
    # Nontransitivity can hide the only member of a subset of D.
    bad = Model(HF(one))
    check("hidden_member", not any(bad.e.f) and bad.eye.f == bad.top.f)
    check("one_sided", meet(mul(bot, neg(top)), eye) == bot
          and meet(mul(neg(bot), top), eye) != bot)
    check("multiple", sub(eye, eye) and sandwich(top, eye, top) == top
          and not sub(sandwich(eye, top, eye), eye))
    # On the composition-only reduct, a constant empty map for empty E works.
    empty = Model(o)
    z = empty.e.f
    check("drop_nor", mul(z, z) == z and neg(z) != z and empty.eye.f != z)
    # A nonempty transitive example showing that multiplication alone
    # cannot GENERATE complement, I, or top from E and matrix units.
    units = {point(2, 0), point(2, 1), e, converse(e), bot}
    check("drop_nor_generation", all(mul(r, s) in units for r, s in product(units, repeat=2))
          and eye not in units and top not in units and neg(e) not in units)
    # A coordinate evaluation followed by constant filling preserves NOR only.
    def evaluation(r):
        return top if r[0] & 1 else bot
    check("nor_only", all(evaluation(nor(r, s)) == nor(evaluation(r), evaluation(s))
                           for r, s in product(units, repeat=2))
          and evaluation(mul(e, converse(e))) != mul(evaluation(e), evaluation(converse(e))))
    # Dropping composition permits a nonidentity NOR map even while fixing E.
    def flip(r):
        return ((r[0] & 2) | (r[1] >> 1), (r[1] & 1) | ((r[0] & 1) << 1))
    check("drop_composition", flip(e) == e and flip(point(2, 0)) == point(2, 1)
          and flip(mul(e, converse(e))) != mul(flip(e), flip(converse(e)))
          and all(flip(nor(r, s)) == nor(flip(r), flip(s))
                  for r, s in product(units, repeat=2)))


def main():
    finite_models()
    projections()
    generated_tests()
    exhaustive()
    homomorphisms()
    traps()
    for group, number in sorted(counts.items()):
        print(f"{group} {number}")
    print(f"PASS {sum(counts.values())} checks in {len(counts)} groups")


if __name__ == "__main__":
    main()
