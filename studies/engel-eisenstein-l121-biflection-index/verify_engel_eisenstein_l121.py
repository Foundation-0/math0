#!/usr/bin/env python3
"""Exact-arithmetic checker for Eisenstein arithmetic and finite examples.

Finite arithmetic cross-checks of the Lean module, plus separate sampled reflection, braid and lattice calculations; no index theorem.
E = Z[omega] with omega^2 + omega + 1 = 0; elements are pairs (a, b) meaning
a + b*omega. Python standard library only; exact int and fractions.Fraction
arithmetic; no floats, no asserts, no randomness, no timestamps, no paths in
the output. Deterministic fixed sample data only.
"""

import sys
from fractions import Fraction

CHECK_COUNT = 0


def check(cond, label):
    global CHECK_COUNT
    if cond:
        CHECK_COUNT += 1
    else:
        sys.stderr.write("FAIL: " + label + "\n")
        raise SystemExit(1)


class TrapFired(Exception):
    pass


def rejected(cond):
    """Raise TrapFired when the (mutant) condition does not hold."""
    if not cond:
        raise TrapFired()


def expect_fail(label, fn):
    global CHECK_COUNT
    try:
        fn()
    except TrapFired:
        CHECK_COUNT += 1
        return
    except Exception:
        sys.stderr.write("FAIL: trap errored unexpectedly: " + label + "\n")
        raise SystemExit(1)
    sys.stderr.write("FAIL: mutation trap did not fire: " + label + "\n")
    raise SystemExit(1)


class E(object):
    """Element a + b*omega of Z[omega], with omega^2 + omega + 1 = 0.

    Coefficients may be int or fractions.Fraction; all operations are exact.
    """

    __slots__ = ("a", "b")

    def __init__(self, a, b):
        self.a = a
        self.b = b

    def __add__(self, other):
        return E(self.a + other.a, self.b + other.b)

    def __sub__(self, other):
        return E(self.a - other.a, self.b - other.b)

    def __neg__(self):
        return E(-self.a, -self.b)

    def __mul__(self, other):
        a = self.a
        b = self.b
        c = other.a
        d = other.b
        return E(a * c - b * d, a * d + b * c - b * d)

    def conj(self):
        return E(self.a - self.b, -self.b)

    def norm(self):
        a = self.a
        b = self.b
        return a * a - a * b + b * b

    def __eq__(self, other):
        return self.a == other.a and self.b == other.b

    def __ne__(self, other):
        return self.a != other.a or self.b != other.b

    def __repr__(self):
        return "E(%r, %r)" % (self.a, self.b)


ZERO = E(0, 0)
ONE = E(1, 0)
MINUS_ONE = E(-1, 0)
TWO = E(2, 0)
FOUR = E(4, 0)
OMEGA = E(0, 1)
OMEGA2 = E(-1, -1)
THETA = E(1, 2)


# --------------------------------------------------------------------------
# Section 1: Eisenstein ring arithmetic
# --------------------------------------------------------------------------

def section1():
    grid = [E(a, b) for a in range(-3, 4) for b in range(-3, 4)]
    extra = [E(7, -5), E(10, 10), E(-12, 4), E(100, -37), E(5, 12), E(-8, -8)]
    samples = grid + extra

    for x in samples:
        check(x + ZERO == x, "s1-add-zero")
        check(ZERO + x == x, "s1-zero-add")
        check(x * ONE == x, "s1-mul-one")
        check(ONE * x == x, "s1-one-mul")
        check(x * ZERO == ZERO, "s1-mul-zero")
        check(ZERO * x == ZERO, "s1-zero-mul")
        check(x - x == ZERO, "s1-sub-self")
        check(x + (-x) == ZERO, "s1-add-neg")
        check(x.conj().conj() == x, "s1-conj-involutive")
        check(x * x.conj() == E(x.norm(), 0), "s1-xconjx-norm")
        check(x.norm() >= 0, "s1-norm-nonneg")

    for x in samples:
        for y in samples:
            check(x + y == y + x, "s1-add-comm")
            check(x * y == y * x, "s1-mul-comm")
            check((x + y).conj() == x.conj() + y.conj(), "s1-conj-add")
            check((x * y).conj() == x.conj() * y.conj(), "s1-conj-mul")
            check((x * y).norm() == x.norm() * y.norm(), "s1-norm-mul")

    for x in grid:
        for y in grid:
            for z in grid:
                check((x + y) + z == x + (y + z), "s1-add-assoc")
                check((x * y) * z == x * (y * z), "s1-mul-assoc")
                check(x * (y + z) == x * y + x * z, "s1-distrib-left")
                check((x + y) * z == x * z + y * z, "s1-distrib-right")

    anchors = [ONE, OMEGA, THETA, E(2, -1)]
    for x in extra:
        for y in samples:
            for z in anchors:
                check((x + y) + z == x + (y + z), "s1-add-assoc-x")
                check((x * y) * z == x * (y * z), "s1-mul-assoc-x")
                check(x * (y + z) == x * y + x * z, "s1-distrib-left-x")
                check((x + y) * z == x * z + y * z, "s1-distrib-right-x")

    check(OMEGA * OMEGA + OMEGA + ONE == ZERO, "s1-omega-relation")
    check(OMEGA * OMEGA * OMEGA == ONE, "s1-omega-cubed")
    check(OMEGA2 == OMEGA * OMEGA, "s1-omega2-def")
    check(THETA * THETA == E(-3, 0), "s1-theta-squared")
    check(THETA.conj() == -THETA, "s1-theta-conj")
    check(THETA.norm() == 3, "s1-theta-norm")
    check(THETA + THETA.conj() == ZERO, "s1-theta-trace")

    for x in grid:
        check((x.norm() == 0) == (x == ZERO), "s1-norm-zero-iff")

    six = [E(1, 0), E(-1, 0), E(0, 1), E(0, -1), E(-1, -1), E(1, 1)]
    for x in six:
        check(x.norm() == 1, "s1-unit-norm")
    grid4 = [E(a, b) for a in range(-4, 5) for b in range(-4, 5)]
    for x in grid4:
        check((x.norm() == 1) == (x in six), "s1-unit-class")
    for x in six:
        for y in six:
            check(x * y in six, "s1-unit-closure")

    for a in range(-6, 7):
        for b in range(-6, 7):
            n = E(a, b).norm()
            check(n % 3 != 2, "s1-inert-ne2")
            check(n % 3 == 0 or n % 3 == 1, "s1-inert-member")

    for x in grid:
        a = x.a
        b = x.b
        n = x.norm()
        check(2 * n == (a - b) * (a - b) + a * a + b * b, "s1-norm-id2")
        check(4 * n == (2 * a - b) * (2 * a - b) + 3 * b * b, "s1-norm-id4")


# --------------------------------------------------------------------------
# Section 2: Finite Hermitian reflection and braid samples (V = E x E)
# --------------------------------------------------------------------------

def vadd(x, y):
    return (x[0] + y[0], x[1] + y[1])


def vsub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def vneg(x):
    return (-x[0], -x[1])


def vsmul(c, x):
    return (c * x[0], c * x[1])


def h2(x, y):
    return x[0] * y[0].conj() + x[1] * y[1].conj()


def bif(r, v):
    return vsub(v, vsmul(h2(v, r), r))


def section2():
    vecs = [
        (ONE, ZERO),
        (ZERO, ONE),
        (ONE, ONE),
        (ONE, MINUS_ONE),
        (OMEGA, ONE),
        (ONE, OMEGA),
        (THETA, E(2, -1)),
        (E(2, 3), E(-1, 2)),
    ]
    scalars = [ONE, MINUS_ONE, OMEGA, THETA, E(2, -1)]

    for x in vecs:
        for y in vecs:
            check(h2(y, x) == h2(x, y).conj(), "s2-h-hermitian")
            for c in scalars:
                check(h2(vsmul(c, x), y) == c * h2(x, y), "s2-h-linear-first")
                check(h2(x, vsmul(c, y)) == c.conj() * h2(x, y), "s2-h-conjlinear-second")
    for x in vecs:
        for y in vecs:
            for z in vecs:
                check(h2(vadd(x, y), z) == h2(x, z) + h2(y, z), "s2-h-additive-first")

    roots = [(ONE, ONE), (ONE, OMEGA), (OMEGA, ONE), (ONE, MINUS_ONE)]
    for r in roots:
        check(h2(r, r) == TWO, "s2-root-norm2")
        check(bif(r, r) == vneg(r), "s2-bif-root-neg")
        for v in vecs:
            check(bif(r, bif(r, v)) == v, "s2-bif-involution")
        for u in vecs:
            for v in vecs:
                check(h2(bif(r, u), bif(r, v)) == h2(u, v), "s2-bif-isometry")

    ortho = [
        ((ONE, ONE), (ONE, MINUS_ONE)),
        ((ONE, MINUS_ONE), (ONE, ONE)),
        ((ONE, OMEGA), (E(1, 1), ONE)),
        ((OMEGA, ONE), (ONE, E(1, 1))),
    ]
    for r, v in ortho:
        check(h2(v, r) == ZERO, "s2-ortho-sample")
        check(bif(r, v) == v, "s2-bif-fixes-ortho")

    rcom = (ONE, ONE)
    tcom = (ONE, MINUS_ONE)
    check(h2(rcom, rcom) == TWO, "s2-comm-r-root")
    check(h2(tcom, tcom) == TWO, "s2-comm-t-root")
    check(h2(rcom, tcom) == ZERO, "s2-comm-h-rt")
    check(h2(tcom, rcom) == ZERO, "s2-comm-h-tr")
    for v in vecs:
        check(bif(rcom, bif(tcom, v)) == bif(tcom, bif(rcom, v)), "s2-bif-commute")

    rbr = (ONE, OMEGA)
    tbr = (OMEGA, ONE)
    check(h2(rbr, rbr) == TWO, "s2-braid-r-root")
    check(h2(tbr, tbr) == TWO, "s2-braid-t-root")
    check(h2(rbr, tbr) == MINUS_ONE, "s2-braid-h-rt")
    check(h2(rbr, tbr).norm() == 1, "s2-braid-nnorm1")
    for v in vecs:
        check(bif(rbr, bif(tbr, bif(rbr, v))) == bif(tbr, bif(rbr, bif(tbr, v))),
              "s2-braid-rel")
        w = bif(rbr, bif(tbr, v))
        w = bif(rbr, bif(tbr, w))
        w = bif(rbr, bif(tbr, w))
        check(w == v, "s2-braid-order3")

    u = (ONE, ZERO)
    w = (ZERO, ONE)
    check(h2(u, u) == ONE, "s2-unit-u")
    check(h2(w, w) == ONE, "s2-unit-w")
    check(h2(u, w) == ZERO, "s2-unit-ortho")
    r = vsub(u, w)
    check(h2(r, r) == TWO, "s2-interchange-root")
    check(bif(r, u) == w, "s2-interchange-u")
    check(bif(r, w) == u, "s2-interchange-w")


# --------------------------------------------------------------------------
# Section 3: Fixed lattice-model samples in E^13 with J = (1^12, -1), C = diag(omega*I_12, 1)
# --------------------------------------------------------------------------

def h13(x, y):
    s = ZERO
    for i in range(12):
        s = s + x[i] * y[i].conj()
    return s - x[12] * y[12].conj()


def c_act(x, u):
    return tuple(u * x[i] for i in range(12)) + (x[12],)


def e_div(x, k):
    if x.a % k == 0 and x.b % k == 0:
        return E(x.a // k, x.b // k)
    return None


def d12_witnesses(Y):
    qs = []
    for i in range(12):
        for j in range(i + 1, 12):
            q = e_div(Y[i] - Y[j], 2)
            if q is None:
                return None
            qs.append((i, j, q))
    s = ZERO
    for i in range(12):
        s = s + Y[i]
    q4 = e_div(s, 4)
    if q4 is None:
        return None
    return (qs, s, q4)


def section3():
    samples = [
        tuple([ONE] * 12) + (ZERO,),
        tuple(E(i % 3 - 1, (i * 7) % 5 - 2) for i in range(12)) + (THETA,),
        tuple([ZERO, ZERO, ZERO, OMEGA] + [ZERO] * 8) + (E(2, -1),),
        tuple(E(i, -i) for i in range(12)) + (E(1, 1),),
        tuple(E(2, i - 6) for i in range(12)) + (MINUS_ONE,),
    ]
    for x in samples:
        cx = c_act(x, OMEGA)
        check(h13(cx, cx) == h13(x, x), "s3-c-preserves-h")
        check(c_act(c_act(c_act(x, OMEGA), OMEGA), OMEGA) == x, "s3-c-cubed")
    for x in samples:
        for y in samples:
            check(h13(c_act(x, OMEGA), y) == h13(x, c_act(y, OMEGA2)), "s3-c-adjoint")

    members = [
        tuple([E(2, 0)] * 12),
        tuple([E(1, 1)] * 12),
        tuple([E(1, 0)] * 6 + [E(3, 2)] * 6),
    ]
    nonmembers = [
        tuple([E(1, 0)] + [ZERO] * 11),
        tuple([E(1, 0)] * 11 + [E(3, 0)]),
    ]
    for Y in members:
        w = d12_witnesses(Y)
        check(w is not None, "s3-d12-member")
        qs = w[0]
        s = w[1]
        q4 = w[2]
        for i, j, q in qs:
            check(Y[i] - Y[j] == TWO * q, "s3-d12-diff")
        check(s == FOUR * q4, "s3-d12-sum")
    for Y in nonmembers:
        check(d12_witnesses(Y) is None, "s3-d12-nonmember")

    for Y in members:
        y = tuple(E(Fraction(Y[i].a, 2), Fraction(Y[i].b, 2)) for i in range(12))
        vec = y + (ZERO,)
        hval = h13(vec, vec)
        check(hval.b == 0, "s3-d12-h-real")
        check(isinstance(hval.a, Fraction), "s3-d12-h-fraction")
        check(hval.a.denominator == 1, "s3-d12-h-integral")
        expected = Fraction(sum(Y[i].norm() for i in range(12)), 4)
        check(hval.a == expected, "s3-d12-h-value")
        check(hval == E(int(hval.a), 0), "s3-d12-h-exact-e")
        cvec = c_act(vec, OMEGA)
        check(h13(cvec, cvec) == hval, "s3-d12-c-preserves")


# --------------------------------------------------------------------------
# Section 4: integer identities
# --------------------------------------------------------------------------

def choose(n, k):
    """Binomial coefficient by the Pascal recurrence C(m,j) = C(m-1,j-1)+C(m-1,j)."""
    if k < 0 or k > n:
        return 0
    row = [1]
    for m in range(1, n + 1):
        newrow = [1]
        for j in range(1, m):
            newrow.append(row[j - 1] + row[j])
        newrow.append(1)
        row = newrow
    return row[k]


def section4():
    check(3 ** 13 == 1594323, "s4-3pow13")
    check(choose(14, 2) == 91, "s4-choose-14-2")
    check(choose(7, 2) == 21, "s4-choose-7-2")
    for n in range(0, 21):
        check(2 * choose(n + 2, 2) == (n + 2) * (n + 1), "s4-id-a")
        check(2 * choose(n + 1, 2) == n * (n + 1), "s4-id-b")
    check(21 - 9 == 12, "s4-21-9")
    check(6 * 6 == 36, "s4-6x6")
    check(14 - 1 == 13, "s4-14-1")
    check(2 * 91 == 14 * 13, "s4-2x91")


# --------------------------------------------------------------------------
# Section 5: mutation traps (non-vacuousness)
# --------------------------------------------------------------------------

def section5():
    check(THETA.norm() == 3, "s5-pre-theta-norm")
    expect_fail("s5-trap-theta-norm4",
                lambda: rejected(THETA.norm() == 4))

    def bad_norm(x):
        return x.a * x.a + x.a * x.b + x.b * x.b

    check(bad_norm(THETA) == 7, "s5-badnorm-value")
    check(bad_norm(THETA) != THETA.norm(), "s5-badnorm-differs")
    expect_fail("s5-trap-bad-norm",
                lambda: rejected(bad_norm(THETA) == 3))

    r3 = (THETA, ZERO)
    v3 = (ONE, ZERO)
    check(h2(r3, r3) == E(3, 0), "s5-pre-root3")
    check(h2(v3, r3) != ZERO, "s5-pre-root3-nonvacua")
    expect_fail("s5-trap-involution-norm3",
                lambda: rejected(bif(r3, bif(r3, v3)) == v3))

    r4 = (ONE, ONE)
    t4 = (ONE, MINUS_ONE)
    v4 = (ONE, ZERO)
    check(h2(r4, r4) == TWO, "s5-pre-braid-r")
    check(h2(t4, t4) == TWO, "s5-pre-braid-t")
    check(h2(r4, t4) == ZERO, "s5-pre-braid-h0")
    check(h2(r4, t4).norm() != 1, "s5-pre-braid-nnorm")
    left4 = bif(r4, bif(t4, bif(r4, v4)))
    right4 = bif(t4, bif(r4, bif(t4, v4)))
    check(left4 != right4, "s5-pre-braid-fails")
    expect_fail("s5-trap-braid-nnorm",
                lambda: rejected(left4 == right4))

    u11 = E(1, 1)
    check(u11.norm() == 1, "s5-pre-u11-unit")
    check(u11 * u11 * u11 == MINUS_ONE, "s5-pre-u11-cube")
    check(u11 * u11 * u11 != ONE, "s5-pre-u11-cube-ne1")
    x5 = tuple([ONE] * 12) + (ZERO,)
    y5 = tuple(E(i % 3 - 1, (i * 7) % 5 - 2) for i in range(12)) + (THETA,)
    check(h13(c_act(x5, u11), c_act(x5, u11)) == h13(x5, x5), "s5-pre-u11-preserves-h")
    expect_fail("s5-trap-c-order3",
                lambda: rejected(c_act(c_act(c_act(x5, u11), u11), u11) == x5))
    lhs5 = h13(c_act(x5, u11), y5)
    rhs5 = h13(x5, c_act(y5, OMEGA2))
    check(h13(c_act(x5, OMEGA), y5) == rhs5, "s5-pre-adjoint-true-c")
    check(lhs5 != rhs5, "s5-pre-adjoint-mutant-fails")
    expect_fail("s5-trap-c-adjoint",
                lambda: rejected(lhs5 == rhs5))

    check(THETA.norm() == 3, "s5-pre-theta-mutant")
    hx5 = h13(x5, x5)
    check(hx5 != ZERO, "s5-pre-h-nonvacua")
    hmut5 = h13(c_act(x5, THETA), c_act(x5, THETA))
    check(hmut5 != hx5, "s5-pre-h-mutant-fails")
    expect_fail("s5-trap-c-h-preservation",
                lambda: rejected(hmut5 == hx5))

    check(3 ** 13 == 1594323, "s5-pre-3pow13")
    check(3 ** 13 != 1594324, "s5-pre-3pow13-ne")
    expect_fail("s5-trap-3pow13",
                lambda: rejected(3 ** 13 == 1594324))


# --------------------------------------------------------------------------
# Report
# --------------------------------------------------------------------------

def main():
    sys.stdout.write("engel-eisenstein-l121 exact-arithmetic verifier\n")
    section1()
    sys.stdout.write("section-1 eisenstein-ring-arithmetic ok\n")
    section2()
    sys.stdout.write("section-2 hermitian-biflection-algebra ok\n")
    section3()
    sys.stdout.write("section-3 d12plus-lattice-model ok\n")
    section4()
    sys.stdout.write("section-4 integer-identities ok\n")
    section5()
    sys.stdout.write("section-5 mutation-traps ok\n")
    sys.stdout.write("note: (1,1) has norm 1 so the (1,1)-C mutant still preserves "
                     "h(Cx,Cx); it is caught by the order-3 and adjoint traps, and "
                     "h-preservation is caught by the theta-C mutant\n")
    sys.stdout.write("PASS checks=%d\n" % CHECK_COUNT)


main()
