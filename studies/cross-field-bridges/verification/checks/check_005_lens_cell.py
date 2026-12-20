"""Claim 5 (lens cell). All Fractions."""
import sys
import random
from fractions import Fraction as Fr


def fail(msg):
    print("FAIL " + msg)
    sys.exit(1)


def mm(X, Y):
    return [[X[0][0] * Y[0][0] + X[0][1] * Y[1][0], X[0][0] * Y[0][1] + X[0][1] * Y[1][1]],
            [X[1][0] * Y[0][0] + X[1][1] * Y[1][0], X[1][0] * Y[0][1] + X[1][1] * Y[1][1]]]


def tr(X):
    return X[0][0] + X[1][1]


def det(X):
    return X[0][0] * X[1][1] - X[0][1] * X[1][0]


def H(s):
    return [[Fr(1), Fr(0)], [Fr(s), Fr(1)]]


def T(A, B, s):
    return tr(mm(mm(H(-s), A), mm(H(s), B)))


def J(t):
    return [[Fr(t), Fr(-1)], [Fr(1), Fr(0)]]


def rand_fr(rng, big=6):
    return Fr(rng.randrange(-big, big + 1), rng.randrange(1, 5))


def rand_sl2(rng):
    while True:
        a, b, c = rand_fr(rng), rand_fr(rng), rand_fr(rng)
        if a == 0:
            continue
        d = (1 + b * c) / a
        M = [[a, b], [c, d]]
        if det(M) != 1:
            fail("construction")
        return M


def coeffs(A, B):
    T0 = tr(mm(A, B))
    L = A[0][1] * (B[0][0] - B[1][1]) + (A[1][1] - A[0][0]) * B[0][1]
    P = A[0][1] * B[0][1]
    return T0, L, P


def lhs_stable(A, B, k):
    """exact: -2<=q(s)<=2 for all s in [min(0,k), max(0,k)] via endpoints + vertex."""
    T0, L, P = coeffs(A, B)
    lo, hi = (min(Fr(0), k), max(Fr(0), k))
    q = lambda s: T0 + L * s - P * s * s
    pts = [lo, hi]
    if P != 0:
        v = L / (2 * P)
        if lo < v < hi:
            pts.append(v)
    return all(-2 <= q(s) <= 2 for s in pts)


def rhs_rule(A, B, k, mode="full"):
    T0, L, P = coeffs(A, B)
    for e in (1, -1):
        al = 2 + e * T0
        be = 2 * al + e * L * k
        ga = al + e * L * k - e * P * k * k
        if mode == "full":
            ok = al >= 0 and ga >= 0 and (be >= 0 or be * be <= 4 * al * ga)
        elif mode == "no_disc":
            ok = al >= 0 and ga >= 0
        elif mode == "beta_only":
            ok = al >= 0 and ga >= 0 and be >= 0
        elif mode == "swap_sign":
            ok = al >= 0 and ga >= 0 and (be >= 0 or be * be >= 4 * al * ga)
        if not ok:
            return False
    return True


def main():
    rng = random.Random(55555)
    # ---- (a) ----
    na = 0
    for _ in range(3000):
        A, B = rand_sl2(rng), rand_sl2(rng)
        T0, L, P = coeffs(A, B)
        if T0 != tr(mm(A, B)):
            fail("T0")
        for s in (Fr(0), Fr(1), Fr(-1), Fr(2), Fr(1, 3), rand_fr(rng), rand_fr(rng)):
            na += 1
            if T(A, B, s) != T0 + L * s - P * s * s:
                fail("(a) identity fails A=%s B=%s s=%s" % (A, B, s))
    print("(a) identity verified on 3000 random rational SL2 pairs x 7 s-values = %d evals (seed 55555); degree 2 in s so 3 pts already determine it" % na)
    # control: sign flip of L, and coefficient on s^2
    A, B = rand_sl2(rng), rand_sl2(rng)
    bad_L = bad_P = 0
    for _ in range(200):
        A, B = rand_sl2(rng), rand_sl2(rng)
        T0, L, P = coeffs(A, B)
        s = rand_fr(rng) + 1
        if T(A, B, s) != T0 - L * s - P * s * s:
            bad_L += 1
        if T(A, B, s) != T0 + L * s + P * s * s:
            bad_P += 1
    if bad_L == 0 or bad_P == 0:
        fail("control (a) not rejected")
    print("(a) controls (L sign flipped, +P s^2) rejected (%d, %d of 200 differ)" % (bad_L, bad_P))
    # ---- (b) ----
    nb = 0
    for _ in range(3000):
        d = rand_fr(rng)
        s = rand_fr(rng)
        Aa = [[Fr(1), d], [Fr(0), Fr(1)]]
        t = T(Aa, Aa, s)
        if t != 2 - d * d * s * s:
            fail("(b) formula")
        if (t * t <= 4) != (abs(s * d) <= 2):
            fail("(b) equivalence d=%s s=%s" % (d, s))
        nb += 1
    for d in (Fr(1), Fr(2, 3), Fr(-5, 7), Fr(3)):
        for s in (2 / d, -2 / d, 2 / d + Fr(1, 10 ** 9), 2 / d - Fr(1, 10 ** 9)):
            Aa = [[Fr(1), d], [Fr(0), Fr(1)]]
            t = T(Aa, Aa, s)
            if (t * t <= 4) != (abs(s * d) <= 2):
                fail("(b) boundary")
            nb += 1
    print("(b) %d cases incl. exact boundary |sd|=2 and +-1e-9 around it" % nb)
    Aa = [[Fr(1), Fr(1)], [Fr(0), Fr(1)]]
    if not (T(Aa, Aa, Fr(2)) ** 2 <= 4 and T(Aa, Aa, Fr(21, 10)) ** 2 > 4):
        fail("(b) sanity")
    # control: claim |sd|<=1 must be rejected
    if all((T(Aa, Aa, s) ** 2 <= 4) == (abs(s) <= 1) for s in (Fr(3, 2), Fr(2))):
        fail("(b) control")
    print("(b) control (|sd|<=1 instead of <=2) rejected")
    # ---- (c) ----
    stats = {"stable": 0, "unstable": 0, "tangent_beta": 0, "endpoint_eq": 0, "interior_vertex_in_range": 0}
    ncase = 0
    mats = []
    # small-integer SL2 matrices
    rngI = range(-3, 4)
    for a in rngI:
        for b in rngI:
            for c in rngI:
                for d in rngI:
                    if a * d - b * c == 1:
                        mats.append([[Fr(a), Fr(b)], [Fr(c), Fr(d)]])
    print("(c) integer SL2 matrices with entries in [-3,3]:", len(mats))

    def test(A, B, k):
        nonlocal ncase
        l = lhs_stable(A, B, k)
        r = rhs_rule(A, B, k)
        ncase += 1
        if l != r:
            fail("(c) disagreement A=%s B=%s k=%s lhs=%s rhs=%s" % (A, B, k, l, r))
        stats["stable" if l else "unstable"] += 1
        T0, L, P = coeffs(A, B)
        for e in (1, -1):
            al = 2 + e * T0
            be = 2 * al + e * L * k
            ga = al + e * L * k - e * P * k * k
            if be < 0 and be * be == 4 * al * ga and al > 0:
                stats["tangent_beta"] += 1
            if al == 0 or ga == 0:
                stats["endpoint_eq"] += 1
        if P != 0 and L / (2 * P) * (1 if k >= 0 else 1) and min(0, k) < L / (2 * P) < max(0, k):
            stats["interior_vertex_in_range"] += 1
        return l, r

    # mutants tracking
    mut_disagree = {m: 0 for m in ("no_disc", "beta_only", "swap_sign")}

    def test_mut(A, B, k):
        l = lhs_stable(A, B, k)
        for m in mut_disagree:
            if rhs_rule(A, B, k, m) != l:
                mut_disagree[m] += 1

    # integer matrices with structured k (vertex, endpoints of stability) for dense boundary hits
    sub = mats[::3]
    for A in sub:
        for B in mats[::5]:
            T0, L, P = coeffs(A, B)
            ks = {Fr(1), Fr(-1), Fr(2), Fr(1, 2), Fr(0), Fr(5, 3)}
            if P != 0:
                v = L / (2 * P)
                ks.add(v)
                ks.add(2 * v)
                ks.add(-v)
                # k where q(k)=+-2 exactly if rational root: solve P k^2 - L k + (e*2 - T0)=0 via integer sqrt
                for tgt in (2, -2):
                    disc = L * L - 4 * P * (tgt - T0)
                    if disc >= 0:
                        num, den = disc.numerator, disc.denominator
                        from math import isqrt
                        sn, sd = isqrt(num), isqrt(den)
                        if sn * sn == num and sd * sd == den:
                            root = Fr(sn, sd)
                            for sgn in (1, -1):
                                ks.add((L + sgn * root) / (2 * P))
            for k in ks:
                test(A, B, k)
                test_mut(A, B, k)
    for _ in range(40000):
        A, B = rand_sl2(rng), rand_sl2(rng)
        k = rand_fr(rng, 3) * rng.choice((1, -1, Fr(1, 7)))
        test(A, B, k)
        test_mut(A, B, k)
    print("(c) %d (A,B,k) cases; LHS (endpoints+vertex, exact) == RHS rule in every case" % ncase)
    print("(c) coverage:", stats)
    if stats["stable"] < 1000 or stats["unstable"] < 1000:
        fail("(c) sample imbalance")
    print("(c) mutant rules disagree with LHS (rejected):", mut_disagree)
    if any(v == 0 for v in mut_disagree.values()):
        fail("(c) a control mutant was not rejected")
    # ---- (d) ----
    def prod(ms):
        r = ms[0]
        for m in ms[1:]:
            r = mm(r, m)
        return r
    A = prod([J(4), J(Fr(1, 4)), J(4), J(0)])
    B = prod([J(6), J(Fr(-1, 2)), J(Fr(-21, 8))])
    if det(A) != 1 or det(B) != 1:
        fail("(d) det")
    pts = [Fr(0), Fr(1), Fr(-1), Fr(2), Fr(1, 2), Fr(1, 3), Fr(-7, 5), Fr(10)]
    for s in pts:
        if T(A, B, s) != Fr(1, 4) + 16 * s * (1 - s):
            fail("(d) T(s) mismatch at s=%s: %s" % (s, T(A, B, s)))
    print("(d) A =", A, " B =", B, "; T(s) = 1/4+16s(1-s) at %d points (quadratic: 3 suffice)" % len(pts))
    Bbad = prod([J(6), J(Fr(-1, 2)), J(Fr(21, 8))])
    if all(T(A, Bbad, s) == Fr(1, 4) + 16 * s * (1 - s) for s in pts):
        fail("(d) control 1")
    if all(T(A, B, s) == Fr(1, 4) + 16 * s * (1 + s) for s in pts):
        fail("(d) control 2")
    print("(d) controls (J(21/8) sign flipped; 16s(1+s)) rejected")
    print("PASS check_005_lens_cell")


main()
