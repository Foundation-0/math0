#!/usr/bin/env python3
"""Independent exact-arithmetic verifier for the Phi_4 / CRT / Phi_6 / Henriksson study.

All arithmetic uses Python integers and fractions.Fraction only.  There are no
floating-point constants, no ``math`` imports and no bare ``assert`` statements;
every failed check raises RuntimeError with a descriptive label.

Sections:
  A. Rank-2 Phi_4 second peak: generator verification for m=2..30, exhaustive
     exact mu(n,2,3) for m=6 (n=216..222) plus negative controls.
  B. All-rank CRT lift dichotomy across R=2..6, m=2..6, 1<=k<=R, together with
     the exact rank-3 table mu(n,3,4) for n=16..24 at m=2.
  C. Phi_6 cyclotomic braid: identities and gcd law for m=1..2000.
  D. Henriksson discriminant identity and exact Sturm root counts on [-2,2]
     for rational samples inside [-1,25/23] and outside the interval.
"""

from fractions import Fraction


class _CheckCounter:
    def __init__(self):
        self.count = 0

    def require(self, condition, label):
        if not condition:
            raise RuntimeError("FAILED: " + label)
        self.count += 1


CHECKS = _CheckCounter()


def check(condition, label):
    CHECKS.require(condition, label)


def gcd(a, b):
    a = abs(a)
    b = abs(b)
    while b:
        a, b = b, a % b
    return a


def centered(x, n):
    """Exact centered absolute residue |x mod n| in {0,...,floor(n/2)}."""
    r = x % n
    if r <= n - r:
        return r
    return n - r


def lambda_inf(vec, n):
    """min_{1 <= j < n} max_i || j * vec_i mod n ||_infty."""
    best = n
    for j in range(1, n):
        mx = 0
        for c in vec:
            v = centered(j * c, n)
            if v > mx:
                mx = v
        if mx < best:
            best = mx
            if best == 0:
                break
    return best


def max_at_multiplier(vec, j, n):
    mx = 0
    for c in vec:
        v = centered(j * c, n)
        if v > mx:
            mx = v
    return mx


def is_primitive(vec, n):
    g = n
    for c in vec:
        g = gcd(g, c)
    return g == 1


# ---------------------------------------------------------------------------
# Exhaustive canonical searches in ranks 2 and 3
# ---------------------------------------------------------------------------

def exact_mu_rank2(n):
    """Exact mu(n,2,3) over primitive triples via sorted absolute residues."""
    h = n // 2
    best = 0
    witness = None
    for a in range(h + 1):
        for b in range(a, h + 1):
            for c in range(b, h + 1):
                if gcd(gcd(a, b), gcd(c, n)) != 1:
                    continue
                mn = n
                for j in range(1, n):
                    mx = centered(j * a, n)
                    v = centered(j * b, n)
                    if v > mx:
                        mx = v
                    if mx < mn:
                        v = centered(j * c, n)
                        if v > mx:
                            mx = v
                    if mx < mn:
                        mn = mx
                        if mn <= best:
                            break
                if mn > best:
                    best = mn
                    witness = (a, b, c)
    return best, witness


def full_mu_rank2(n):
    """Direct full-tuple enumeration, used only on tiny moduli."""
    best = 0
    for a in range(n):
        for b in range(n):
            for c in range(n):
                if not is_primitive((a, b, c), n):
                    continue
                v = lambda_inf((a, b, c), n)
                if v > best:
                    best = v
    return best


def exact_mu_rank3(n):
    """Exact mu(n,3,4) over primitive quadruples via sorted absolute residues."""
    h = n // 2
    best = 0
    witness = None
    for a in range(h + 1):
        for b in range(a, h + 1):
            for c in range(b, h + 1):
                for d in range(c, h + 1):
                    if gcd(gcd(a, b), gcd(c, gcd(d, n))) != 1:
                        continue
                    mn = n
                    for j in range(1, n):
                        mx = centered(j * a, n)
                        v = centered(j * b, n)
                        if v > mx:
                            mx = v
                        v = centered(j * c, n)
                        if v > mx:
                            mx = v
                        v = centered(j * d, n)
                        if v > mx:
                            mx = v
                        if mx < mn:
                            mn = mx
                            if mn <= best:
                                break
                    if mn > best:
                        best = mn
                        witness = (a, b, c, d)
    return best, witness


def full_mu_rank3(n):
    """Direct full-tuple enumeration, used only on tiny moduli."""
    best = 0
    for a in range(n):
        for b in range(n):
            for c in range(n):
                for d in range(n):
                    if not is_primitive((a, b, c, d), n):
                        continue
                    v = lambda_inf((a, b, c, d), n)
                    if v > best:
                        best = v
    return best


def phi4(m):
    return m * m + 1


def phi6(m):
    return m * m - m + 1


# ---------------------------------------------------------------------------
# Section A: Rank-2 Phi_4 second peak
# ---------------------------------------------------------------------------

def section_a():
    # Validate the canonical symmetry reduction against direct full enumeration.
    for n in range(2, 9):
        canon, _ = exact_mu_rank2(n)
        direct = full_mu_rank2(n)
        check(canon == direct, "A symmetry validation rank2 n=%d canon=%d direct=%d" % (n, canon, direct))

    # Closed-form generator c = (1, m, m^2) in (Z / (m(m^2+1)) Z)^3.
    for m in range(2, 31):
        n = m * (m * m + 1)
        q = m * m
        check(n == m ** 3 + m, "A n = m^3 + m at m=%d" % m)
        check(gcd(m, m * m + 1) == 1, "A gcd(m, m^2+1)=1 at m=%d" % m)
        check((m * m + 1) ** 3 - n * n == (m * m + 1) ** 2,
              "A Minkowski gap identity at m=%d" % m)
        lam = lambda_inf((1, m, q), n)
        check(lam == q, "A lambda_inf(1,m,m^2; m(m^2+1)) = m^2 at m=%d got=%d" % (m, lam))
        check(max_at_multiplier((1, m, q), 1, n) == q,
              "A generator attains m^2 at j=1 for m=%d" % m)

    # Negative control: a non-primitive triple cannot realise the peak capacity.
    check(lambda_inf((0, 0, 0), 222) == 0, "A negative control zero triple has lambda 0")
    check(not is_primitive((6, 12, 36), 222), "A negative control non-primitive triple")
    check(lambda_inf((1, 6, 35), 222) < 36, "A negative control perturbed triple fails at n=222")
    for bad_n in range(217, 222):
        check(lambda_inf((1, 6, 36), bad_n) < 36,
              "A negative control same generator fails on cliff n=%d" % bad_n)

    # Exhaustive m=6 block: n = 216..222, q = 36.
    expected_m6 = {
        216: 36,
        217: 32,
        218: 34,
        219: 34,
        220: 35,
        221: 35,
        222: 36,
    }
    got = {}
    for n in range(216, 223):
        mu, witness = exact_mu_rank2(n)
        got[n] = mu
        check(mu == expected_m6[n], "A exact mu(%d,2,3)=%d expected %d" % (n, mu, expected_m6[n]))
        check(lambda_inf(witness, n) == mu, "A witness attains mu at n=%d" % n)
    for n in range(217, 222):
        check(got[n] < 36, "A cliff at n=%d has mu=%d < 36" % (n, got[n]))
    check(got[222] == 36, "A break at n=222 has mu=36")
    check(exact_mu_rank2(222)[1] == (1, 6, 36), "A break witness is canonical (1,6,36)")
    check(222 == 6 * 37 and gcd(6, 37) == 1, "A CRT split 222 = 6 * 37 coprime")
    check(216 == 6 ** 3, "A preceding peak n=216 = 6^3")
    return "generator m=2..30; exhaustive m=6 n=216..222 -> " + " ".join(
        "%d:%d" % (n, got[n]) for n in range(216, 223))


# ---------------------------------------------------------------------------
# Section B: All-rank CRT lift dichotomy and R=3, m=2 table
# ---------------------------------------------------------------------------

def all_multipliers_at_least(vec, n, q):
    order = tuple(reversed(vec))
    for j in range(1, n):
        ok = False
        for c in order:
            if centered(j * c, n) >= q:
                ok = True
                break
        if not ok:
            return False, j
    return True, None


def find_smaller_multiple(vec, n, q):
    order = tuple(reversed(vec))
    for j in range(1, n):
        mx = 0
        for c in order:
            v = centered(j * c, n)
            if v > mx:
                mx = v
            if mx >= q:
                break
        if mx < q:
            return j, mx
    return None, None


def crt_n(m, R, k):
    return (m ** k) * (m ** (R + 1 - k) + 1)


def section_b():
    # Validate rank-3 canonical reduction and small known values.
    for n in range(4, 8):
        canon, _ = exact_mu_rank3(n)
        direct = full_mu_rank3(n)
        check(canon == direct, "B symmetry validation rank3 n=%d canon=%d direct=%d" % (n, canon, direct))
    for n, expected in ((7, 3), (8, 4), (9, 3)):
        mu, _ = exact_mu_rank3(n)
        check(mu == expected, "B rank3 calibration mu(%d,3,4)=%d expected %d" % (n, mu, expected))

    # Exact table for R=3, m=2: n = 16..24, q = 8 = 2^3.
    expected_r3 = {
        16: 8,
        17: 7,
        18: 6,
        19: 7,
        20: 8,
        21: 7,
        22: 8,
        23: 8,
        24: 8,
    }
    r3_table = {}
    for n in range(16, 25):
        mu, witness = exact_mu_rank3(n)
        r3_table[n] = mu
        check(mu == expected_r3[n], "B exact mu(%d,3,4)=%d expected %d" % (n, mu, expected_r3[n]))
        check(lambda_inf(witness, n) == mu, "B rank3 witness attains mu at n=%d" % n)
    check(r3_table[16] == 8, "B rank3 peak n=16 has mu=8")
    check(r3_table[18] == 6, "B first r=m candidate n=18 dips to 6 < 8")
    check(r3_table[20] == 8, "B r=m^2 break n=20 restores mu=8")
    check(r3_table[23] == 8, "B n=23 lies at peak for this table")

    gen_r3 = (1, 2, 4, 8)
    check(lambda_inf(gen_r3, 16) == 8, "B generator lambda at n=16 is 8")
    check(lambda_inf(gen_r3, 18) == 6, "B generator lambda at n=18 is 6")
    check(lambda_inf(gen_r3, 20) == 8, "B generator lambda at n=20 is 8")
    check(lambda_inf(gen_r3, 24) == 8, "B generator lambda at n=24 is 8")

    # All-rank CRT lift dichotomy across R=2..6, m=2..6, 1<=k<=R.
    cases = 0
    for R in range(2, 7):
        for m in range(2, 7):
            q = m ** R
            vec = tuple(m ** i for i in range(R + 1))
            for k in range(1, R + 1):
                n = crt_n(m, R, k)
                check(n == m ** (R + 1) + m ** k,
                      "B modulus formula R=%d m=%d k=%d" % (R, m, k))
                if k >= R - 1:
                    check(n // 2 >= q, "B q<=n/2 R=%d m=%d k=%d" % (R, m, k))
                    check(max_at_multiplier(vec, 1, n) == q,
                          "B j=1 attains q R=%d m=%d k=%d" % (R, m, k))
                    ok, bad_j = all_multipliers_at_least(vec, n, q)
                    check(ok, "B all multipliers >=q R=%d m=%d k=%d bad_j=%s" % (R, m, k, bad_j))
                else:
                    j_bad, mx = find_smaller_multiple(vec, n, q)
                    check(j_bad is not None and mx < q,
                          "B smaller multiple exists R=%d m=%d k=%d" % (R, m, k))
                cases += 1
    return "R=3,m=2 table n=16..24 -> " + " ".join(
        "%d:%d" % (n, r3_table[n]) for n in range(16, 25)) + "; dichotomy cases=%d" % cases


# ---------------------------------------------------------------------------
# Section C: Phi_6 cyclotomic braid
# ---------------------------------------------------------------------------

def section_c():
    for m in range(1, 2001):
        p1 = phi6(m)
        p2 = phi6(2 * m)
        check(m ** 3 + 1 == (m + 1) * p1, "C m^3+1=(m+1)Phi6(m) at m=%d" % m)
        check((2 * m) ** 3 + 1 == (2 * m + 1) * p2,
              "C (2m)^3+1=(2m+1)Phi6(2m) at m=%d" % m)
        check(4 * p1 == (2 * m - 3) * (2 * m + 1) + 7,
              "C 4Phi6(m)=(2m-3)(2m+1)+7 at m=%d" % m)
        expected = 7 if m % 7 == 5 else 1
        check(gcd(p1, p2) == expected,
              "C gcd(Phi6(m),Phi6(2m)) at m=%d expected %d" % (m, expected))
        check((p1 % 7 == 0) == (m % 7 in (3, 5)),
              "C 7|Phi6(m) iff m=3 or 5 mod 7 at m=%d" % m)
        check(((p1 % 7 == 0 and p2 % 7 == 0) == (m % 7 == 5)),
              "C 7 divides both Phi6 values iff m=5 mod 7 at m=%d" % m)

    # Explicit residue controls at the shared-prime and non-shared residues.
    check(gcd(phi6(5), phi6(10)) == 7, "C positive control m=5 shares 7")
    check(phi6(3) % 7 == 0 and phi6(6) % 7 != 0 and gcd(phi6(3), phi6(6)) == 1,
          "C negative control m=3: 7|Phi6(m) alone is not enough for gcd 7")
    check(gcd(phi6(4), phi6(8)) == 1, "C negative control m=4 is coprime")
    check(gcd(phi6(12), phi6(24)) == 7, "C positive control m=12 = 5 mod 7")
    check(gcd(phi6(13), phi6(26)) == 1, "C negative control m=13 = 6 mod 7")
    return "m=1..2000 identities and gcd law; gcd=7 iff m=5 mod 7"


# ---------------------------------------------------------------------------
# Section D: Henriksson discriminant identity and Sturm counts
# ---------------------------------------------------------------------------

def poly_trim(p):
    q = list(p)
    while q and q[-1] == 0:
        q.pop()
    return q


def poly_add(a, b):
    n = len(a)
    if len(b) > n:
        n = len(b)
    r = [Fraction(0)] * n
    for i, x in enumerate(a):
        r[i] += x
    for i, x in enumerate(b):
        r[i] += x
    return poly_trim(r)


def poly_sub(a, b):
    return poly_add(a, [-x for x in b])


def poly_mul(a, b):
    if not a or not b:
        return []
    r = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    r[i + j] += x * y
    return poly_trim(r)


def poly_divmod(a, b):
    a = poly_trim(a)
    b = poly_trim(b)
    if not b:
        raise RuntimeError("poly_divmod: zero divisor")
    if len(a) < len(b):
        return [], a
    q = [Fraction(0)] * (len(a) - len(b) + 1)
    while a and len(a) >= len(b):
        shift = len(a) - len(b)
        c = a[-1] / b[-1]
        q[shift] = c
        for i, bb in enumerate(b):
            a[shift + i] -= c * bb
        a = poly_trim(a)
    return poly_trim(q), a


def poly_gcd(a, b):
    a = poly_trim(a)
    b = poly_trim(b)
    while b:
        _, r = poly_divmod(a, b)
        a, b = b, r
    if a:
        lead = a[-1]
        a = [x / lead for x in a]
    return a


def poly_deriv(a):
    return poly_trim([a[i] * i for i in range(1, len(a))])


def poly_eval(a, x):
    r = Fraction(0)
    for c in reversed(a):
        r = r * x + c
    return r


def cheb2(k):
    """Polynomial 2*T_k(y/2), integer-coefficient Chebyshev rescaled."""
    if k == 0:
        return [Fraction(2)]
    if k == 1:
        return [Fraction(0), Fraction(1)]
    c0 = [Fraction(2)]
    c1 = [Fraction(0), Fraction(1)]
    y = [Fraction(0), Fraction(1)]
    for _ in range(2, k + 1):
        c2 = poly_sub(poly_mul(y, c1), c0)
        c0, c1 = c1, c2
    return c1


def P_t(t):
    c = [Fraction(0)] * 26
    c[0] = Fraction(1)
    c[1] = -t
    c[24] = t
    c[25] = -Fraction(1)
    return poly_trim(c)


def Q_and_h(t):
    P = P_t(t)
    Q, rem = poly_divmod(P, [Fraction(1), Fraction(-1)])
    if rem:
        raise RuntimeError("P_t not divisible by (1-X)")
    Q = poly_trim(Q)
    if len(Q) != 25:
        raise RuntimeError("Q_t degree is not 24")
    for i in range(25):
        if Q[i] != Q[24 - i]:
            raise RuntimeError("Q_t is not reciprocal")
    h = [Q[12]]
    for k in range(1, 13):
        ck = cheb2(k)
        h = poly_add(h, [Q[12 + k] * x for x in ck])
    return Q, poly_trim(h)


def sturm_signature(p):
    p = poly_trim(p)
    if not p:
        raise RuntimeError("zero polynomial in Sturm setup")
    g = poly_gcd(p, poly_deriv(p))
    if len(g) > 1:
        sq, rem = poly_divmod(p, g)
        if rem:
            raise RuntimeError("squarefree division failed")
    else:
        sq = p
    seq = [sq, poly_deriv(sq)]
    while seq[-1]:
        _, r = poly_divmod(seq[-2], seq[-1])
        if not r:
            break
        seq.append([-x for x in r])
    return poly_trim(sq), seq


def sturm_variations(seq, x):
    signs = []
    for p in seq:
        v = poly_eval(p, x)
        if v > 0:
            signs.append(1)
        elif v < 0:
            signs.append(-1)
    changes = 0
    for i in range(1, len(signs)):
        if signs[i] != signs[i - 1]:
            changes += 1
    return changes


def root_count_closed(seq, lo, hi):
    count = sturm_variations(seq, lo) - sturm_variations(seq, hi)
    if poly_eval(seq[0], lo) == 0:
        count += 1
    return count


def henriksson_decision(t):
    Q, h = Q_and_h(t)
    if len(h) - 1 != 12:
        return False, len(h) - 1, None, None
    sq, seq = sturm_signature(h)
    count = root_count_closed(seq, Fraction(-2), Fraction(2))
    degree = len(sq) - 1
    return (count == degree), len(h) - 1, count, degree


def section_d():
    # Exact polynomial identity in the parameter t.
    A = [Fraction(25), Fraction(0), Fraction(23)]
    B = [Fraction(0), Fraction(0), Fraction(2300)]
    C = [Fraction(-25), Fraction(0), Fraction(23)]
    lhs = poly_sub(poly_mul(A, A), B)
    rhs = poly_mul(C, C)
    check(lhs == rhs, "D (23t^2+25)^2 - 2300t^2 = (23t^2-25)^2 as polynomials")
    check(lhs == [Fraction(625), Fraction(0), Fraction(-1150), Fraction(0), Fraction(529)],
          "D expanded discriminant polynomial coefficients")
    check((23 * 25 * 25 + 25 * 23 * 23) ** 2 - 2300 * 25 * 25 * 23 * 23 ==
          (23 * 25 * 25 - 25 * 23 * 23) ** 2,
          "D homogeneous boundary identity at rational parameter 25/23")

    # Verify the reciprocal transform Q_t(X)=X^12 h(X+1/X) at rational points.
    for t in (Fraction(-1), Fraction(0), Fraction(1), Fraction(25, 23), Fraction(5, 4)):
        Q, h = Q_and_h(t)
        for X in (Fraction(2), Fraction(3), Fraction(1, 2), Fraction(-2)):
            lhs_eval = poly_eval(Q, X)
            rhs_eval = (X ** 12) * poly_eval(h, X + Fraction(1, 1) / X)
            check(lhs_eval == rhs_eval,
                  "D Q_t(X)=X^12 h(X+1/X) at t=%s X=%s" % (t, X))

    inside = [
        Fraction(-1),
        Fraction(-23, 24),
        Fraction(-1, 2),
        Fraction(0),
        Fraction(1, 2),
        Fraction(23, 24),
        Fraction(1),
        Fraction(24, 23),
        Fraction(25, 24),
        Fraction(13, 12),
        Fraction(23, 22),
        Fraction(25, 23),
    ]
    outside = [
        Fraction(-26, 23),
        Fraction(-5, 4),
        Fraction(-2),
        Fraction(26, 23),
        Fraction(11, 10),
        Fraction(5, 4),
        Fraction(3, 2),
        Fraction(2),
    ]
    check(len(inside) >= 12, "D at least 12 inside rational samples")
    check(len(outside) >= 8, "D at least 8 outside rational samples")

    lo = Fraction(-1)
    hi = Fraction(25, 23)
    for t in inside:
        check(lo <= t <= hi, "D inside sample in [-1,25/23]: %s" % t)
        ok, deg_h, cnt, deg_sq = henriksson_decision(t)
        check(deg_h == 12, "D inside sample deg h=12 at t=%s" % t)
        check(deg_sq == 12, "D inside sample squarefree deg=12 at t=%s" % t)
        check(cnt == deg_sq, "D inside sample all 12 roots in [-2,2] at t=%s" % t)
        check(ok, "D inside sample on circle at t=%s" % t)

    for t in outside:
        check(t < lo or t > hi, "D outside sample outside [-1,25/23]: %s" % t)
        ok, deg_h, cnt, deg_sq = henriksson_decision(t)
        check(deg_h == 12, "D outside sample deg h=12 at t=%s" % t)
        check(cnt is not None and cnt < deg_sq,
              "D outside sample has root leaving [-2,2] at t=%s count=%s deg=%s" % (t, cnt, deg_sq))
        check(not ok, "D outside sample rejected by on-circle test at t=%s" % t)

    return "discriminant identity; 12/12 inside samples on-circle; 8/8 outside rejected"


def main():
    print("PHI4 / ALL-RANK CRT / PHI6 / HENRIKSSON EXACT VERIFIER")
    print("A " + section_a())
    print("B " + section_b())
    print("C " + section_c())
    print("D " + section_d())
    print("ALL PASS checks=%d" % CHECKS.count)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
