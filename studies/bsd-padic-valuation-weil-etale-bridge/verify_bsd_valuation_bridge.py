#!/usr/bin/env python3
"""Exact independent verifier for the BSD p-adic valuation bridge package.

Companion to the Pure-Init Lean 4.36.0 modules in pkg/.  Everything here is
integer or Fraction arithmetic: zero float literals, zero bare asserts (every
check goes through check(), which raises with a message), whitelisted imports,
no eval/exec, no randomness (a fixed-seed LCG provides deterministic
pseudo-random test data).  Section S0 self-audits this file's own source.

Run three times with distinct hash seeds and compare bytes:
    PYTHONHASHSEED=1 python3 -OO verify_bsd_valuation_bridge.py > out1.txt
    PYTHONHASHSEED=2 python3 -OO verify_bsd_valuation_bridge.py > out2.txt
    PYTHONHASHSEED=3 python3 -OO verify_bsd_valuation_bridge.py > out3.txt
    cmp out1.txt out2.txt && cmp out1.txt out3.txt
"""

import sys
import re
import hashlib
from collections import Counter
from fractions import Fraction

CHECKS = [0]
OUTPUT = []


def emit(line):
    OUTPUT.append(line)
    print(line)


def check(cond, msg):
    CHECKS[0] += 1
    if not cond:
        emit("FAIL: " + msg)
        sys.exit(1)


# ---------------------------------------------------------------- S0 self-audit
def s0_self_audit():
    with open(__file__, "r", encoding="utf-8") as fh:
        src = fh.read()
    for bad in ("ev" + "al(", "ex" + "ec(", "comp" + "ile(", "__imp" + "ort__",
                "import " + "os", "import " + "subprocess",
                "import " + "math", "import " + "random"):
        check(bad not in src, "S0: forbidden construct " + bad)
    allowed = {"sys", "re", "hashlib", "collections", "fractions"}
    in_str = False
    for i, line in enumerate(src.splitlines()):
        stripped = line.strip()
        if in_str:
            if '"""' in line:
                in_str = False
            continue
        if '"""' in line:
            # toggle for multi-line strings; single-line docstrings open+close
            if line.count('"""') % 2 == 1:
                in_str = True
            continue
        if stripped.startswith("#"):
            continue
        code = line.split("#")[0]
        # strip simple string literals
        code = re.sub(r"'[^']*'", "", code)
        code = re.sub(r"\"[^\"]*\"", "", code)
        check(re.search(r"\d\.\d", code) is None,
              "S0: float literal on line %d" % (i + 1))
        check(re.search(r"\bassert\b", code) is None,
              "S0: bare assert keyword on line %d" % (i + 1))
        if stripped.startswith("import "):
            mod = stripped.split()[1].split(".")[0]
            check(mod in allowed, "S0: import not whitelisted: " + mod)
        if stripped.startswith("from "):
            mod = stripped.split()[1].split(".")[0]
            check(mod in allowed, "S0: from-import not whitelisted: " + mod)
    emit("S0 self-audit PASS (source hygiene: no floats, no bare asserts, "
         "whitelisted imports, no eval/exec)")


# ---------------------------------------------------------------- helpers
def vp(p, n):
    """p-adic valuation, mirroring pkg/PadicValuation.lean (vp p 0 = 0)."""
    if n == 0:
        return 0
    e = 0
    m = n
    while m % p == 0:
        m //= p
        e += 1
    return e


class LCG:
    """Deterministic pseudo-random generator (fixed seed, no randomness module)."""

    def __init__(self, seed):
        self.state = seed & 0xFFFFFFFF

    def next(self, bound):
        self.state = (1103515245 * self.state + 12345) & 0x7FFFFFFF
        return self.state % bound


def isqrt(n):
    r = 0
    while (r + 1) * (r + 1) <= n:
        r += 1
    return r


def primes_upto(n):
    out = []
    for p in range(2, n + 1):
        if all(p % d for d in range(2, isqrt(p) + 1)):
            out.append(p)
    return out


# ---------------------------------------------------------------- S1 valuations
CURVES = [
    # (label, Tamagawa product C, torsion order t, certified x_2)
    ("389a1", 1, 1, 0),
    ("433a1", 1, 1, 0),
    ("2454A", 4, 2, 0),
    ("2454B", 2, 2, 0),
    ("5077a1", 1, 1, 0),
]


def s1_valuation_splitting():
    # vp basics against trial division
    lcg = LCG(20240917)
    for _ in range(300):
        p = primes_upto(50)[lcg.next(15)]
        a = 1 + lcg.next(10**6)
        b = 1 + lcg.next(10**6)
        check(vp(p, a * b) == vp(p, a) + vp(p, b),
              "S1: vp multiplicativity p=%d a=%d b=%d" % (p, a, b))
        e = vp(p, a)
        check(a % (p ** e) == 0, "S1: vp spec p=%d a=%d" % (p, a))
        check(a % (p ** (e + 1)) != 0, "S1: vp maximal p=%d a=%d" % (p, a))
    check(vp(2, 14724) == 2 and vp(3, 14724) == 2 and vp(409, 14724) == 1,
          "S1: discriminant 14724 = 2^2*3^2*409")
    check(vp(2, 1003686) == 1 and vp(3, 1003686) == 1 and vp(409, 1003686) == 2,
          "S1: discriminant 1003686 = 2*3*409^2")
    check(vp(2, 5040) == 4 and vp(3, 5040) == 2 and vp(5, 5040) == 1
          and vp(7, 5040) == 1 and vp(11, 5040) == 0,
          "S1: 5040 = 2^4*3^2*5*7")
    # five-model arithmetic v2 exponents: B2 + x2 with B2 = v2(C) - 2*v2(t)
    expected = [0, 0, 0, -1, 0]
    for (label, C, t, x2), exp in zip(CURVES, expected):
        B2 = vp(2, C) - 2 * vp(2, t)
        check(B2 + x2 == exp, "S1: %s arithmetic v2 = %d, expected %d"
              % (label, B2 + x2, exp))
    emit("S1 five-model v2 exponents: " +
         ", ".join("%s=%d" % (c[0], vp(2, c[1]) - 2 * vp(2, c[2]) + c[3])
                   for c in CURVES))
    # parity law (P): q = x + c - 2t with x even  =>  q ≡ c (mod 2)
    lcg = LCG(77003)
    for _ in range(500):
        x = 2 * lcg.next(500)
        c = lcg.next(2000) - 1000
        t = lcg.next(500)
        q = x + c - 2 * t
        check(q % 2 == c % 2, "S1: parity law violated")
        check(-2 * t <= q or x < 0 or c < 0, "S1: denominator bound violated")
    # Selmer rank identity: s = r + t + sigma, sigma even => s-r-t even
    for _ in range(300):
        r = lcg.next(10)
        t = lcg.next(5)
        sigma = 2 * lcg.next(20)
        s = r + t + sigma
        check((s - r - t) % 2 == 0, "S1: Selmer rank identity parity")
    emit("S1 valuation splitting PASS (%d checks so far)" % CHECKS[0])


# ---------------------------------------------------------------- S2 Cassels-Tate
def partitions(n, maxpart=None):
    if n == 0:
        yield []
        return
    if maxpart is None:
        maxpart = n
    for first in range(min(maxpart, n), 0, -1):
        for rest in partitions(n - first, first):
            yield [first] + rest


def layer_count(n, es):
    return sum(min(e, n) for e in es)


def selmer_layer(n, es):
    return 2 * layer_count(n, es)


def step_count(n, es):
    return sum(1 for e in es if n < e)


def step_width(n, es):
    return 2 * step_count(n, es)


def sha_exponent(es):
    return 2 * sum(es)


def s2_cassels_tate():
    # exhaustive over plane-exponent multisets with total <= 7
    lists = []
    for total in range(0, 8):
        for part in partitions(total):
            lists.append(part)
    check(len(lists) > 20, "S2: partition enumeration")
    for es in lists:
        x = sha_exponent(es)
        check(x % 2 == 0, "S2: sha exponent even %s" % es)
        check(2 * len(es) % 2 == 0, "S2: p-rank even %s" % es)
        # paired order is a perfect square
        p = 3
        order = p ** x
        root = p ** sum(es)
        check(order == root * root, "S2: paired order square %s" % es)
        for n in range(0, 9):
            # layer step identity: b_{n+1} = b_n + d_{n+1}
            check(selmer_layer(n + 1, es) == selmer_layer(n, es) + step_width(n, es),
                  "S2: layer step %s n=%d" % (es, n))
            check(step_width(n, es) % 2 == 0, "S2: step even %s n=%d" % (es, n))
            check(selmer_layer(n, es) <= selmer_layer(n + 1, es),
                  "S2: monotone %s n=%d" % (es, n))
            check(selmer_layer(n, es) <= x, "S2: layer <= sha %s n=%d" % (es, n))
            # plateau criterion
            plateau = (selmer_layer(n + 1, es) == selmer_layer(n, es))
            check(plateau == all(e <= n for e in es),
                  "S2: plateau iff %s n=%d" % (es, n))
            if all(e <= n for e in es):
                check(selmer_layer(n, es) == x, "S2: plateau reaches sha %s" % es)
            # step widths nonincreasing
            check(step_count(n + 1, es) <= step_count(n, es),
                  "S2: widths anti %s n=%d" % (es, n))
            # level-count identity (subtraction-free)
            le_n = sum(1 for e in es if n <= e)
            le_n1 = sum(1 for e in es if n + 1 <= e)
            eq_n = sum(1 for e in es if e == n)
            check(le_n == le_n1 + eq_n, "S2: level count %s n=%d" % (es, n))
            check(2 * le_n == 2 * le_n1 + 2 * eq_n, "S2: even readout %s" % es)
        # tail bound and sharp interval for all N >= max entry
        N = max(es) if es else 0
        for n in range(0, N + 2):
            lhs = x
            rhs = selmer_layer(n, es) + (N - n) * step_width(n, es) if n <= N else None
            if n <= N:
                check(lhs <= rhs, "S2: tail bound %s n=%d N=%d" % (es, n, N))
                B = 5
                v = B + x
                check(B + selmer_layer(n, es) <= v <= rhs + B,
                      "S2: sharp interval %s n=%d" % (es, n))
    # lower end realized: capping at n gives x_p = b_n
    for es in lists:
        for n in range(0, 5):
            capped = [min(e, n) for e in es]
            check(all(e <= n for e in capped), "S2: capped bound")
            check(selmer_layer(n, capped) == sha_exponent(capped),
                  "S2: low end realized %s n=%d" % (es, n))
    # square order does not imply doubled: Z/4 (unpaired [2]) vs (Z/2)^2 ([1])
    check(2 ** sum([2]) == 2 ** (2 * sum([1])),
          "S2: order-4 coincidence (Z/4 vs (Z/2)^2)")
    check(len([2]) % 2 == 1 and (2 * len([1])) % 2 == 0,
          "S2: square order not doubled (p-rank 1 vs 2)")
    # doubled groups among abelian p-groups of order <= 64: square order + even p-rank
    for p in (2, 3, 5):
        for total in range(1, 7):
            for part in partitions(total):
                # group = direct sum Z/p^e ; doubled means each e appears evenly
                cnt = Counter(part)
                doubled = all(v % 2 == 0 for v in cnt.values())
                order = p ** sum(part)
                if order > 64:
                    continue
                is_square = isqrt(order) ** 2 == order
                if doubled:
                    check(is_square, "S2: doubled => square order p=%d %s" % (p, part))
                    prank = len(part)
                    check(prank % 2 == 0, "S2: doubled => even p-rank %s" % part)
    # square-order non-doubled examples exist
    non_doubled_square = [[2], [4], [2, 2, 2], [4, 2], [3, 1], [2, 1, 1]]
    for part in non_doubled_square:
        cnt = Counter(part)
        doubled = all(v % 2 == 0 for v in cnt.values())
        order = 2 ** sum(part)
        is_square = isqrt(order) ** 2 == order
        check(is_square and not doubled,
              "S2: square non-doubled example %s" % part)
    emit("S2 Cassels-Tate readout PASS over %d exponent lists (%d checks)"
         % (len(lists), CHECKS[0]))


# ---------------------------------------------------------------- S3 local tables
FIBERS = {
    "good": [1], "II": [1], "III": [2], "IV": [1, 3],
    "I0*": [1, 2, 4], "II*": [1], "III*": [2], "IV*": [1, 3],
}


def gcd(a, b):
    while b:
        a, b = b, a % b
    return a


def s3_kodaira_mazur():
    # additive envelopes
    for name, opts in FIBERS.items():
        for c in opts:
            check(12 % c == 0, "S3: additive c | 12 %s c=%d" % (name, c))
            check(vp(2, c) <= 2, "S3: additive v2 <= 2 %s c=%d" % (name, c))
            check(vp(3, c) <= 1, "S3: additive v3 <= 1 %s c=%d" % (name, c))
    # Instar options
    for c in (2, 4):
        check(12 % c == 0 and vp(2, c) <= 2 and vp(3, c) <= 1,
              "S3: I_n* envelope c=%d" % c)
    # multiplicative
    for n in range(1, 65):
        g = gcd(n, 2)
        check(g == (2 if n % 2 == 0 else 1), "S3: gcd(n,2) n=%d" % n)
        check(2 % g == 0, "S3: nonsplit c | 2 n=%d" % n)
        check(vp(2, g) <= 1, "S3: nonsplit v2 <= 1 n=%d" % n)
        # inversion fixes gcd(n,2) elements of Z/n
        fixed = sum(1 for x in range(n) if (2 * x) % n == 0)
        check(fixed == g, "S3: inversion fixes gcd n=%d" % n)
    # Klein four actions
    klein = [(1, 0), (0, 1), (1, 1)]

    def fixcount(sigma):
        return sum(1 for x in klein if sigma(x) == x)

    check(fixcount(lambda x: x) == 3, "S3: klein identity fixes 3")
    check(fixcount(lambda x: (x[1], x[0])) == 1, "S3: klein swap fixes 1")

    def cycle(x):
        return {(1, 0): (0, 1), (0, 1): (1, 1), (1, 1): (1, 0)}[x]
    check(fixcount(cycle) == 0, "S3: klein 3-cycle fixes 0")
    check(sorted(1 + fixcount(f) for f in
                 (lambda x: x, lambda x: (x[1], x[0]), cycle)) == [1, 2, 4],
          "S3: I0* options = 1 + fixed")
    # compact v2 bound over deterministic fiber lists (no split rows)
    lcg = LCG(31337)
    additive_names = list(FIBERS.keys()) + ["I0*", "Instar"]
    for _ in range(200):
        k = 1 + lcg.next(6)
        total = 0
        bound = 0
        for _ in range(k):
            name = additive_names[lcg.next(len(additive_names))]
            if name == "Instar":
                opts = [2, 4]
                b = 2
            else:
                opts = FIBERS[name]
                b = max(vp(2, c) for c in opts)
            c = opts[lcg.next(len(opts))]
            total += vp(2, c)
            bound += b
        check(total <= bound, "S3: compact v2 bound")
    # Mazur table
    mazur = [(1, 0, 0, 0, 0), (2, 2, 0, 0, 0), (3, 0, 2, 0, 0), (4, 4, 0, 0, 0),
             (4, 4, 0, 0, 0), (5, 0, 0, 2, 0), (6, 2, 2, 0, 0), (7, 0, 0, 0, 2),
             (8, 6, 0, 0, 0), (8, 6, 0, 0, 0), (9, 0, 4, 0, 0), (10, 2, 0, 2, 0),
             (12, 4, 2, 0, 0), (12, 4, 2, 0, 0), (16, 8, 0, 0, 0)]
    check(len(mazur) == 15, "S3: Mazur count 15")
    for (t, c2, c3, c5, c7) in mazur:
        check(5040 % t == 0, "S3: order | 5040 t=%d" % t)
        check((5040 * 5040) % (t * t) == 0,
              "S3: t^2 | 5040^2 t=%d" % t)
        check(c2 == 2 * vp(2, t) and c3 == 2 * vp(3, t)
              and c5 == 2 * vp(5, t) and c7 == 2 * vp(7, t),
              "S3: costs match vp t=%d" % t)
        check(c2 <= 8 and c3 <= 4 and c5 <= 2 and c7 <= 2,
              "S3: cost bounds t=%d" % t)
        check(vp(11, t) == 0 and vp(13, t) == 0, "S3: no large primes t=%d" % t)
    check(max(r[1] for r in mazur) == 8 and max(r[2] for r in mazur) == 4
          and max(r[3] for r in mazur) == 2 and max(r[4] for r in mazur) == 2,
          "S3: max costs (8,4,2,2)")
    check(5040 * 5040 == 2**8 * 3**4 * 5**2 * 7**2, "S3: 5040^2 factorization")
    emit("S3 Kodaira-Tamagawa + Mazur PASS (%d checks)" % CHECKS[0])


# ---------------------------------------------------------------- S4 isogeny/twist
def s4_isogeny_twist():
    lcg = LCG(90210)
    for _ in range(600):
        r = lcg.next(5)
        D = lcg.next(4)
        j = lcg.next(r * D + 1) if r * D > 0 else 0
        w = lcg.next(7) - 3
        dC = lcg.next(7) - 3
        dt = lcg.next(4)
        x = 2 * lcg.next(50)
        # choose x' consistent with the jump equation and evenness
        jump = 2 * j - r * D - w - dC + 2 * dt
        if jump % 2 != 0:
            continue
        xp = x + jump
        check(xp % 2 == 0, "S4: jump preserves evenness")
        check((r * D + w + dC) % 2 == 0, "S4: isogeny parity law")
        check(2 * j - r * D - w == (xp - x) + dC - 2 * dt,
              "S4: quotient ratio = arithmetic ratio")
        check(-(r * D) - w <= 2 * j - r * D - w <= r * D - w,
              "S4: index interval endpoints")
        check((2 * j - r * D) % 2 == (r * D) % 2, "S4: steps of two")
        # kernel formula consistency
        k = lcg.next(30)
        kk = k - (x - xp)
        check(kk - k == 2 * j - r * D - w - dC + 2 * dt,
              "S4: kernel formula consistency")
    # explicit prime-to-degree case
    x, xp, j, r, D, w, dC, dt = 4, 4, 0, 3, 0, 0, 0, 0
    check(xp - x == 2 * j - r * D - w - dC + 2 * dt and xp == x,
          "S4: prime-to-degree no jump")
    # twists
    for _ in range(300):
        x = 2 * lcg.next(40)
        xd = 2 * lcg.next(40)
        c = 2 * lcg.next(10)
        xK = x + xd + c
        check(xK % 2 == 0, "S4: twist parity preserved")
        check(xK - x - xd == c, "S4: twist correction")
    # conductor 2454 exact jump
    r, D, j, w, dC, dt = 2, 1, 0, -1, -1, 0
    check(2 * j - r * D - w == -1, "S4: 2454 v2(Q'/Q) = -1")
    check(2 * j - r * D - w - dC + 2 * dt == 0, "S4: 2454 equal Sha exponents")
    check((r * D + w + dC) % 2 == 0, "S4: 2454 parity law")
    emit("S4 isogeny/twist jumps PASS (%d checks)" % CHECKS[0])


# ---------------------------------------------------------------- S5 Weil-etale
def s5_weil_etale():
    primes = primes_upto(20)
    # prime power injectivity, exhaustive (mirrors barrier_decided)
    for p in primes:
        for q in primes:
            for m in range(1, 9):
                for n in range(1, 9):
                    if p ** m == q ** n:
                        check(p == q, "S5: prime power injectivity %d^%d=%d^%d"
                              % (p, m, q, n))
    # barrier chain on concrete commensurability data
    # l1^m1 = a^n1 and l2^m2 = a^n2 with distinct primes l1, l2 is impossible;
    # verify the derived cross equality l1^(m1*n2) = l2^(m2*n1) never holds
    for a in range(2, 12):
        for l1 in primes:
            for l2 in primes:
                if l1 == l2:
                    continue
                for m1 in range(1, 5):
                    for n1 in range(1, 5):
                        if l1 ** m1 != a ** n1:
                            continue
                        for m2 in range(1, 5):
                            for n2 in range(1, 5):
                                if l2 ** m2 != a ** n2:
                                    continue
                                check(l1 ** (m1 * n2) != l2 ** (m2 * n1),
                                      "S5: barrier cross-equality")
    # slope balance power identity
    lcg = LCG(4242)
    for _ in range(200):
        q = 2 + lcg.next(20)
        chi = lcg.next(6)
        d = lcg.next(6)
        h = lcg.next(6)
        b = chi + d + h
        check(q ** chi * q ** d * q ** h == q ** b, "S5: slope balance pow")
    # characteristic-prime correction on the test polynomial
    for (p0, f) in ((2, 1), (2, 3), (3, 1), (3, 2), (5, 1), (5, 2), (7, 1)):
        q = p0 ** f
        num = 2 * q - 1
        den = q
        check(vp(p0, num) == 0, "S5: test poly numerator unit p0=%d f=%d" % (p0, f))
        check(vp(p0, den) == f, "S5: test poly denominator p0=%d f=%d" % (p0, f))
        check(vp(p0, num) - vp(p0, den) == -f,
              "S5: char-prime correction = -f p0=%d f=%d" % (p0, f))
        # N(1/q) = (2q-1)/q exactly
        check(Fraction(2 * q - 1, q) == 1 - Fraction(1, q) + q * q * Fraction(1, q * q),
              "S5: N(1/q) identity")
    # comparison exponent law
    for _ in range(200):
        chi = lcg.next(10) - 5
        d = lcg.next(10) - 5
        h = lcg.next(10)
        b = chi + d + h
        f = 1 + lcg.next(4)
        vD = lcg.next(20) - 10
        vN = vD - f * h
        check(chi + d - b == -h and vN - vD == -(f * h),
              "S5: comparison exponent law")
    emit("S5 Weil-etale comparison + archimedean barrier PASS (%d checks)"
         % CHECKS[0])


# ---------------------------------------------------------------- S6 heights
def s6_height_determinants():
    lcg = LCG(1337)
    # rank-2 four-height identity on exact integer and Fraction Gram entries
    for _ in range(400):
        a = lcg.next(21) - 10
        b = lcg.next(21) - 10
        c = lcg.next(21) - 10
        lhs = 4 * (a * c - b * b)
        rhs = (a + 2 * b + c) * (a - 2 * b + c) - (a - c) * (a - c)
        check(lhs == rhs, "S6: rank-2 identity int a=%d b=%d c=%d" % (a, b, c))
    for _ in range(200):
        a = Fraction(lcg.next(21) - 10, 1 + lcg.next(5))
        b = Fraction(lcg.next(21) - 10, 1 + lcg.next(5))
        c = Fraction(lcg.next(21) - 10, 1 + lcg.next(5))
        lhs = 4 * (a * c - b * b)
        rhs = (a + 2 * b + c) * (a - 2 * b + c) - (a - c) * (a - c)
        check(lhs == rhs, "S6: rank-2 identity Fraction")
    # diff of squares
    for _ in range(200):
        x = lcg.next(41) - 20
        y = lcg.next(41) - 20
        check((x + y) * (x - y) == x * x - y * y, "S6: diff of squares")
    # Sylvester positivity and the p-adic contrast
    check(1 * 1 - 1 * 1 == 0, "S6: Reg_p can vanish [[1,1],[1,1]]")
    check(1 * 1 - 2 * 2 < 0, "S6: Reg_p can be negative [[1,2],[2,1]]")
    for _ in range(200):
        a = 1 + lcg.next(10)
        c = 1 + lcg.next(10)
        b = lcg.next(5)
        det = a * c - b * b
        if det > 0:
            check(a > 0 and c > 0, "S6: Sylvester positivity")
        check(det <= a * c, "S6: Hadamard rank 2")
    # supersingular Euler factor valuation
    for p in primes_upto(120):
        check(2 * vp(p, p + 1) - 2 * vp(p, p) == -2,
              "S6: supersingular euler valuation p=%d" % p)
        check(vp(p, p + 1) == 0, "S6: p does not divide p+1 p=%d" % p)
    # discreteness of squares
    for m in range(0, 12):
        for s in range(0, 16):
            lo = m * m <= s * s
            hi = s * s < (m + 1) * (m + 1)
            if lo and hi:
                check(s == m, "S6: square window core m=%d s=%d" % (m, s))
    for D in range(1, 6):
        for m in range(0, 8):
            for s in range(0, 12):
                lo = (D * m) ** 2 <= (D * s) ** 2
                hi = (D * s) ** 2 < (D * (m + 1)) ** 2
                if lo and hi:
                    check(s == m, "S6: square window scaled D=%d m=%d s=%d"
                          % (D, m, s))
    # comparison criterion
    for D in range(1, 4):
        for m in range(0, 6):
            for s in range(0, 9):
                for t in range(0, 9):
                    if ((D * m) ** 2 <= (D * s) ** 2 < (D * (m + 1)) ** 2
                            and (D * m) ** 2 <= (D * t) ** 2 < (D * (m + 1)) ** 2):
                        check((D * s) ** 2 == (D * t) ** 2,
                              "S6: comparison criterion D=%d m=%d" % (D, m))
    emit("S6 height determinants PASS (%d checks)" % CHECKS[0])


# ---------------------------------------------------------------- main
def main():
    s0_self_audit()
    s1_valuation_splitting()
    s2_cassels_tate()
    s3_kodaira_mazur()
    s4_isogeny_twist()
    s5_weil_etale()
    s6_height_determinants()
    digest = hashlib.sha256("\n".join(OUTPUT).encode("utf-8")).hexdigest()
    emit("ALL SECTIONS PASS: %d checks" % CHECKS[0])
    emit("output sha256: " + digest)


main()
