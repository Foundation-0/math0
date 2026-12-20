"""Exact verifier for the symmetric-square / E x E study.

Integers and fractions only. Every claim is tested through `check`, which
records failures instead of stopping, so behaviour is identical under -O.
Output is deterministic; run as

    python3 -I -B verify_sym2_tate.py
"""

import hashlib
import re
import sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
CHECKS = []


def check(name, ok):
    CHECKS.append((name, bool(ok)))
    if not ok:
        print("FAIL", name)


# ---------------------------------------------------------------- matrices

def det(m):
    """Exact determinant by fraction-free Gaussian elimination."""
    a = [[Fraction(x) for x in row] for row in m]
    n = len(a)
    sign = 1
    out = Fraction(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if a[r][c] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != c:
            a[c], a[piv] = a[piv], a[c]
            sign = -sign
        out *= a[c][c]
        for r in range(c + 1, n):
            f = a[r][c] / a[c][c]
            for k in range(c, n):
                a[r][k] -= f * a[c][k]
    return sign * out


def matmul(x, y):
    return [[sum(x[i][k] * y[k][j] for k in range(len(y))) for j in range(len(y[0]))]
            for i in range(len(x))]


def signature(g):
    """Inertia (positive, negative, zero) via exact symmetric elimination."""
    a = [[Fraction(x) for x in row] for row in g]
    n = len(a)
    pos = neg = 0
    idx = list(range(n))
    while idx:
        piv = next((i for i in idx if a[i][i] != 0), None)
        if piv is None:
            pair = next(((i, j) for i in idx for j in idx if i < j and a[i][j] != 0), None)
            if pair is None:
                break
            i, j = pair
            for k in range(n):
                a[i][k] += a[j][k]
            for k in range(n):
                a[k][i] += a[k][j]
            continue
        p = a[piv][piv]
        if p > 0:
            pos += 1
        else:
            neg += 1
        idx.remove(piv)
        for i in idx:
            f = a[i][piv] / p
            for k in range(n):
                a[i][k] -= f * a[piv][k]
        for i in idx:
            a[piv][i] = Fraction(0)
            a[i][piv] = Fraction(0)
    return pos, neg, n - pos - neg


# ---------------------------------------------------------------- curves

CURVES = {
    "11a": ((0, -1, 1, -10, -20), {11}, None),
    "14a": ((1, 0, 1, 4, -6), {2, 7}, None),
    "37a": ((0, 0, 1, -1, 0), {37}, None),
    "389a": ((0, 1, 1, -2, 0), {389}, None),
    "27a": ((0, 0, 1, 0, -7), {3}, lambda p: p % 3 == 2),
    "32a": ((0, 0, 0, -1, 0), {2}, lambda p: p % 4 == 3),
    "49a": ((1, -1, 0, -2, -1), {7}, lambda p: p != 2 and pow(-7 % p, (p - 1) // 2, p) == p - 1),
}
LIMIT = 10000


def primes_below(n):
    sieve = [True] * n
    sieve[0] = sieve[1] = False
    for i in range(2, n):
        if sieve[i]:
            for j in range(i * i, n, i):
                sieve[j] = False
    return [i for i in range(n) if sieve[i]]


def count_brute(c, p):
    a1, a2, a3, a4, a6 = c
    n = 1
    for x in range(p):
        for y in range(p):
            if (y * y + a1 * x * y + a3 * y - (x ** 3 + a2 * x * x + a4 * x + a6)) % p == 0:
                n += 1
    return n


def count_table(c, p):
    """Odd p: y -> 2y + a1 x + a3 is a bijection, so count square roots of D(x)."""
    a1, a2, a3, a4, a6 = c
    roots = [0] * p
    for z in range(p):
        roots[z * z % p] += 1
    n = 1
    for x in range(p):
        d = (a1 * x + a3) ** 2 + 4 * (x ** 3 + a2 * x * x + a4 * x + a6)
        n += roots[d % p]
    return n


def ap_of(c, p):
    n = count_brute(c, p) if p == 2 else count_table(c, p)
    return p + 1 - n


def count_fq2(c, p):
    """#E(F_{p^2}) by brute force; elements are pairs (u, v) = u + v*w."""
    if p == 2:
        # F_4 = F_2[w]/(w^2 + w + 1)
        def mul(x, y):
            u = x[0] * y[0] + x[1] * y[1]
            v = x[0] * y[1] + x[1] * y[0] + x[1] * y[1]
            return (u % 2, v % 2)
    else:
        nr = next(n for n in range(2, p) if pow(n, (p - 1) // 2, p) == p - 1)

        def mul(x, y):
            return ((x[0] * y[0] + nr * x[1] * y[1]) % p, (x[0] * y[1] + x[1] * y[0]) % p)

    def add(*xs):
        return (sum(x[0] for x in xs) % p, sum(x[1] for x in xs) % p)

    def sc(k, x):
        return (k * x[0] % p, k * x[1] % p)

    a1, a2, a3, a4, a6 = c
    els = [(u, v) for u in range(p) for v in range(p)]
    n = 1
    for x in els:
        x2 = mul(x, x)
        rhs = add(mul(x2, x), sc(a2, x2), sc(a4, x), (a6 % p, 0))
        for y in els:
            lhs = add(mul(y, y), sc(a1, mul(x, y)), sc(a3, y))
            if lhs == rhs:
                n += 1
    return n


def sym2(g):
    a, b, c, d = g
    return [[a * a, a * b, b * b], [2 * a * c, a * d + b * c, 2 * b * d], [c * c, c * d, d * d]]


def section_curves(out):
    ps = primes_below(LIMIT + 1)
    tables = {}
    for name, (c, bad, inert) in CURVES.items():
        good = [p for p in ps if p not in bad]
        rows = [(p, ap_of(c, p)) for p in good]
        tables[name] = rows
        for p, a in rows:
            if p < 100:
                check(f"{name} p={p} brute force", ap_of(c, p) == p + 1 - count_brute(c, p))
        ok_weil = all(a * a <= 4 * p - 3 for p, a in rows)
        check(f"{name} a_p^2 <= 4p - 3 for all good p <= {LIMIT}", ok_weil)
        b_rows = [(p, a, a * a - p) for p, a in rows]
        check(f"{name} -p <= b_p <= 3p - 3", all(-p <= b <= 3 * p - 3 for p, a, b in b_rows))
        check(f"{name} b_p = -p iff a_p = 0", all((b == -p) == (a == 0) for p, a, b in b_rows))
        top = [p for p, a, b in b_rows if b == 3 * p - 3]
        shape = all(any(p == k * k + k + 1 and abs(a) == 2 * k + 1 for k in range(p))
                    for p, a, b in b_rows if b == 3 * p - 3)
        check(f"{name} upper endpoint shape p = k^2 + k + 1, |a| = 2k + 1", shape)
        gaps = [4 * p - a * a for p, a in rows]
        check(f"{name} Frobenius gap 4p - a^2 = 3p - b_p >= 3 and = 0, 3 mod 4",
              all(g >= 3 and g % 4 in (0, 3) for g in gaps)
              and all(4 * p - a * a == 3 * p - b for p, a, b in b_rows))
        # symmetric-square local factor at four arguments
        okf = True
        for p, a in rows[:40]:
            s = sym2((0, -p, 1, a))
            b = a * a - p
            for y in (-2, -1, 1, 3):
                m = [[(1 if i == j else 0) - y * s[i][j] for j in range(3)] for i in range(3)]
                okf &= det(m) == 1 - b * y + p * b * y * y - p ** 3 * y ** 3
            okf &= det([[(p if i == j else 0) - s[i][j] for j in range(3)] for i in range(3)]) == 0
        check(f"{name} det(I - Y Sym^2 Frob) = 1 - bY + pbY^2 - p^3Y^3, eigenvalue p", okf)
        okq = all(count_fq2(c, p) == p * p + p + 1 - (a * a - p) for p, a in rows if p <= 13)
        check(f"{name} b_p = p^2 + p + 1 - #E(F_p^2) for good p <= 13", okq)
        if inert is not None:
            check(f"{name} a_p = 0 iff p inert (good p <= {LIMIT})",
                  all((a == 0) == inert(p) for p, a in rows))
        digest = hashlib.sha256(" ".join(f"{p}:{a}" for p, a in rows).encode()).hexdigest()
        zeros = sum(1 for p, a in rows if a == 0)
        out.append(f"curve {name}: {len(rows)} good primes <= {LIMIT}, a_p = 0 at {zeros}, "
                   f"upper endpoint at {top}, table sha256 {digest[:16]}")
        out.append(f"  a_p (p < 100): {[a for p, a in rows if p < 100]}")
    return tables


def section_lean_tables(tables):
    """The kernel-checked tables in CurveCounts.lean agree with these counts."""
    path = HERE / "CurveCounts.lean"
    if not path.exists():
        check("CurveCounts.lean present", False)
        return
    src = path.read_text()
    for name in CURVES:
        mc = re.search(r"def E%s : Curve := ⟨([^⟩]*)⟩" % name, src)
        mp = re.search(r"def primes%s : List Nat := \[([^\]]*)\]" % name, src)
        ma = re.search(r"theorem ap_%s : apList E%s primes%s =\s*\[([^\]]*)\]" % (name, name, name), src)
        if not (mc and mp and ma):
            check(f"Lean table for {name} found", False)
            continue
        coeffs = tuple(int(x) for x in mc[1].split(","))
        lps = [int(x) for x in mp[1].split(",")]
        las = [int(x) for x in ma[1].split(",")]
        ref = [(p, a) for p, a in tables[name] if p < 100]
        check(f"Lean model {name} matches", coeffs == CURVES[name][0])
        check(f"Lean table {name} matches ({len(lps)} primes)", list(zip(lps, las)) == ref)


def section_sample_moments(tables, out):
    theory_noncm = (0, 1, 1, 3)
    theory_cm = (0, 2, 3, 10)
    for name, rows in tables.items():
        xs = [Fraction(a * a - p, p) for p, a in rows]
        n = len(xs)
        ms = [sum(x ** r for x in xs) / n for r in (1, 2, 3, 4)]
        cm = CURVES[name][2] is not None
        own, other = (theory_cm, theory_noncm) if cm else (theory_noncm, theory_cm)
        check(f"{name} sample m2, m3, m4 closer to own law than to the other",
              all(abs(m - o) < abs(m - q) for m, o, q in zip(ms[1:], own[1:], other[1:])))
        if cm:
            check(f"{name} sample m3 closer to 3 than to the claimed 2", abs(ms[2] - 3) < abs(ms[2] - 2))
            check(f"{name} sample m4 closer to 10 than to the claimed 7", abs(ms[3] - 10) < abs(ms[3] - 7))
        out.append(f"  {name} floor(10^6 m_1..m_4) over {n} primes: "
                   f"{[(m.numerator * 10 ** 6) // m.denominator for m in ms]}")


# ---------------------------------------------------------------- model moments

def laurent_mul(f, g):
    h = {}
    for i, a in f.items():
        for j, b in g.items():
            h[i + j] = h.get(i + j, 0) + a * b
    return {k: v for k, v in h.items() if v}


def laurent_pow(f, r):
    out = {0: 1}
    for _ in range(r):
        out = laurent_mul(out, f)
    return out


def section_model_moments(out):
    R = 10
    # walks along the Clebsch-Gordan graph of Sym^2 for SU(2)
    def st_walk(r):
        v = {0: 1}
        for _ in range(r):
            w = {}
            for j, c in v.items():
                for k in ((1,) if j == 0 else (j - 1, j, j + 1)):
                    w[k] = w.get(k, 0) + c
            v = w
        return v.get(0, 0)

    noncm = [st_walk(r) for r in range(R + 1)]
    # Weyl integration: E[f] = (1/2) CT[f(z + 1/z)(2 - z^2 - z^-2)]
    x = {2: 1, 0: 1, -2: 1}           # tr Sym^2 = z^2 + 1 + z^-2
    weyl = {0: 2, 2: -1, -2: -1}
    weyl_m = [Fraction(laurent_mul(laurent_pow(x, r), weyl).get(0, 0), 2) for r in range(R + 1)]
    check("non-CM: walk count = Weyl integral", [Fraction(v) for v in noncm] == weyl_m)
    cat = [Fraction(laurent_mul(laurent_pow({1: 1, -1: 1}, 2 * j), weyl).get(0, 0), 2)
           for j in range(R + 1)]
    check("semicircle E[Y^2j] = Catalan", all(cat[j] == Fraction(
        _binom(2 * j, j), j + 1) for j in range(R + 1)))
    route = [sum((-1) ** (r - i) * _binom(r, i) * cat[i] for i in range(r + 1)) for r in range(R + 1)]
    check("non-CM: x = Y^2 - 1 binomial route", route == weyl_m)
    check("non-CM moments 1,0,1,1,3,6,15", noncm[:7] == [1, 0, 1, 1, 3, 6, 15])
    torus = [laurent_pow(x, r).get(0, 0) for r in range(R + 1)]
    check("torus moments 1,1,3,7,19,51,141", torus[:7] == [1, 1, 3, 7, 19, 51, 141])
    troute = [sum((-1) ** (r - i) * _binom(r, i) * _binom(2 * i, i) for i in range(r + 1))
              for r in range(R + 1)]
    check("torus: x = Y^2 - 1 binomial route", troute == torus)
    cm = [Fraction(torus[r] + (-1) ** r, 2) for r in range(R + 1)]
    check("CM moments 1,0,2,3,10,25,71", cm[:7] == [1, 0, 2, 3, 10, 25, 71])
    check("CM claim (m3, m4) = (2, 7) is false", (cm[3], cm[4]) != (2, 7) and cm[3] == 3 and cm[4] == 10)
    # Sato-Tate group N(T): on wT the trace of Sym^2 is -1
    nt = [Fraction(laurent_pow(x, r).get(0, 0) + (-1) ** r, 2) for r in range(R + 1)]
    check("CM via N(T) Haar measure", nt == cm)
    out.append(f"non-CM moments m_0..m_{R}: {noncm}")
    out.append(f"torus moments m_0..m_{R}: {torus}")
    out.append(f"CM moments m_0..m_{R}: {[str(v) for v in cm]}")


def _binom(n, k):
    if k < 0 or k > n:
        return 0
    out = 1
    for i in range(k):
        out = out * (n - i) // (i + 1)
    return out


# ---------------------------------------------------------------- moment cone

def poly_eval(cs, x):
    return sum(c * x ** i for i, c in enumerate(cs))


def poly_mul(f, g):
    h = [Fraction(0)] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            h[i + j] += a * b
    return h


def section_moment_cone(out):
    F = Fraction
    laws = {
        "sym": [(F(1, 2), F(-1)), (F(1, 2), F(1))],
        "max01": [(F(9, 10), F(-1, 3)), (F(1, 10), F(3))],
        "min02": [(F(2, 3), F(-1)), (F(1, 3), F(2))],
        "max02": [(F(9, 11), F(-2, 3)), (F(2, 11), F(3))],
    }

    def mom(law, r):
        return sum(w * x ** r for w, x in law)

    want = {"sym": (1, 0, 1, 0), "max01": (1, 0, 1, F(8, 3)),
            "min02": (1, 0, 2, 2), "max02": (1, 0, 2, F(14, 3))}
    for k, law in laws.items():
        got = tuple(mom(law, r) for r in range(4))
        check(f"law {k} moments {want[k]}", got == tuple(F(v) for v in want[k]))
        check(f"law {k} supported in [-1, 3]", all(-1 <= x <= 3 and w >= 0 for w, x in law))
    # certificates: coefficient lists, low degree first
    certs = [
        ("x^3 - x^2 - x + 1 = (x + 1)(x - 1)^2", [1, -1, -1, 1], [[1, 1], [-1, 1], [-1, 1]]),
        ("21x^2 + 17x + 3 - 9x^3 = (3 - x)(3x + 1)^2", [3, 17, 21, -9], [[3, -1], [1, 3], [1, 3]]),
        ("x^3 - 3x^2 + 4 = (x + 1)(x - 2)^2", [4, 0, -3, 1], [[1, 1], [-2, 1], [-2, 1]]),
        ("15x^2 + 32x + 12 - 9x^3 = (3 - x)(3x + 2)^2", [12, 32, 15, -9], [[3, -1], [2, 3], [2, 3]]),
        ("-x^2 + 2x + 3 = (x + 1)(3 - x)", [3, 2, -1], [[1, 1], [3, -1]]),
    ]
    grid = [F(k, 12) for k in range(-12, 37)]
    for label, poly, factors in certs:
        prod = [F(1)]
        for f in factors:
            prod = poly_mul(prod, [F(v) for v in f])
        check(f"certificate {label}", prod == [F(v) for v in poly])
        check(f"certificate {label} >= 0 on a grid of [-1, 3]", all(poly_eval(poly, x) >= 0 for x in grid))
    # the primal laws attain the dual bounds
    check("slice (0,1): min 0 at sym, max 8/3 at max01", mom(laws["sym"], 3) == 0 and mom(laws["max01"], 3) == F(8, 3))
    check("slice (0,2): min 2 at min02, max 14/3 at max02", mom(laws["min02"], 3) == 2 and mom(laws["max02"], 3) == F(14, 3))
    check("box variance bound m2 <= 3 attained by (3/4)d_-1 + (1/4)d_3",
          mom([(F(3, 4), F(-1)), (F(1, 4), F(3))], 1) == 0 and mom([(F(3, 4), F(-1)), (F(1, 4), F(3))], 2) == 3)
    out.append("moment cone on [-1,3]: m2=1 -> m3 in [0, 8/3]; m2=2 -> m3 in [2, 14/3]; m2 <= 3")


# ---------------------------------------------------------------- E x E lattice

def gram4(t, d):
    return [[0, 1, 1, 1], [1, 0, 1, d], [1, 1, 0, 1 + d - t], [1, d, 1 + d - t, 0]]


def bil(g, x, y):
    return sum(x[i] * g[i][j] * y[j] for i in range(len(x)) for j in range(len(y)))


def section_lattice(out):
    g3 = [row[:3] for row in gram4(0, 0)[:3]]
    check("rank 3 Gram det 2", det(g3) == 2)
    check("rank 3 signature (1, 2)", signature(g3) == (1, 2, 0))
    for lam in range(-5, 6):
        m = [[g3[i][j] - (lam if i == j else 0) for j in range(3)] for i in range(3)]
        check(f"charpoly of J - I at {lam}", det(m) == -(lam - 2) * (lam + 1) ** 2)
    pairs = [(t, d) for d in range(0, 31) for t in range(-11, 12) if t * t < 4 * d]
    ok = {"det": True, "sig": True, "k0": True, "k1": True, "R": True, "bar": True,
          "proj": True, "index": True, "sat": True}
    for t, d in pairs:
        g = gram4(t, d)
        D = 4 * d - t * t
        ok["det"] &= det(g) == -D
        ok["sig"] &= signature(g) == (1, 3, 0)
        A, U, W = (1, -1, 0, 0), (-1, -1, 1, 0), (-d, -1, 0, 1)
        k0 = [[-bil(g, x, y) for y in (A, U, W)] for x in (A, U, W)]
        ok["k0"] &= det(k0) == 2 * D and signature(k0) == (3, 0, 0)
        B1, B2, twoR = (0, -1, 1, 0), (-1, 0, 1, 0), (t - 2 * d, t - 2, -t, 2)
        if t % 2:
            k1b = (B1, B2, twoR)
            want = 6 * D
        else:
            s = t // 2
            k1b = (B1, B2, (s - d, s - 1, -s, 1))
            want = 3 * D // 2
        k1 = [[-bil(g, x, y) for y in k1b] for x in k1b]
        ok["k1"] &= det(k1) == want and signature(k1) == (3, 0, 0)
        # index formula det(K) = |det G| h / delta^2
        H1 = (1, 1, 1, 0)
        delta = 2 if t % 2 == 0 else 1
        ok["index"] &= det(k0) == D * 2 and det(k1) == Fraction(D * 6, delta * delta)
        ok["R"] &= all(bil(g, e, twoR) == 0 for e in ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0)))
        ok["R"] &= -bil(g, twoR, twoR) == 2 * D
        gbar = (2 * d - t, 2 - t, t, -1)
        ok["bar"] &= (bil(g, (1, 0, 0, 0), gbar), bil(g, (0, 1, 0, 0), gbar), bil(g, (0, 0, 1, 0), gbar),
                      bil(g, gbar, gbar), bil(g, (0, 0, 0, 1), gbar)) == (1, d, 1 + d - t, 0, D)
        Gm, H0 = (0, 0, 0, 1), (1, 1, 0, 0)
        hv = bil(g, H0, Gm)
        pv = tuple(2 * Gm[i] - hv * H0[i] for i in range(4))
        ok["proj"] &= -bil(g, pv, pv) == 2 * (1 + d) ** 2
        # saturation: every lattice vector of H1-perp in a box has integral coordinates
        if d <= 6:
            for v in _box(4, 2):
                if bil(g, H1, v) != 0:
                    continue
                a = v[0] + v[2] + d * v[3]
                b = v[1] + v[2] + v[3]
                w = v[3]
                if t % 2:
                    if w % 2:
                        ok["sat"] = False
                        continue
                    rec = tuple(a * B1[i] + b * B2[i] + (w // 2) * twoR[i] for i in range(4))
                else:
                    rec = tuple(a * B1[i] + b * B2[i] + w * k1b[2][i] for i in range(4))
                ok["sat"] &= rec == v
    for key, val in ok.items():
        check(f"E x E lattice ({len(pairs)} pairs (t, d) with t^2 < 4d): {key}", val)
    named = {(-1, 1): (6, 18), (0, 1): (8, 6), (1, 2): (14, 42)}
    for (t, d), (k0, k1) in named.items():
        D = 4 * d - t * t
        l = 2 if t % 2 else 1
        check(f"CM order (t, d) = {(t, d)}: discriminants {k0}, {k1}",
              2 * D == k0 and Fraction(3 * l * l * D, 2) == k1)
    check("identity graph: gap 0 but -Q(2 P_H Gamma) = 8",
          4 * 1 - 2 * 2 == 0 and 2 * (1 + 1) ** 2 == 8)
    # quadratic orders: phi = r + s*omega
    okq = all(4 * (r * r + r * s * T + s * s * N) - (2 * r + s * T) ** 2 == s * s * (4 * N - T * T)
              for r in range(-4, 5) for s in range(-4, 5) for T in range(-3, 4) for N in range(1, 6))
    check("order discriminant D = s^2 (4N - T^2)", okq)
    out.append(f"E x E: {len(pairs)} positive-gap pairs checked; det(G4) = t^2 - 4d, "
               "disc K0 = 2D, disc K1 = 6D (odd t) or 3D/2 (even t)")


def _box(n, r):
    if n == 0:
        yield ()
        return
    for v in _box(n - 1, r):
        for k in range(-r, r + 1):
            yield v + (k,)


def section_square_completion():
    ok = True
    for t, d in ((-1, 1), (0, 1), (1, 2), (3, 5)):
        g = gram4(t, d)
        q = lambda v: bil(g, v, v)  # noqa: E731
        vecs = [(1, -1, 0, 0), (-1, -1, 1, 0), (-d, -1, 0, 1), (2, 3, -1, 1)]
        for z in vecs:
            for v in vecs:
                for h, u, k in ((1, 1, 1), (2, 3, 5), (-1, 4, 2), (3, -2, -7)):
                    lhs = (1 + h * u) * (q(z) + h * u * q(tuple(z[i] + k * v[i] for i in range(4))))
                    rhs = h * u * k * k * q(v) + q(tuple((1 + h * u) * z[i] + h * u * k * v[i] for i in range(4)))
                    ok &= lhs == rhs
    check("square completion identity", ok)


def section_spectral_defect(out):
    ok_id = ok_bd = True
    seed = 12345
    for trial in range(400):
        seed = (seed * 1103515245 + 12345) % (1 << 31)
        s = seed % 5
        k = (seed >> 4) % 4
        c = (seed >> 8) % 7 - 3
        lam = []
        for _ in range(s):
            seed = (seed * 1103515245 + 12345) % (1 << 31)
            lam.append(seed % 13 - 6)
        n = s + k
        xs = [v - c for v in lam]
        X, Yv = sum(xs), sum(v * v for v in xs)
        A = X - k * c
        F = (sum(lam) - n * c) ** 2 + 2 * (Yv + k * c * c)
        lhs = (s + 2) * F - 2 * k * c * c * (n + 2)
        rhs = sum((2 * v + A) ** 2 for v in xs) + sum((xi - xj) ** 2 for xi in xs for xj in xs)
        ok_id &= lhs == rhs
        ok_bd &= lhs >= 0
    check("spectral defect sum-of-squares identity (400 cases)", ok_id)
    check("spectral defect bound (400 cases)", ok_bd)
    ok_eq = True
    for s in range(0, 5):
        for k in range(0, 4):
            for c in (-2, 1, 3):
                n = s + k
                l0 = Fraction(c * (n + 2), s + 2)
                F = (s * l0 - n * c) ** 2 + 2 * (s * (l0 - c) ** 2 + k * c * c)
                ok_eq &= (s + 2) * F == 2 * k * c * c * (n + 2)
    check("spectral defect equality at lambda = c(n + 2)/(s + 2)", ok_eq)
    B = lambda k, c, n: Fraction(2 * k * c * c * (n + 2), n - k + 2)  # noqa: E731
    check("defect constants 45/2, 5/2, 32/3, 8/3",
          (B(1, 3, 3), B(1, 1, 3), B(1, 2, 2), B(1, 1, 2)) == (Fraction(45, 2), Fraction(5, 2), Fraction(32, 3), Fraction(8, 3)))
    check("defect table n=2: 8/3, 8; n=3: 5/2, 20/3, 15",
          [B(1, 1, 2), B(2, 1, 2), B(1, 1, 3), B(2, 1, 3), B(3, 1, 3)] ==
          [Fraction(8, 3), Fraction(8), Fraction(5, 2), Fraction(20, 3), Fraction(15)])
    out.append("spectral defect: (s+2)F - 2kc^2(n+2) = sum(2x+A)^2 + sum_{i,j}(x_i - x_j)^2")


def section_klein():
    def conj(p, m):
        # p is an involution with p^-1 = p
        return matmul(matmul(p, m), p)
    D = [[1, 0], [0, -1]]
    S = [[0, 1], [1, 0]]
    basis = [[[1, 0], [0, -1]], [[0, 1], [1, 0]], [[0, 1], [-1, 0]]]

    def coords(m):
        return (m[0][0], Fraction(m[0][1] + m[1][0], 2), Fraction(m[0][1] - m[1][0], 2))

    def mat_of(p):
        return [coords(conj(p, b)) for b in basis]

    md = mat_of(D)
    ms = mat_of(S)
    check("conj by diag(1,-1) is diag(1,-1,-1)", md == [(1, 0, 0), (0, -1, 0), (0, 0, -1)])
    check("conj by swap is diag(-1,1,-1)", ms == [(-1, 0, 0), (0, 1, 0), (0, 0, -1)])
    ok = all(any(v != (0, 0, 0) and all(sum(m[j][i] * v[j] for j in range(3)) == v[i] for i in range(3))
                 for v in _box(3, 1))
             for m in (md, ms, [(-1, 0, 0), (0, -1, 0), (0, 0, 1)]))
    common = [v for v in _box(3, 2)
              if all(sum(m[j][i] * v[j] for j in range(3)) == v[i] for m in (md, ms) for i in range(3))]
    check("each element fixes a line; common fixed space is 0", ok and common == [(0, 0, 0)])


def main():
    out = []
    tables = section_curves(out)
    section_lean_tables(tables)
    section_sample_moments(tables, out)
    section_model_moments(out)
    section_moment_cone(out)
    section_lattice(out)
    section_square_completion()
    section_spectral_defect(out)
    section_klein()
    for line in out:
        print(line)
    for name, ok in CHECKS:
        print(("PASS " if ok else "FAIL ") + name)
    failed = sum(1 for _, ok in CHECKS if not ok)
    print(f"{len(CHECKS) - failed}/{len(CHECKS)} checks passed")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
