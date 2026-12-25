#!/usr/bin/env python3
"""Exact verifier for PROOFS_AND_BOUNDS.md (standard library only).

All decisions use int / Fraction arithmetic, or outward-rounded rational
interval enclosures of ln and exp.  Failure raises RuntimeError.
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import comb, gcd
import heapq
import random

COUNTS = {}
SECTION = "?"
FOLDS = (4, 8, 16, 32)


def check(cond, msg):
    if cond is not True:
        raise RuntimeError("[%s] FAILED: %s" % (SECTION, msg))
    COUNTS[SECTION] = COUNTS.get(SECTION, 0) + 1


def section(name):
    global SECTION
    SECTION = name


def clog2(n):
    """ceil(log2 n) for n >= 1."""
    return (n - 1).bit_length()


def cdiv(a, b):
    return -(-a // b)


# ---------------------------------------------------------------- intervals
BITS = 200
ONE = 1 << BITS


def down(x):
    return F((x.numerator * ONE) // x.denominator, ONE)


def up(x):
    return F(-((-x.numerator * ONE) // x.denominator), ONE)


def _atanh_iv(t):
    """Enclosure of atanh(t), rational 0 <= t <= 1/3."""
    lo_t, hi_t = down(t), up(t)
    lo, hi, pl, ph = F(0), F(0), lo_t, hi_t
    n = 70
    for j in range(n):
        lo += down(pl / (2 * j + 1))
        hi += up(ph / (2 * j + 1))
        pl, ph = down(pl * lo_t * lo_t), up(ph * hi_t * hi_t)
    return lo, hi + up(ph / ((2 * n + 1) * (1 - hi_t * hi_t)))


LN2 = tuple(2 * v for v in _atanh_iv(F(1, 3)))


def ln_iv(x):
    """Enclosure of ln(x) for rational x >= 1."""
    x, k = F(x), 0
    while x >= 2:
        x /= 2
        k += 1
    a = _atanh_iv((x - 1) / (x + 1))
    return 2 * a[0] + k * LN2[0], 2 * a[1] + k * LN2[1]


def exp_iv(x):
    """Enclosure of exp(x) for rational 0 <= x <= 40."""
    n, lo, hi, tl, th = 200, F(0), F(0), F(1), F(1)
    xl, xh = down(x), up(x)
    for j in range(n):
        lo += tl
        hi += th
        tl, th = down(tl * xl / (j + 1)), up(th * xh / (j + 1))
    return lo, hi + 2 * th     # tail ratio xh/n < 1/2


# ================================================================ Problem 1
def s2_len(M, T, C):
    AL = sum(any(r) for r in M)
    return T + AL * C + 8 * sum(x != 0 for r in M for x in r)


def sw_len(M, T, C):
    AL = sum(any(r) for r in M)
    return T + AL * C + sum(3 + clog2(comb(8, x.bit_count())) for r in M for x in r if x)


def rank_comb(x):
    """Colex rank of byte x inside its weight class."""
    r, k = 0, 0
    for b in range(8):
        if x >> b & 1:
            k += 1
            r += comb(b, k)
    return r


def unrank_comb(r, w):
    x = 0
    for k in range(w, 0, -1):
        b = k - 1
        while comb(b + 1, k) <= r:
            b += 1
        x |= 1 << b
        r -= comb(b, k)
    return x


def encode(M, T, C, sw):
    out = ["1" if any(r) else "0" for r in M]
    for r in M:
        if any(r):
            out.extend("1" if x else "0" for x in r)
    for r in M:
        for x in r:
            if x and sw:
                w = x.bit_count()
                n = clog2(comb(8, w))
                out.append(format(w - 1, "03b"))
                if n:
                    out.append(format(rank_comb(x), "0%db" % n))
            elif x:
                out.append(format(x, "08b"))
    return "".join(out)


def decode(s, T, C, sw):
    pos = T
    act = [s[t] == "1" for t in range(T)]
    nz = []
    for t in range(T):
        if act[t]:
            nz.append([ch == "1" for ch in s[pos:pos + C]])
            pos += C
        else:
            nz.append([False] * C)
    M = []
    for t in range(T):
        row = []
        for c in range(C):
            if not nz[t][c]:
                row.append(0)
            elif sw:
                w = int(s[pos:pos + 3], 2) + 1
                n = clog2(comb(8, w))
                row.append(unrank_comb(int(s[pos + 3:pos + 3 + n] or "0", 2), w))
                pos += 3 + n
            else:
                row.append(int(s[pos:pos + 8], 2))
                pos += 8
        M.append(row)
    if pos != len(s):
        raise RuntimeError("codec length mismatch")
    return M


def model(p, b, g, C):
    s = 1 - p
    s0 = g * s + (1 - g) * s ** C
    return s, 1 - p * (1 - b), s0, 1 - (1 - s0) * (1 - b)


def J_S2(m, p, b, g, C):
    s, r, s0, r0 = model(p, b, g, C)
    return F(1, m * C) + (1 - s0 * r0 ** (m - 1)) / m + 1 - s * r ** (m - 1)


def weight_law_closed(m, p, b):
    """Run-count closed form (Prop. 1.5)."""
    a, d = p * (1 - b), (1 - p) * (1 - b)
    P = [(1 - p) * (1 - a) ** (m - 1)]
    for w in range(1, m):
        z, tot = m - w, F(0)
        for i in range(1, w + 1):
            ones = comb(w - 1, i - 1) * (1 - d) ** (w - i)
            for l in (i - 1, i, i + 1):
                if not 1 <= l <= z:
                    continue
                zeros = comb(z - 1, l - 1) * (1 - a) ** (z - l)
                if l == i:
                    t = p * d ** i * a ** (i - 1) + (1 - p) * a ** i * d ** (i - 1)
                elif l == i - 1:
                    t = p * d ** (i - 1) * a ** (i - 1)
                else:
                    t = (1 - p) * a ** i * d ** i
                tot += ones * zeros * t
        P.append(tot)
    P.append(p * (1 - d) ** (m - 1))
    return P


def weight_law_dp(m, p, b):
    a, d = p * (1 - b), (1 - p) * (1 - b)
    v0, v1 = [F(0)] * (m + 1), [F(0)] * (m + 1)
    v0[0], v1[1] = 1 - p, p
    for _ in range(m - 1):
        n0 = [v0[w] * (1 - a) + v1[w] * d for w in range(m + 1)]
        n1 = [F(0)] + [v0[w] * a + v1[w] * (1 - d) for w in range(m)]
        v0, v1 = n0, n1
    return [x + y for x, y in zip(v0, v1)]


def ell(m, w):
    return clog2(m) + clog2(comb(m, w))


def J_SW(m, p, b, g, C):
    s, r, s0, r0 = model(p, b, g, C)
    P = weight_law_dp(m, p, b)
    return F(1, m * C) + (1 - s0 * r0 ** (m - 1)) / m + sum(P[w] * ell(m, w) for w in range(1, m + 1)) / m


def n_w(m, w, b):
    if w == m:
        return b ** (m - 1)
    return b ** (w - 1) * (1 - b) * (2 + (m - w - 1) * (1 - b))


def K_SW(m, b):
    return sum(ell(m, w) * n_w(m, w, b) for w in range(1, m + 1)) / m


def argmin(vals):
    k = min(range(4), key=lambda i: vals[i])
    return FOLDS[k], sum(v == vals[k] for v in vals) == 1


def problem1():
    section("P1.crossover+codec")
    rng = random.Random(20261224)
    for T in range(1, 13):
        for C in range(1, 9):
            for F0 in range(T + 1):
                for Z in range(F0 * C, T * C + 1):
                    L = T + (T - F0) * C + 8 * (T * C - Z)
                    q, f0 = F(Z, T * C), F(F0, T)
                    check((L < 8 * T * C) == (8 * q + f0 > 1 + F(1, C)), "crossover")
                    if F0 == 0:
                        check((L < 8 * T * C) == (q > F(C + 1, 8 * C)), "single-level crossover")
    for _ in range(250):
        T, C = rng.randint(1, 9), rng.randint(1, 7)
        dens = rng.choice((0.1, 0.4, 0.9))
        M = [[rng.randint(1, 255) if rng.random() < dens else 0 for _ in range(C)] for _ in range(T)]
        for sw, ln in ((False, s2_len), (True, sw_len)):
            s = encode(M, T, C, sw)
            check(len(s) == ln(M, T, C), "code length")
            check(decode(s, T, C, sw) == M, "round trip")
    for x in range(256):
        check(unrank_comb(rank_comb(x), x.bit_count()) == x and rank_comb(x) < comb(8, x.bit_count()), "rank")

    section("P1.reference-instance")
    T, C, E, AL, N = 129, 20, 1038, 102, 696
    check(1 - F(N, T * C) == F(157, 215), "q")
    check(F(T + AL * C + 8 * N, E) == F(2579, 346), "S2 bits/event")
    check(clog2(8 * T) + clog2(C) == 16, "CL bits/event")
    check(F(8 * T * C, E) == F(3440, 173), "R0 bits/event")
    check(8 * F(157, 215) + F(27, 129) > 1 + F(1, 20), "reference above crossover")
    # H2(p)/p in bits, enclosed: H2(p)/p = [ln(1/p) + (1-p)/p ln(1/(1-p))]/ln 2
    p = F(E, 8 * T * C)
    a, b = ln_iv(1 / p), ln_iv(1 / (1 - p))
    lo, hi = (a[0] + (1 - p) / p * b[0]) / LN2[1], (a[1] + (1 - p) / p * b[1]) / LN2[0]
    check(F(5719, 1000) < lo and hi < F(5720, 1000), "H2(p)/p ~ 5.719")

    section("P1.model-void-probabilities")
    for C in (1, 2, 3):
        for p, b, g in product((F(1, 5), F(1, 2)), (F(0), F(1, 3), F(3, 4)), (F(0), F(2, 5), F(1))):
            S = list(product((0, 1), repeat=C))
            pi = {}
            for x in S:
                pr = F(1)
                for xi in x:
                    pr *= p if xi else 1 - p
                pi[x] = (1 - g) * pr + (g * p if all(x) else 0) + (g * (1 - p) if not any(x) else 0)

            def step(v):
                tot = sum(v.values())
                return {x: b * v[x] + (1 - b) * pi[x] * tot for x in S}
            check(step(pi) == pi and sum(pi.values()) == 1, "stationary law")
            check(sum(pi[x] for x in S if x[0]) == p, "marginal p")
            lag = step({x: pi[x] if x[0] else F(0) for x in S})
            check((sum(lag[x] for x in S if x[0]) - p * p) / (p * (1 - p)) == b, "autocorrelation = beta")
            if C > 1:
                check((sum(pi[x] for x in S if x[0] and x[1]) - p * p) / (p * (1 - p)) == g, "cross-correlation = gamma")
            s, r, s0, r0 = model(p, b, g, C)
            one = {x: pi[x] if not x[0] else F(0) for x in S}
            al = {x: pi[x] if not any(x) else F(0) for x in S}
            for m in range(1, 9):
                check(sum(one.values()) == s * r ** (m - 1), "q(m)")
                check(sum(al.values()) == s0 * r0 ** (m - 1), "f0(m)")
                one = {x: v if not x[0] else F(0) for x, v in step(one).items()}
                al = {x: v if not any(x) else F(0) for x, v in step(al).items()}

    section("P1.weight-law")
    for m in (1, 2, 3, 4, 8, 16, 32):
        for p, b in product((F(1, 100), F(1, 3)), (F(0), F(1, 2), F(9, 10))):
            A, B = weight_law_closed(m, p, b), weight_law_dp(m, p, b)
            check(A == B and sum(A) == 1, "weight law closed form")
            check(sum(w * A[w] for w in range(m + 1)) == m * p, "mean weight")
            check(A[0] == (1 - p) * (1 - p * (1 - b)) ** (m - 1), "void prob")
    eps = F(1, 10 ** 12)
    for m in FOLDS:
        for b in (F(0), F(1, 4), F(1, 2), F(9, 10)):
            P = weight_law_dp(m, eps, b)
            for w in range(1, m + 1):
                check(abs(P[w] / eps - n_w(m, w, b)) < F(1, 10 ** 8), "linear coefficient n_w")
            check(sum(n_w(m, w, b) for w in range(1, m + 1)) == 1 + (m - 1) * (1 - b), "sum n_w")
            check(sum(w * n_w(m, w, b) for w in range(1, m + 1)) == m, "sum w n_w")

    section("P1.unimodality+thresholds")
    useful = nonuni = 0
    for C in (1, 2, 5, 20, 100):
        for pi_ in list(range(1, 60, 2)) + [70, 80, 90]:
            for bi in (0, 5, 15, 30, 50, 70, 80, 90, 95, 99):
                for g in (F(0), F(1, 3), F(1)):
                    p, b = F(pi_, 200), F(bi, 100)
                    v = [J_S2(m, p, b, g, C) for m in FOLDS]
                    s, r, s0, r0 = model(p, b, g, C)
                    for i in range(3):
                        m = FOLDS[i]
                        lhs = s * r ** (m - 1) * (1 - r ** m)
                        rhs = (F(1, C) + 1 - 2 * s0 * r0 ** (m - 1) + s0 * r0 ** (2 * m - 1)) / (2 * m)
                        check((v[i + 1] < v[i]) == (lhs < rhs), "threshold equation")
                    k = 0
                    while k < 3 and v[k + 1] < v[k]:
                        k += 1
                    if min(v) < 1:
                        useful += 1
                        check(v[k] == min(v), "first-stop rule is globally optimal when S2 < R0")
                    elif v[k] != min(v):
                        nonuni += 1
    check(useful > 1000 and nonuni > 0, "both regimes exercised (guard J<1 is needed)")

    section("P1.asymptotic-certificates")
    for C, g in product((5, 20, 100), (F(0), F(1, 2), F(1))):
        for p, b in product((F(1, 100), F(1, 1000), F(1, 20000)), (F(0), F(1, 4), F(9, 10), F(199, 200))):
            s0 = model(p, b, g, C)[2]
            sg = 1 - s0
            A, B, a0 = F(1, C) + b * sg, p * (1 - b), sg * (1 - b)
            lin = {m: A / m + a0 + p * b + m * B for m in FOLDS}
            err = {m: (m - 1) * B * p + comb(m - 1, 2) * B * B
                   + ((m - 1) * a0 * sg + comb(m - 1, 2) * a0 * a0) / m for m in FOLDS}
            ex = {m: J_S2(m, p, b, g, C) for m in FOLDS}
            for m in FOLDS:
                check(lin[m] - err[m] <= ex[m] <= lin[m], "linearisation sandwich")
            for m0 in FOLDS:
                if all(m == m0 or lin[m0] < lin[m] - err[m] for m in FOLDS):
                    check(argmin([ex[m] for m in FOLDS]) == (m0, True), "certified optimum")
            for m in FOLDS[:3]:
                check((lin[2 * m] < lin[m]) == (A > 2 * m * m * B), "2m^2 threshold")
    for i, m in enumerate(FOLDS[:3]):
        check((K_SW(2 * m, F(0)) - K_SW(m, F(0))) * 2 * m == (16, 32, 64)[i], "SW beta=0 thresholds")
        check(K_SW(m, F(0)) == 2 * clog2(m), "K_SW(beta=0)")

    section("P1.sharp-examples")
    rows = []
    for b, m0 in ((F(1, 2), 4), (F(9, 10), 8), (F(97, 100), 16), (F(199, 200), 32)):
        p, g, C = F(1, 100), F(1), 20
        for J in (J_S2, J_SW):
            v = [J(m, p, b, g, C) for m in FOLDS]
            check(argmin(v) == (m0, True) and min(v) < 1, "burstiness sweep")
            rows.append((J.__name__, "beta=%s" % b, m0, ["%.3f" % float(x / p) for x in v]))
    for g, m0 in ((F(0), 16), (F(1), 8)):
        for J in (J_S2, J_SW):
            check(argmin([J(m, F(1, 100), F(9, 10), g, 20) for m in FOLDS]) == (m0, True), "gamma alone moves m*")
    for p, m0 in ((F(1, 20), 4), (F(1, 1000), 8), (F(1, 4000), 16), (F(1, 20000), 32)):
        check(argmin([J_S2(m, p, F(1, 4), F(1, 2), 20) for m in FOLDS]) == (m0, True), "density sweep")
    # moment fit to the reference instance's (p, q, f0)
    p, q, f0, C = F(1038, 20640), F(157, 215), F(27, 129), 20
    lo, hi = F(0), F(1)
    for _ in range(60):
        b = (lo + hi) / 2
        lo, hi = (b, hi) if (1 - p) * (1 - p * (1 - b)) ** 7 < q else (lo, b)
    b, lo, hi = down(lo), F(0), F(1)
    for _ in range(60):
        g = (lo + hi) / 2
        _, _, s0, r0 = model(p, b, g, C)
        lo, hi = (g, hi) if s0 * r0 ** 7 < f0 else (lo, g)
    g = down(lo)
    v = [J_S2(m, p, b, g, C) for m in FOLDS]
    check(abs(v[1] / p - F(2579, 346)) < F(1, 10 ** 9), "fit reproduces 7.454 bits/event at m=8")
    check(argmin(v) == (4, True), "fitted model prefers m=4")
    rows.append(("moment-fit", "beta=%.4f gamma=%.4f" % (float(b), float(g)), 4, ["%.3f" % float(x / p) for x in v]))
    return rows


# ================================================================ Problem 2
def fifo(A, horizon):
    Q, Y, Qs = 0, [], []
    for t in range(horizon):
        x = Q + (A[t] if t < len(A) else 0)
        Y.append(1 if x else 0)
        Q = max(0, x - 1)
        Qs.append(Q)
    return Y, Qs


def poly_pow_coeff(B, n, k, low=0):
    """[x^k] (x^low + ... + x^B)^n."""
    if k < 0:
        return 0
    v = [1] + [0] * k
    for _ in range(n):
        w = [0] * (k + 1)
        for i, c in enumerate(v):
            if c:
                for j in range(low, min(B, k - i) + 1):
                    w[i + j] += c
        v = w
    return v[k]


def T_B(L, B):
    n = poly_pow_coeff(B, L + 1, L)
    if n % (L + 1):
        raise RuntimeError("cycle lemma divisibility")
    return n // (L + 1)


def N_B(L, k, B):
    n = comb(L + 1, k) * poly_pow_coeff(B - 1, k, L - k)
    if n % (L + 1):
        raise RuntimeError("cycle lemma divisibility")
    return n // (L + 1)


def ballot(L, q):
    """# (a_1..a_L) >= 0 with prefix sums S_j >= j and S_L = L + q."""
    if L == 0:
        return 1 if q == 0 else 0
    n = (q + 2) * comb(2 * L + q - 1, L - 1)
    if n % (L + q + 1):
        raise RuntimeError("ballot divisibility")
    return n // (L + q + 1)


def run_lengths(Y):
    return [len(r) for r in "".join(map(str, Y)).split("0") if r]


def problem2():
    section("P2.conservation+displacement")
    for n, top in ((5, 4), (7, 2)):
        for A in product(range(top + 1), repeat=n):
            H = n + sum(A)
            Y, Q = fifo(A, H)
            check(Q[-1] == 0 and sum(Y) == sum(A), "conservation")
            for h in (n // 2, n):
                check(sum(Y[:h]) + Q[h - 1] == sum(A[:h]), "prefix conservation")
            # explicit FIFO service times
            deps = [t for t, y in enumerate(Y) if y]
            arr = [t for t in range(n) for _ in range(A[t])]
            check(max([d - a for d, a in zip(deps, arr)], default=0) == max(Q), "max displacement = max backlog")
            check(all(d >= a for d, a in zip(deps, arr)), "causality")

    section("P2.fiber-product-formula")
    for n, B in ((6, 6), (7, 2), (7, 3), (8, 2)):
        fib = {}
        for A in product(range(B + 1), repeat=n):
            if sum(A) > n:
                continue
            Y, Q = fifo(A, n)
            if Q[-1] == 0:
                fib[tuple(Y)] = fib.get(tuple(Y), 0) + 1
        check(len(fib) == 2 ** n, "every binary word is a drained output")
        for Y, cnt in fib.items():
            want = 1
            for L in run_lengths(Y):
                want *= T_B(L, B)
            check(cnt == want, "fiber = product over runs")
    # arrivals confined to [0,n), output observed to drainage (tail h beyond n)
    n = 5
    fib = {}
    for A in product(range(2 * n + 1), repeat=n):
        if sum(A) <= 2 * n:
            Y, Q = fifo(A, 3 * n + 1)
            check(Q[-1] == 0, "horizon 3n+1 drains")
            Y = tuple(Y)
            fib[Y] = fib.get(Y, 0) + 1
    for Y, cnt in fib.items():
        want, t = 1, 0
        while t < len(Y):
            if not Y[t]:
                t += 1
                continue
            e = t
            while e < len(Y) and Y[e]:
                e += 1
            h = max(0, e - n)
            want *= ballot(e - t - h, h)
            t = e
        check(cnt == want, "ballot factor for run straddling the arrival horizon")

    section("P2.Catalan/Motzkin/ballot/Narayana")
    cat = [comb(2 * L, L) // (L + 1) for L in range(30)]
    motz = [1, 1]
    for L in range(2, 30):
        motz.append(((2 * L + 1) * motz[-1] + (3 * L - 3) * motz[-2]) // (L + 2))
    for L in range(1, 30):
        check(T_B(L, L) == cat[L] == ballot(L, 0), "Catalan")
        check(T_B(L, 2) == motz[L], "Motzkin")
        check(T_B(L, 1) == 1, "B=1 injective")
        # first-return (excursion) decomposition
        prim = [0] + [cat[j - 1] for j in range(1, L + 1)]
        check(cat[L] == sum(prim[j] * cat[L - j] for j in range(1, L + 1)), "excursion convolution")
        for B in (2, 3, 5):
            check(sum(N_B(L, k, B) for k in range(1, L + 1)) == T_B(L, B), "refinement by bursts")
        for k in range(1, L + 1):
            check(N_B(L, k, L) == comb(L, k) * comb(L, k - 1) // L, "Narayana")

    section("P2.side-information-rate")
    rates = {}
    for B in (2, 3, 4, 8, 16):
        # rational x near the minimiser of g(x)/(x-1), g = x+...+x^B
        f = lambda x: sum(x ** i for i in range(1, B + 1)) / (x - 1)
        lo, hi = 1 + F(1, 64), F(3)
        for _ in range(50):
            a, b = (2 * lo + hi) / 3, (lo + 2 * hi) / 3
            lo, hi = (lo, down(b)) if f(down(a)) < f(down(b)) else (down(a), hi)
        x = F(round(lo * 10 ** 6), 10 ** 6)
        g = sum(x ** i for i in range(1, B + 1))
        y, R = (x - 1) / g, g / (x - 1)
        rates[B] = float(ln_iv(R)[0] / LN2[1])
        check(x < F(5, 2), "x* below 5/2")
        for L in range(1, 31):
            tot = F(0)
            for k in range(1, L + 1):
                c = N_B(L, k, B)
                tot += c * y ** k
                check(c * y ** k <= 1, "N_B(L,k) <= 2^{kR}")
            check(tot <= 1, "Kraft sum over a run fiber <= 1")
            phi = 1 + g
            check(T_B(L, B) <= (phi / x) ** L, "slot-rate bound")
        # converse: normalised best count approaches the rate from below
        a = {k: max(N_B(L, k, B) for L in range(k, min(B * k, 70) + 1)) for k in (2, 4, 8)}
        check(a[2] ** 2 <= a[4] and a[4] ** 2 <= a[8], "supermultiplicativity")
        r2, r8 = ln_iv(F(a[2]))[1] / 2, ln_iv(F(a[8]))[0] / 8
        check(r2 < r8 < ln_iv(R)[0], "normalised rate increases below R_B")
    # B=2 exact: R = 3 + 2 sqrt 2; long blocks reach > 95% of the rate
    k = 160
    best = max(N_B(L, k, 2) for L in range(268, 279))
    check(ln_iv(F(best))[0] / k > F(95, 100) * ln_iv(F(58284, 10000))[1], "achieved >95% of log2(3+2sqrt2)")
    P_, Q_ = 1, 0
    for k in range(1, 26):
        P_, Q_ = 3 * P_ + 4 * Q_, 2 * P_ + 3 * Q_      # (3+2sqrt2)^k = P + Q sqrt2
        c = max(N_B(L, k, 2) for L in range(k, 2 * k + 1))
        check(c < P_ or (c - P_) ** 2 < 2 * Q_ * Q_, "exact surd bound B=2")
    # overflow bursts (A >= 2) admit no finite per-burst rate
    for L in range(2, 40):
        cnt = sum(1 for i in range(L) for j in range(i + 1, L))
        check(cnt == comb(L, 2), "one overflow burst: C(L,2) preimages")
    for n in range(2, 6):
        for A in ((1,) * i + (2,) + (1,) * (j - i - 1) + (0,) + (1,) * (n - j - 1)
                  for i in range(n) for j in range(i + 1, n)):
            Y, Q = fifo(A, n)
            check(Y == [1] * n and Q[-1] == 0, "overflow family")
    return rates


# ================================================================ Problem 3
def root_iv(costs, bits=90):
    """Dyadic bracket lo < rho <= hi with f(lo) > 1 >= f(hi), f(x)=sum x^-c."""
    f = lambda a: sum(F(ONEB ** c, a ** c) for c in costs) > 1
    ONEB = 1 << bits
    lo, hi = ONEB, len(costs) * ONEB
    while hi - lo > 1:
        mid = (lo + hi) // 2
        lo, hi = (mid, hi) if f(mid) else (lo, mid)
    return F(lo, ONEB), F(hi, ONEB)


def iroot_floor(n, k):
    lo, hi = 0, 1 << (n.bit_length() // k + 1)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        lo, hi = (mid, hi) if mid ** k <= n else (lo, mid)
    return lo


def cost_vectors(m, top):
    return [c for c in combinations_with_replacement(range(1, top + 1), m)]


def all_codes(costs, b):
    """Every prefix code (nonempty) with codeword costs <= b, as frozensets."""
    out = {frozenset([()])}
    kids = []
    for i, c in enumerate(costs):
        sub = [None]
        if c <= b:
            sub += [frozenset((i,) + w for w in code) for code in all_codes(costs, b - c)]
        kids.append(sub)
    for pick in product(*kids):
        parts = [x for x in pick if x is not None]
        if parts:
            out.add(frozenset().union(*parts))
    return out


def horizon_dp(costs, B):
    L = []
    for b in range(B + 1):
        L.append(max(1, sum(L[b - c] for c in costs if c <= b)))
    return L


def total_dp(costs, nmax):
    """G[n] = min total leaf cost of an n-leaf prefix tree."""
    INF = None
    G = [0, 0]
    for n in range(2, nmax + 1):
        H = [0] + [INF] * n
        for c in costs:
            new = [INF] * (n + 1)
            for a in range(n + 1):
                if H[a] is None:
                    continue
                for j in range(min(n - a, n - 1) + 1):
                    v = H[a] + G[j] + c * j
                    if new[a + j] is None or v < new[a + j]:
                        new[a + j] = v
            H = new
        G.append(H[n])
    return G


def leaf_profiles(costs, nmax):
    """All multisets of leaf costs of trees with n leaves and no unary nodes."""
    P = {1: {(0,)}}
    for n in range(2, nmax + 1):
        P[n] = set()
        for split in product(range(n), repeat=len(costs)):
            if sum(split) != n:
                continue
            opts = [[()] if k == 0 else [tuple(x + c for x in pr) for pr in P[k]] for k, c in zip(split, costs)]
            for pick in product(*opts):
                P[n].add(tuple(sorted(sum(pick, ()))))
    return P


def increment_sums(costs, nmax):
    """Prefix sums of the n-1 cheapest increments in the infinite tree (Thm 3.6)."""
    base = sorted([costs[0] + costs[1]] + list(costs[2:]))
    heap, inc, out = [0], [], [0, 0]
    while len(out) <= nmax:
        # expand nodes until no unexpanded node can yield a cheaper increment
        while heap and (not inc or heap[0] + base[0] <= inc[0]):
            v = heapq.heappop(heap)
            for e in base:
                heapq.heappush(inc, v + e)
            for c in costs:
                heapq.heappush(heap, v + c)
        out.append(out[-1] + heapq.heappop(inc))
    return out


def problem3():
    section("P3.binary-dominance-all-k")
    for den in range(1, 25):
        for num in range(1, 4 * den):
            u = F(num, den)
            check(4 / u - 4 / u ** 2 - 1 == -(u - 2) ** 2 / u ** 2, "identity P_k = -(u-2)^2/u^2")
    b = 1 << 80
    for k in range(1, 301):
        a = iroot_floor(4 * b ** (k + 1), k + 1)
        for x in (a, a + 1):
            val = x ** (k - 1) * (x - b) - b ** k
            if k >= 2:
                check(val < 0, "P_k(4^{1/(k+1)}) < 0")
        if k == 1:
            check(a == 2 * b, "k=1 is the unique equality case u=2")
    for k in range(2, 41):
        lo, hi = root_iv((1, k))
        check(lo ** (k + 1) > 4, "rho_k^{k+1} > 4")
        check(hi ** k - hi ** (k - 1) - 1 >= 0 > lo ** k - lo ** (k - 1) - 1, "characteristic root bracket")

    section("P3.m-ary-gap")
    table = []
    vecs = cost_vectors(2, 9) + cost_vectors(3, 6) + cost_vectors(4, 5) + cost_vectors(5, 3)
    vecs += [(1, 30), (1, 1, 20), (3, 5, 7, 11, 13), (10, 11), (40, 41), (1, 1, 1, 1, 1, 1, 1, 12)]
    for c in vecs:
        m, S = len(c), sum(c)
        lo, hi = root_iv(c)
        cbar = F(S, m)
        var = sum((x - cbar) ** 2 for x in c) / m
        D = c[-1] - c[0]
        if D == 0:
            check(lo ** S < F(m) ** m <= hi ** S, "equality for constant costs")
            continue
        check(lo ** S > m ** m, "strict dominance")
        ths = (ln_iv(lo)[0], ln_iv(hi)[1])
        lm = ln_iv(F(m))
        th0 = (lm[0] / cbar, lm[1] / cbar)
        gap = (ths[0] - th0[1], ths[1] - th0[0])
        # lower bound Phi_-(D th0)= (e^{-x}-1+x)/D^2 * var/cbar, evaluated from above
        ex = exp_iv(D * th0[1])
        low_hi = var / cbar * (1 / ex[0] - 1 + D * th0[1]) / D ** 2
        check(gap[0] > low_hi > 0, "variance lower bound")
        ex = exp_iv(D * ths[0])
        up_lo = var / cbar * (ex[0] - 1 - D * ths[0]) / D ** 2
        check(gap[1] < up_lo, "variance upper bound")
        # KL identity: cbar*theta* - ln m = D(u||p*) with p*_i = rho^{-c_i}; also Pinsker
        tv_lo = sum(abs(F(1, m) - 1 / lo ** x) for x in c) - F(1, 10 ** 15)
        check(cbar * gap[1] >= tv_lo ** 2 / 2, "Pinsker consequence of the KL identity")
        if c in ((1, 2), (1, 3), (1, 1, 2), (1, 2, 3), (40, 41)):
            table.append((c, "%.6f" % float(ths[0] / LN2[1]), "%.6f" % float(gap[0] / LN2[1]),
                          "%.6f" % float(low_hi / LN2[1])))
    prev = F(0)
    for n in (1, 2, 4, 8, 16, 32, 64, 128):
        lo, hi = root_iv((n, n + 1), 120)
        cbar = F(2 * n + 1, 2)
        num = ln_iv(lo)[0] - LN2[1] / cbar
        ratio = num / (F(1, 4) * LN2[1] ** 2 / (2 * cbar ** 3))
        check(ratio < 1 + F(1, n) and ratio > 1 - F(1, n), "sharp constant ln^2(m) var/(2 cbar^3)")

    section("P3.horizon-DP")
    for costs, B in (((1, 2), 5), ((1, 3), 6), ((2, 3), 9), ((1, 1, 2), 3), ((1, 2, 3), 4), ((2, 2, 3), 6), ((1, 1), 3)):
        L = horizon_dp(costs, B)
        for b in range(B + 1):
            codes = all_codes(costs, b)
            for code in codes:
                if len(code) == L[b]:
                    ws = list(code)
                    check(all(u == v or v[:len(u)] != u for u in ws for v in ws), "optimal code is prefix-free")
                    break
            check(max(map(len, codes)) == L[b], "DP optimum = exhaustive optimum")
    for costs in cost_vectors(2, 5) + cost_vectors(3, 4):
        lo, hi = root_iv(costs, 60)
        L = horizon_dp(costs, 60)
        for b, v in enumerate(L):
            check(v <= hi ** b, "L(b) <= rho^b")
            e = b - costs[-1] + 1
            check(v >= (lo ** e if e >= 0 else 1 / hi ** (-e)), "L(b) >= rho^(b-cmax+1)")

    section("P3.total-budget-DP")
    for costs in ((1, 2), (1, 3), (2, 3), (1, 1), (1, 1, 2), (1, 2, 3), (2, 2, 3), (3, 3, 4), (1, 1, 1), (2, 3, 4)):
        n = 7 if len(costs) == 2 else 6
        P, G = leaf_profiles(costs, n), total_dp(costs, n)
        for j in range(1, n + 1):
            check(min(map(sum, P[j])) == G[j], "G(n) = exhaustive minimum")
    strict = 0
    for costs in cost_vectors(2, 6) + cost_vectors(3, 4) + [(1, 1, 2, 2), (1, 2, 3, 9), (2, 3, 5, 6)]:
        G, inc = total_dp(costs, 40), increment_sums(costs, 40)
        lo, _ = root_iv(costs, 60)
        for n in range(1, 41):
            check(G[n] >= inc[n], "increment relaxation is a lower bound")
            if len(costs) == 2 or costs[2] >= costs[0] + costs[1]:
                check(G[n] == inc[n], "greedy increment formula exact")
            elif G[n] > inc[n]:
                strict += 1
            check((lo + F(1, 1 << 60)) ** G[n] >= F(n) ** n, "entropy bound rho^{G(n)} >= n^n")
        check(all(G[i] < G[i + 1] for i in range(1, 40)), "G strictly increasing")
    check(strict > 0, "greedy hypothesis c3 >= c1+c2 cannot be dropped")
    return table


# ================================================================ Problem 4
def waves(M, W):
    """M is a T x C matrix of bytes."""
    N = 0
    for row in M:
        w = [x.bit_count() for x in row]
        for r in range(max(w, default=0)):
            N += cdiv(sum(x > r for x in w), W)
    return N


def opt_window(M, W):
    tot = 0
    for row in M:
        w = [x.bit_count() for x in row]
        tot += max(max(w), cdiv(sum(w), W))
    return tot


def opt_global(M, W):
    col = [sum(row[c].bit_count() for row in M) for c in range(len(M[0]))]
    return max(max(col), cdiv(sum(col), W))


def wraparound(loads, W):
    """McNaughton packing; returns the slots used by each channel."""
    D = max(max(loads), cdiv(sum(loads), W))
    pos, out = 0, []
    for n in loads:
        out.append(sorted((pos + i) % D for i in range(n)))
        pos += n
    return D, out


def partitions(R, C):
    """Nonincreasing R-tuples with entries in 1..C."""
    return (t[::-1] for t in combinations_with_replacement(range(1, C + 1), R))


def global_ratio(T, C, W):
    return min(F(W), max(F(min(T, C)), 1 + min(T, max(C - W, 0)) * (1 - F(1, W))))


def byte(w):
    return (1 << w) - 1


def from_layers(layers, C):
    w = [sum(h > c for h in layers) for c in range(C)]
    return [byte(x) for x in w]


def problem4():
    section("P4.pipeline-audit")
    def beats(prog):
        n, cnt, best = len(prog), 0, len(prog)
        for mask in range(1 << (n - 1)):
            groups, cur = [], [prog[0]]
            for i in range(1, n):
                if mask >> (i - 1) & 1:
                    groups.append(cur)
                    cur = []
                cur.append(prog[i])
            groups.append(cur)
            if all(len(set(g)) == len(g) for g in groups):
                cnt += 1
                best = min(best, len(groups))
        return cnt, best
    for B in (2, 3, 4):
        check(beats([i % B for i in range(4) for _ in (0, 1)]) == (8, 5), "in-order 8 schedules, makespan 5")
    check(beats([0, 1, 0, 1, 0, 1, 0, 1]) == (34, 4), "batched B=2: F_9 = 34")
    check(beats([0, 1, 2, 3, 0, 1, 2, 3]) == (108, 2), "batched B=4: 108, makespan 2")

    section("P4.offline-optimum")
    for C in range(1, 6):
        for loads in product(range(4), repeat=C):
            if not any(loads):
                continue
            for W in (1, 2, 3, 5):
                D, slots = wraparound(loads, W)
                use = [0] * D
                for s in slots:
                    check(len(set(s)) == len(s), "channel occupies distinct waves")
                    for x in s:
                        use[x] += 1
                check(max(use) <= W, "wave width respected")

    section("P4.window-ratio-exhaustive")
    for W, C, Rmax in ((1, 5, 8), (2, 3, 8), (2, 6, 8), (3, 3, 8), (3, 4, 8), (3, 7, 8), (4, 5, 8), (4, 9, 8),
                       (5, 6, 8), (8, 9, 8), (9, 10, 8), (10, 11, 7), (12, 7, 6)):
        best = F(0)
        for R in range(1, Rmax + 1):
            for h in partitions(R, C):
                best = max(best, F(sum(cdiv(x, W) for x in h), max(R, cdiv(sum(h), W))))
        want = F(1) if C <= W else 2 - F(1, min(W, Rmax))
        check(best == want, "sup N/OPT_win = 2 - 1/min(W,m), C=%d W=%d" % (C, W))
    for W in range(1, 25):
        d = min(W, 8)
        M = [from_layers([W + 1] * (d - 1) + [1], W + 1)]
        check(F(waves(M, W), opt_window(M, W)) == 2 - F(1, d), "byte witness for 2-1/min(W,8)")

    section("P4.global-ratio-exhaustive")
    for T, C, W, cap in ((1, 3, 2, 4), (2, 3, 2, 3), (2, 4, 2, 3), (2, 4, 3, 3), (2, 5, 3, 3), (2, 3, 3, 3),
                         (3, 3, 2, 2), (3, 4, 3, 2), (3, 4, 4, 1), (1, 4, 3, 4), (1, 5, 4, 4), (2, 5, 4, 2),
                         (2, 6, 4, 2), (3, 5, 4, 1), (3, 3, 4, 2), (2, 6, 3, 3), (3, 5, 3, 1), (2, 2, 5, 3)):
        best = F(0)
        for cols in combinations_with_replacement(list(product(range(cap + 1), repeat=T)), C):
            if any(map(any, cols)):
                M = [[byte(c[t]) for c in cols] for t in range(T)]
                best = max(best, F(waves(M, W), opt_global(M, W)))
        check(best == global_ratio(T, C, W), "sup N/OPT_glob closed form T=%d C=%d W=%d" % (T, C, W))
    for T, C, W in product(range(1, 10), range(1, 21), range(1, 13)):
        want = global_ratio(T, C, W)
        k = min(T, C, W)
        if want == k:
            M = [[1 if c == t and t < k else 0 for c in range(C)] for t in range(T)]
        else:
            k = min(T, C - W)
            d = W // gcd(W, k)
            if d > 8:
                continue
            big = d - k * d // W
            M = [[0] * C for _ in range(T)]
            for t in range(k):
                M[t][t] = byte(d)
            # window 0: `big` layers gain W non-leader channels
            for c in range(k, k + W):
                M[0][c] = byte(big)
        check(F(waves(M, W), opt_global(M, W)) == want, "byte witness attains closed form")

    section("P4.skew+Gini")
    tight = 0
    for W in range(1, 7):
        for C in range(1, 2 * W + 3):
            for R in range(1, 6):
                for h in partitions(R, C):
                    E, N = sum(h), sum(cdiv(x, W) for x in h)
                    w = [sum(x > c for x in h) for c in range(C)]
                    s2 = sum(x * x for x in h)
                    G = F(sum(abs(a - b) for a in w for b in w), 2 * C * E)
                    g = C * (1 - G)
                    lam = F(E, W * R)
                    opt = max(F(R), F(E, W))
                    ok = g == F(s2, E) and 1 <= g <= C and lam <= g / W
                    bound = 1 + min(lam - F(1, W), (1 - F(1, W)) / lam)
                    ok = ok and max(R, cdiv(E, W)) <= N <= opt * max(F(1), bound)
                    if g < 2 * W + 2:
                        ok = ok and N <= R * (1 + (g / (2 * W + 2 - g)) ** 2)
                        tight += N > R and N == R * (1 + (g / (2 * W + 2 - g)) ** 2)
                    ok = ok and N >= F(E, W) * (1 + (F(W * cdiv(C, W), C) - 1) * (1 - C * G))
                    check(ok, "Gini identity / skew bounds")
    check(tight > 0, "Gini bound attained")
    for W in range(2, 13):
        for x in range(0, W * (W - 1) + 1):          # R = W^2 layers, x big ones
            R = W * W
            E, N, lam = R + W * x, R + x, F(R + W * x, W * R)
            check(E <= W * R and F(N, R) == 1 + lam - F(1, W), "lambda<=1 branch attained")
        for a in range(W - 1, 3 * W):                # R = W layers, sum a_r = a
            E, N = W * a + W, a + W
            lam = F(E, W * W)
            check(F(N, a + 1) == 1 + (1 - F(1, W)) / lam, "lambda>=1 branch attained")
        for s in range(1, W + 1):
            if s * (2 * W + 1) > W * (W + 1):
                continue
            R, x = (W + 1 - s) ** 2, s * s
            h = [W + 1] * x + [s] * (R - x)
            E, g = sum(h), F(sum(v * v for v in h), sum(h))
            check(g == 2 * s and E <= W * R and x <= R, "Gini witness profile g=2s")
            check(F(sum(cdiv(v, W) for v in h), R) == 1 + (g / (2 * W + 2 - g)) ** 2, "Gini bound sharp")
    # byte-capped Gini witness: W=8, C=9, 25 windows
    M = [from_layers([9] * x + [4] * (8 - x), 9) for x in [6] * 3 + [5] * 22]
    check(waves(M, 8) == 328 and opt_window(M, 8) == 200, "byte witness ratio 41/25 at g=8")
    ws = [[b.bit_count() for b in row] for row in M]
    E = sum(map(sum, ws))
    gbar = sum(F(sum(abs(a - b) for a in w for b in w), 2 * 9 * sum(w)) * F(sum(w), E) for w in ws)
    check(9 * (1 - gbar) == 8, "event-weighted Gini = 1/9")
    # diagonal: maximal within-window Gini, window ratio 1, global ratio min(W,C)
    for W in range(1, 13):
        M = [[1 if c == t else 0 for c in range(W)] for t in range(W)]
        check(waves(M, W) == opt_window(M, W) == W and opt_global(M, W) == 1, "Gini does not control OPT_glob")


def controls():
    """Deliberately wrong variants must be rejected by the same machinery."""
    section("controls")
    check(any((T + (T - f) * C + 8 * (T * C - Z) < 8 * T * C) != (8 * F(Z, T * C) > 1 + F(1, C))
              for T, C in ((6, 3),) for f in range(7) for Z in range(f * C, 19)), "dropping f0 is detected")
    check(any(T_B(L, 3) != comb(2 * L, L) // (L + 1) for L in range(1, 6)), "cap B matters")
    check(global_ratio(2, 4, 3) != 1 + 2 * (1 - F(1, 3)), "naive global bound not attained at (2,4,3)")
    check(total_dp((1, 1, 1), 2)[2] == 2 and increment_sums((1, 1, 1), 2)[2] == 1, "greedy fails for (1,1,1)")
    try:
        check(1 == 2, "control")
    except RuntimeError:
        check(True, "check() raises")
    else:
        raise RuntimeError("check() is inert")


def main():
    r1 = problem1()
    r2 = problem2()
    r3 = problem3()
    problem4()
    controls()
    print("P1 bits/event for m=4,8,16,32 (C=20; p=1/100, gamma=1 unless fitted):")
    for r in r1:
        print("   %-10s %-28s m*=%-2d %s" % (r[0], r[1], r[2], r[3]))
    print("P2 worst-case side information R_B (bits/burst):", {k: round(v, 4) for k, v in r2.items()})
    print("P3 (costs, capacity, gap, variance lower bound) in bits/unit cost:")
    for r in r3:
        print("  ", r)
    for k, v in COUNTS.items():
        print("PASS %-34s %8d" % (k, v))
    print("ALL PASS: %d checks in %d groups" % (sum(COUNTS.values()), len(COUNTS)))


if __name__ == "__main__":
    main()
