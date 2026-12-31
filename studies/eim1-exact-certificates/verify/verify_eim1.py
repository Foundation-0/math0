#!/usr/bin/env python3
"""Checks the statements of the Lean library by other means, then damages each statement.

Everything is decided with whole numbers and fractions. No code is shared with the Lean files, and the
methods differ from the proofs: brute force, simulation, elimination and enumeration.

Each check takes the claim as an argument. The first pass hands it the true claim and must succeed. The
second pass hands it wrong claims, one at a time, and every one must be refuted.

Usage: python3 -I -B verify_eim1.py [--quick]
"""
import datetime
import hashlib
import itertools
import random
import sys
from fractions import Fraction as F
from math import comb, gcd, isqrt

CHECKS = {}
MUTANTS = []


class Refuted(Exception):
    """The claim handed to a check is false."""


def need(ok, *why):
    if not ok:
        raise Refuted(" ".join(str(w) for w in why))


def check(claim):
    def wrap(fn):
        CHECKS[fn.__name__] = (fn, claim)
        return fn
    return wrap


def mutant(name, label, claim):
    MUTANTS.append((name, label, claim))


# ---------------------------------------------------------------- clocks

def lucas(m, n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, m * b + a
    return a


def lucas_v(m, n):
    a, b = 2, m
    for _ in range(n):
        a, b = b, m * b + a
    return a


def closed_grid(m, n):
    r = n // 2
    if n % 2 == 0:
        return abs(lucas_v(m, r)) if r % 2 else gcd(abs(m), 2) * abs(lucas(m, r))
    return 2 if m % 2 and n % 3 == 0 else 1


@check(closed_grid)
def return_grid(claim):
    """gcd(U_n, U_(n-1) - 1) against the closed form, for 41 values of m and 72 ages."""
    for m in range(-20, 21):
        for n in range(1, 73):
            need(gcd(lucas(m, n), lucas(m, n - 1) - 1) == claim(m, n), "grid", m, n)
    need(claim(1, 24) == 144 and claim(1, 20) == 55 and claim(2, 24) == 27720, "examples")
    return 41 * 72


mutant("return_grid", "V for every even age", lambda m, n: abs(lucas_v(m, n // 2)) if n % 2 == 0 else closed_grid(m, n))
mutant("return_grid", "drop gcd(m,2)", lambda m, n: abs(lucas(m, n // 2)) if n % 4 == 0 else closed_grid(m, n))
mutant("return_grid", "2 at every third age", lambda m, n: 2 if n % 6 == 3 else closed_grid(m, n))
mutant("return_grid", "1 at every odd age", lambda m, n: 1 if n % 2 else closed_grid(m, n))


def sign_quad(a, b, m, norm=-1):
    """Sign of a + b x for the larger root x of x^2 = m x - norm."""
    disc = m * m - 4 * norm
    t = 2 * a + b * m                   # 2 (a + b x) = t + b sqrt(disc)
    if b == 0:
        return (t > 0) - (t < 0)
    if t == 0:
        return 1 if b > 0 else -1
    if (t > 0) == (b > 0):
        return 1 if t > 0 else -1
    big = t * t - b * b * disc
    return ((big > 0) - (big < 0)) * (1 if t > 0 else -1)


def year(a, b, q, m, norm=-1):
    """One year of the greedy clock: x (a + b x) - d q, with the digit d."""
    a, b = -norm * b, a + m * b
    d = 0
    while sign_quad(a - q, b, m, norm) >= 0:
        a -= q
        d += 1
    return a, b, d


def period_claim(m, q, n):
    return closed_grid(m, n) % q == 0


@check(period_claim)
def period_law(claim):
    """Simulated clocks: the ages at which p/q is home are those where q divides the grid."""
    seen = 0
    for m, qmax in ((1, 34), (2, 16), (3, 12), (4, 9)):
        for q in range(1, qmax + 1):
            for p in range(q):
                if gcd(p, q) != 1:
                    continue
                a, b, last = p, 0, None
                for n in range(1, 61):
                    a, b, d = year(a, b, q, m)
                    need(d <= m and (last != m or d == 0), "digits", m, q, p, n)
                    home = (a, b) == (p, 0)
                    need(home == claim(m, q, n), "home", m, q, p, n)
                    need(not home or d < m, "mid letter", m, q, p, n)
                    last = d
                    seen += 1
    return seen


mutant("period_law", "home one year late", lambda m, q, n: closed_grid(m, n + 1) % q == 0)
mutant("period_law", "needs a multiple of q^2", lambda m, q, n: closed_grid(m, n) % (q * q) == 0)
mutant("period_law", "only U_n matters", lambda m, q, n: lucas(m, n) % q == 0)


@check((24, 24, 20, 3))
def clock_examples(claim):
    """First returns of 19:30, 22:50, 04:48 and noon, with every multiple of 1/q returning."""
    out = []
    for p, q in ((13, 16), (137, 144), (1, 5), (1, 2)):
        a, b, n = p, 0, 0
        while True:
            a, b, _ = year(a, b, q, 1)
            n += 1
            if (a, b) == (p, 0):
                break
        out.append(n)
    need(tuple(out) == claim, out)
    # with norm +1 no fraction strictly between 0 and 1 is ever home
    for q in range(2, 20):
        for p in range(1, q):
            a, b = p, 0
            for _ in range(80):
                a, b, _d = year(a, b, q, 3, 1)
                need((a, b) != (p, 0), "norm +1", p, q)
    return 4


mutant("clock_examples", "04:48 on the ten-minute grid", (24, 24, 24, 3))


class LetterClock:
    """Letters of 1..k years. The scale is bracketed to 2^-200 and every sign is decided by it."""

    def __init__(self, k):
        self.k = k
        lo, hi = 1 << 200, 2 << 200
        while hi - lo > 1:
            mid = (lo + hi) // 2
            v = mid ** k - sum(mid ** i << (200 * (k - i)) for i in range(k))
            lo, hi = (mid, hi) if v < 0 else (lo, mid)
        self.low = [lo ** i << (200 * (k - 1 - i)) for i in range(k)]
        self.high = [hi ** i << (200 * (k - 1 - i)) for i in range(k)]

    def nonneg(self, v):
        if not any(v):
            return True
        lo = sum(c * (self.low[i] if c >= 0 else self.high[i]) for i, c in enumerate(v))
        hi = sum(c * (self.high[i] if c >= 0 else self.low[i]) for i, c in enumerate(v))
        if lo > 0:
            return True
        need(hi < 0, "bracket too wide")
        return False

    def step(self, v, q):
        t = v[-1]
        w = (t,) + tuple(c + t for c in v[:-1])
        u = (w[0] - q,) + w[1:]
        return (u, 1) if self.nonneg(u) else (w, 0)

    def orbit(self, p, q):
        """Year of the first repeated state, years round the ring, and the digits."""
        v = (p,) + (0,) * (self.k - 1)
        seen, digits, n = {}, [], 0
        while v not in seen:
            seen[v] = n
            v, d = self.step(v, q)
            digits.append(d)
            n += 1
        return seen[v], n - seen[v], digits


@check({3: (28, {(26, 27): (8, 117, 9, 4, 73), (27, 28): (8, 48, 10, 4, 28)}),
        4: (31, {(30, 31): (12, 61568, 13, 6, 34991)})})
def longer_letters(claim):
    """All fractions with small denominators. Each failure gives the digit tail, the ring in years,
    the year of the first letter end on the ring, and the letters in the tail and in the ring."""
    n = 0
    for k, (top, expected) in claim.items():
        clock, found = LetterClock(k), {}
        for q in range(1, top + 1):
            for p in range(q):
                if gcd(p, q) != 1:
                    continue
                n += 1
                tail, ring, digits = clock.orbit(p, q)
                if tail == 0:
                    continue
                digits = digits + digits[tail:tail + k]
                first = next(i + 1 for i in range(tail, len(digits)) if digits[i] == 0)
                found[p, q] = (tail, ring, first, digits[:first].count(0), digits[tail:tail + ring].count(0))
        need(found == expected, k, found)
    return n


mutant("longer_letters", "a ring of 116 years", {3: (28, {(26, 27): (8, 116, 9, 4, 73), (27, 28): (8, 48, 10, 4, 28)})})
mutant("longer_letters", "27/28 comes home", {3: (28, {(26, 27): (8, 117, 9, 4, 73)})})
mutant("longer_letters", "five letters in the tail", {3: (28, {(26, 27): (8, 117, 9, 5, 73), (27, 28): (8, 48, 10, 4, 28)})})


def survivors(scale, lo, hi, vectors, depth):
    """Depth at which no reversed history is left, for x in [lo, hi] (numerators over scale).

    z is the twin of beta with positive imaginary part. Real parts are scaled integers, imaginary
    parts are kept as multiples of Im z, which are again polynomials in beta. |z| < 0.7374."""
    b = None
    a0, a1 = scale, 2 * scale
    while a1 - a0 > 1:
        mid = (a0 + a1) // 2
        if mid ** 3 - mid ** 2 * scale - mid * scale ** 2 - scale ** 3 < 0:
            a0 = mid
        else:
            a1 = mid
    b = a0
    b2 = b * b // scale
    re = [scale, (scale - b) // 2, (3 * scale - b2) // 2]
    im = [0, scale, scale - b]
    for _ in range(depth):
        re.append(re[-1] + re[-2] + re[-3])
        im.append(im[-1] + im[-2] + im[-3])
    radius = [scale]
    for _ in range(depth + 1):
        radius.append(radius[-1] * 7374 // 10000 + 1)
    worst = 0
    for v in vectors:
        a, c, d = v
        if (c, d) == (0, 0) and a:                  # x + a leaves [0, 1)
            continue
        real = a * scale + c * b + d * b2
        slack = 200
        # x stays in one interval along a branch; the state x + v lies in [0, 1)
        x0, x1 = max(lo, -real - slack), min(hi, scale - real + slack)
        w0 = a * scale + c * re[1] + d * re[2]
        i0 = c * im[1] + d * im[2]
        stack = [(0, w0, i0, 0, x0, x1)]
        while stack:
            j, w, i, ones, x0, x1 = stack.pop()
            err = 1000 << j
            rr = 4 * radius[j] + err
            x0, x1 = max(x0, -w - rr), min(x1, -w + rr)
            if x0 > x1 or abs(i) > 8 * radius[j] + err:
                worst = max(worst, j)
                continue
            need(j < depth, "history left", v)
            stack.append((j + 1, w, i, 0, x0, x1))
            if ones < 2:
                # after a one the state is below beta - 1, after two ones below beta^2 - beta - 1
                cap = x1
                if ones == j and j < 2:
                    # x + v < cap is strict and x >= 0, so v = cap is impossible; rounding cannot see that
                    if v == ((-1, 1, 0) if j == 0 else (-1, -1, 1)):
                        continue
                    cap = min(x1, (b - scale if j == 0 else b2 - b - scale) - real + slack)
                stack.append((j + 1, w + re[j], i + im[j], ones + 1, x0, cap))
    return worst


@check((96159173517946807642, 96159173517946807643))
def wall(claim):
    """The bound for clocks with letters of 1, 2, 3 years, by finite exclusion of histories.

    Every history that recurs differs from x by a whole element a + c beta + d beta^2 with
    |a|, |c|, |d| <= 13. Below the lower bound only 0 is left, so every fraction there comes home.
    At the upper bound 0 itself is excluded."""
    lo, hi = claim
    s1, s2 = 10 ** 40, 10 ** 170
    box = [v for v in itertools.product(range(-13, 14), repeat=3) if v not in ((0, 0, 0), (-2, -1, 1))]
    d1 = survivors(s1, 0, 193 * s1 // 200, box, 40)
    d2 = survivors(s2, 0, lo * 10 ** 150, [(-2, -1, 1)], 260)
    d3 = survivors(s2, hi * 10 ** 150, hi * 10 ** 150, [(0, 0, 0)], 260)
    need(25 * 10 ** 20 < 26 * lo and 27 * hi < 26 * 10 ** 20, "order")
    return "%d/%d/%d" % (d1, d2, d3)


mutant("wall", "lower bound one unit higher", (96159173517946807643, 96159173517946807644))
mutant("wall", "upper bound one unit lower", (96159173517946807641, 96159173517946807642))


# ---------------------------------------------------------------- parity cube

def cube_lines():
    idx = lambda i, j, k: 16 * i + 4 * j + k
    out = []
    for a in range(4):
        for b in range(4):
            out.append(sum(1 << idx(t, a, b) for t in range(4)))
            out.append(sum(1 << idx(a, t, b) for t in range(4)))
            out.append(sum(1 << idx(a, b, t) for t in range(4)))
    return out


def rank2(rows):
    basis = {}
    for r in rows:
        while r:
            top = r.bit_length() - 1
            if top not in basis:
                basis[top] = r
                break
            r ^= basis[top]
    return len(basis)


def cube_weights():
    """Weights of the cube code, from four slices of the flat code that add up to nothing."""
    rows = [15 << (4 * i) for i in range(4)] + [0x1111 << i for i in range(4)]
    flat = [w for w in range(1 << 16) if all(bin(w & r).count("1") % 2 == 0 for r in rows)]
    weight = {w: bin(w).count("1") for w in flat}
    total = [0] * 65
    kinds = {}
    for z in flat:
        poly = [0] * 33
        for a in flat:
            poly[weight[a] + weight[a ^ z]] += 1
        kinds[tuple(poly)] = kinds.get(tuple(poly), 0) + 1
    for poly, times in kinds.items():
        for i, x in enumerate(poly):
            if x:
                for j, y in enumerate(poly):
                    total[i + j] += times * x * y
    return total


def krawtchouk(n, k, x):
    return sum((-1) ** j * comb(x, j) * comb(n - x, k - j) for j in range(k + 1))


CUBE = {"rank": 37, "dim": 27, "d": 8, "boxes": 216, "dual d": 4, "dual lines": 48, "tags": 64,
        "weights": {0: 1, 8: 216, 12: 1728, 14: 6912, 16: 24732, 18: 97536, 20: 395712, 22: 1128960, 24: 3706344,
                    26: 7755264, 28: 16818048, 30: 22468608, 32: 29409606}}


@check(CUBE)
def parity_cube(claim):
    lines = cube_lines()
    rank = rank2(lines)
    # the tensor sum <1>(x)V(x)V + ... is spanned by the lines, so its rank is the dual dimension
    w = cube_weights()
    d = next(i for i in range(1, 65) if w[i])
    dual = [sum(w[x] * krawtchouk(64, k, x) for x in range(65)) for k in range(5)]
    need(all(v % (1 << 27) == 0 for v in dual), "MacWilliams")
    dual = [v >> 27 for v in dual]
    dd = next(i for i in range(1, 5) if dual[i])
    # odd lines left by a flip in each place
    syn = [sum(1 << r for r, l in enumerate(lines) if l >> p & 1) for p in range(64)]
    tags = len(set(syn))
    for p in range(64):
        for q in range(64):
            need(p == q or syn[p] ^ syn[q] not in syn, "second flip hidden", p, q)
    got = {"rank": rank, "dim": 64 - rank, "d": d, "boxes": w[d], "dual d": dd, "dual lines": dual[dd], "tags": tags,
           "weights": {i: v for i, v in enumerate(w[:33]) if v}}
    need(sum(w) == 1 << 27 and w == w[::-1], "size")
    need(got == claim, got)
    return sum(w)


mutant("parity_cube", "all 48 lines independent", {**CUBE, "rank": 48, "dim": 16})
mutant("parity_cube", "one weight off by one", {**CUBE, "weights": {**CUBE["weights"], 20: 395713}})
mutant("parity_cube", "distance 6", {**CUBE, "d": 6})


def best_share(q, l, M):
    t, r = divmod(M, q ** (l - 1))
    return 1 - F(2 * (q ** (l - 1) * comb(t, 2) + r * t), q * M)


@check((best_share, F(12641, 14336)))
def tag_menu(claim):
    """The best share of misreadings caught: every menu for four small shapes, then the message."""
    share, message = claim
    n = 0
    for q, l in ((2, 2), (2, 3), (3, 2), (4, 2)):
        words = list(itertools.product(range(q), repeat=l))
        near = []
        for a, w in enumerate(words):
            near.append(sum(1 << b for b, v in enumerate(words) if sum(x != y for x, y in zip(w, v)) == 1))
        fewest = {}
        for menu in range(1, 1 << len(words)):
            size = bin(menu).count("1")
            s, rest = 0, menu
            while rest:
                low = rest & -rest
                s += bin(near[low.bit_length() - 1] & menu).count("1")
                rest ^= low
            fewest[size] = min(fewest.get(size, 1 << 30), s)
            n += 1
        for M, s in fewest.items():
            need(1 - F(s, l * q * M) == share(q, l, M), "menu", q, l, M)
    need(share(7, 11, 28 ** 6) == message, share(7, 11, 28 ** 6))
    need(7 ** 10 < 28 ** 6 <= 7 ** 11 and 28 ** 6 - 7 ** 10 == 199415055, "eleven signs")
    return n


mutant("tag_menu", "forget the partly filled class", (lambda q, l, M: 1 - F(2 * q ** (l - 1) * comb(M // q ** (l - 1), 2), q * M), F(12641, 14336)))
mutant("tag_menu", "12642/14336", (best_share, F(12642, 14336)))
mutant("tag_menu", "six misreadings a digit", (lambda q, l, M: 1 - (1 - best_share(q, l, M)) * F(q, q - 1), F(12641, 14336)))


# ---------------------------------------------------------------- bursts

def char_poly(M):
    """Faddeev and LeVerrier, highest power first."""
    n = len(M)
    c, N = [F(1)], [[F(0)] * n for _ in range(n)]
    for k in range(1, n + 1):
        N = [[sum(M[i][t] * N[t][j] for t in range(n)) + (c[-1] if i == j else 0) for j in range(n)] for i in range(n)]
        c.append(-sum(M[i][t] * N[t][i] for i in range(n) for t in range(n)) / k)
    return c


def burst_matrix(B):
    A = [[F(0)] * B for _ in range(B)]
    for i in range(B - 1):
        A[i][i + 1] = F(1)
    A[B - 1] = [F(1, B - 1)] + [F(2, B - 1)] * (B - 1)
    out, P = [[F(0)] * B for _ in range(B)], [[F(i == j) for j in range(B)] for i in range(B)]
    for k in range(1, B + 1):
        out = [[out[i][j] + k * P[i][j] for j in range(B)] for i in range(B)]
        P = [[sum(P[i][t] * A[t][j] for t in range(B)) for j in range(B)] for i in range(B)]
    return out


POLYS = {2: [1, -6, 1], 3: [4, -56, 24, -3], 4: [27, -680, 540, -160, 16],
         5: [256, -10128, 12800, -6600, 1500, -125], 6: [3125, -178542, 328125, -257040, 98280, -18144, 1296]}


@check(POLYS)
def burst_polynomials(claim):
    for B, want in claim.items():
        got = [(B - 1) ** (B - 1) * c for c in char_poly(burst_matrix(B))]
        need(got == want, B, [str(c) for c in got])
    return len(claim)


mutant("burst_polynomials", "one wrong sign", {**POLYS, 3: [4, -56, 24, 3]})
mutant("burst_polynomials", "10127 for 10128", {**POLYS, 5: [256, -10127, 12800, -6600, 1500, -125]})


def log2_floor(num, den, places):
    """floor(10^places log2(num/den)), by squaring an enclosure in whole numbers."""
    whole = 0
    while num >= 2 * den:
        den *= 2
        whole += 1
    bits, one = places * 10 // 3 + 12, 1 << 220
    lo, hi, frac = num * one // den, num * one // den + 1, 0
    for _ in range(bits):
        lo, hi, frac = lo * lo // one, hi * hi // one + 1, 2 * frac
        if lo >= 2 * one:
            lo, hi, frac = lo // 2, hi // 2 + 1, frac + 1
        else:
            need(hi < 2 * one, "log precision")
    a = ((whole << bits) + frac) * 10 ** places
    need(a >> bits == (a + 10 ** places) >> bits, "log digits")
    return a >> bits


def burst_price(B):
    """min g(x)/(x-1), from the sign change of its slope, as a fraction good to about 10^-40."""
    def slope(n, d):
        return (B - 1) * n ** B - 2 * sum(n ** i * d ** (B - i) for i in range(1, B)) - d ** B
    d = 10 ** 24
    lo, hi = d, 4 * d
    while hi - lo > 1:
        mid = (lo + hi) // 2
        lo, hi = (mid, hi) if slope(mid, d) < 0 else (lo, mid)
    x = F(lo, d)
    return sum(x ** i for i in range(1, B + 1)) / (x - 1)


RATES = {2: 2543106606327223, 3: 3761461235540771, 4: 4607306164344508, 5: 5258278165954617,
         6: 5788165855995968, 8: 6622006369264837, 16: 8625608052955048}


@check(RATES)
def burst_rates(claim):
    """Fifteen decimals of each price, and the largest root of each polynomial."""
    for B, digits in claim.items():
        v = burst_price(B)
        need(log2_floor(v.numerator, v.denominator, 15) == digits, "rate", B)
        if B in POLYS:
            at = lambda z: sum(c * z ** (len(POLYS[B]) - 1 - i) for i, c in enumerate(POLYS[B]))
            eps = F(1, 10 ** 30)
            need(at(v - eps) < 0 < at(v + eps), "root", B)
    return len(claim)


mutant("burst_rates", "last digit of R_2", {**RATES, 2: 2543106606327224})
mutant("burst_rates", "R_16 one unit low", {**RATES, 16: 8625608052955047})


def play(arrivals, q=0):
    log = []
    for a in arrivals:
        d = q + a - 1
        log.append((d >= 0, abs(d)))
        q = max(d, 0)
    return log, q


@check({"joint": 1, "beat price": 1388483827261234})
def queue_logs(claim):
    """All histories of up to 8 places with at most 2 arrivals, sorted by what each log keeps."""
    y_dots = 1 / burst_price(2)
    n = 0
    for L in range(1, 9):
        dots, beats, both = {}, {}, {}
        for A in itertools.product(range(3), repeat=L):
            log, q = play(A)
            both.setdefault(tuple(log), []).append(A)
            if q:
                continue
            k = sum(a > 0 for a in A)
            dots.setdefault(tuple(d for d, _ in log), []).append(k)
            beats.setdefault(tuple(b for _, b in log), []).append(k)
            n += 1
        need(max(len(v) for v in both.values()) == claim["joint"], "joint")
        need(all(sum(y_dots ** k for k in v) <= 1 + F(1, 10 ** 20) for v in dots.values()), "Kraft, dots")
        # y = 38/100 lies below phi^-2 and 39/100 above it
        need(all(sum(F(38, 100) ** k for k in v) <= 1 for v in beats.values()), "Kraft, beats")
        ones = tuple([1] * (L - 1) + [0])
        need(sorted(beats[ones]) == sorted([1] + list(range(1, L))), "fibre", L)
    need(sum(F(39, 100) ** k for k in [1] + list(range(1, 40))) > 1, "price is sharp")
    # phi^2 = (3 + sqrt 5)/2
    s = 10 ** 60
    need(log2_floor(3 * s + isqrt(5 * s * s), 2 * s, 15) == claim["beat price"], "2 log2 phi")
    return n


mutant("queue_logs", "dots and beats leave a pair", {"joint": 2, "beat price": 1388483827261234})
mutant("queue_logs", "price log2 phi", {"joint": 1, "beat price": 694241913630617})


@check(lambda L: comb(L, 2))
def one_overflow(claim):
    """Runs of L dots with one double arrival that end empty and count only that place."""
    for L in range(2, 10):
        n = 0
        for A in itertools.product(range(3), repeat=L):
            if A.count(2) == 1:
                log, q = play(A)
                n += q == 0 and all(d for d, _ in log)
        need(n == claim(L), L, n)
    return 8


mutant("one_overflow", "L - 1 places", lambda L: L - 1)


@check(lambda L, h: comb(2 * L + h + 1, L) - (comb(2 * L + h + 1, L - 1) if L else 0))
def last_runs(claim):
    """Busy runs of L + 1 places that leave h waiting, and the older form of the count."""
    for L in range(0, 7):
        count = {0: 1}
        for _ in range(L + 1):
            new = {}
            for q, c in count.items():
                for a in range(0, L + 6):
                    if q + a >= 1:
                        new[q + a - 1] = new.get(q + a - 1, 0) + c
            count = new
        for h in range(0, 5):
            need(count[h] == claim(L, h), L, h)
            need(count[h] * (L + 1 + h + 1) == (h + 2) * comb(2 * (L + 1) + h - 1, L), "ballot", L, h)
    return 35


mutant("last_runs", "Catalan whatever is left", lambda L, h: comb(2 * L + 2, L + 1) // (L + 2))


# ---------------------------------------------------------------- networks

def det(M):
    M = [list(map(F, r)) for r in M]
    out = F(1)
    for i in range(len(M)):
        p = next((r for r in range(i, len(M)) if M[r][i]), None)
        if p is None:
            return 0
        if p != i:
            M[i], M[p] = M[p], M[i]
            out = -out
        out *= M[i][i]
        for r in range(i + 1, len(M)):
            f = M[r][i] / M[i][i]
            M[r] = [x - f * y for x, y in zip(M[r], M[i])]
    return out


def policy_det(n, parents):
    L = [[0] * n for _ in range(n)]
    for v, P in enumerate(parents):
        for u in P:
            L[v][v] += 1
            if u < n:
                L[v][u] -= 1
    return det(L)


@check(policy_det)
def rooted_policies(claim):
    """All choices of one parent for each vertex, against the determinant, for 400 networks."""
    rng = random.Random(1)
    for _ in range(400):
        n = rng.randint(1, 5)
        parents = [[rng.randrange(n + 2) for _ in range(rng.randint(1, 3))] for _ in range(n)]
        good = 0
        for f in itertools.product(*parents):
            ok = True
            for v in range(n):
                steps = 0
                while v < n and steps <= n:
                    v, steps = f[v], steps + 1
                ok &= v >= n
            good += ok
        need(claim(n, parents) == good, n, parents)
    need(claim(2, [[2, 1], [2, 0]]) == 3, "two-way street")
    return 400


def product_count(n, parents):
    out = 1
    for P in parents:
        out *= len(P)
    return out


mutant("rooted_policies", "product even with loops", product_count)


def order_count(n, ties, pins):
    comp = list(range(n))
    par = [0] * n
    for a, b, c in ties:
        if comp[a] != comp[b]:
            old, new, s = comp[b], comp[a], par[a] ^ par[b] ^ c
            for v in range(n):
                if comp[v] == old:
                    comp[v], par[v] = new, par[v] ^ s
        elif par[a] ^ par[b] != c:
            return 0
    fixed = {}
    for v, x in pins:
        if fixed.setdefault(comp[v], x ^ par[v]) != x ^ par[v]:
            return 0
    return 2 ** len(set(comp) - set(fixed))


@check(order_count)
def beat_orders(claim):
    """Assignments of one bit to each meeting, by trying all of them, for 1500 systems."""
    rng = random.Random(2)
    for _ in range(1500):
        n = rng.randint(1, 7)
        ties = [(rng.randrange(n), rng.randrange(n), rng.randrange(2)) for _ in range(rng.randint(0, n))]
        ties = [t for t in ties if t[0] != t[1]]
        pins = [(rng.randrange(n), rng.randrange(2)) for _ in range(rng.randint(0, 2))]
        k = sum(all(x[a] ^ x[b] == c for a, b, c in ties) and all(x[v] == b for v, b in pins)
                for x in itertools.product((0, 1), repeat=n))
        need(claim(n, ties, pins) == k, n, ties, pins, k)
    return 1500


mutant("beat_orders", "pins ignored", lambda n, t, p: order_count(n, t, []))
mutant("beat_orders", "contradictions ignored", lambda n, t, p: order_count(n, t, p) or 1)


@check(lambda h, d: 0 if d is None else max(h - d, 0))
def lifted_pose(claim):
    """The least displacement, by repair until nothing is violated, against (h - d)+."""
    rng = random.Random(3)
    for _ in range(500):
        n = rng.randint(2, 7)
        edges = [(rng.randrange(n), rng.randrange(n), rng.randint(0, 4)) for _ in range(rng.randint(1, 12))]
        dist = [0] + [None] * (n - 1)
        for _ in range(n):
            for u, v, s in edges:
                if dist[u] is not None and (dist[v] is None or dist[u] + s < dist[v]):
                    dist[v] = dist[u] + s
        prev = None
        for h in range(0, 9):
            p = [h] + [0] * (n - 1)
            moved = True
            while moved:
                moved = False
                for u, v, s in edges:
                    if p[u] - s > p[v]:
                        p[v], moved = p[u] - s, True
            need(p == [claim(h, d) for d in dist], edges, h)
            for u, v, s in edges:
                if s:
                    taut = p[u] == p[v] + s
                    need(taut == (dist[u] is not None and dist[v] == dist[u] + s and h >= dist[v]), "goes taut")
            prev = p
    return 4500


mutant("lifted_pose", "no floor at zero", lambda h, d: 0 if d is None else h - d)
mutant("lifted_pose", "everything moves by h", lambda h, d: 0 if d is None else h)


@check((306, 20, 10, 4, [(4, 1, z, 1, z, 5) for z in range(1, 5)], [9, 10, 11, 12], 3))
def marionettes(claim):
    """All cost tables, played on the longest-path schedule rather than on the two equations."""
    def starts(t, h):
        x, y, z, u, v, w = t
        cost = ((1, 3, x), (1, y, z), (u, v, 1))
        ready = (0, 2 + h, w)
        s = [[0] * 3 for _ in range(3)]
        for i in range(3):
            for j in range(3):
                s[i][j] = max(ready[i] if j == 0 else s[i][j - 1] + cost[i][j - 1],
                              s[i - 1][j] + cost[i - 1][j] if i else 0)
        return s, cost

    def fits(t):
        s = [starts(t, h)[0] for h in range(6)]
        return s[2][2][1] == s[0][2][1] < s[3][2][1] and s[4][2][2] == s[0][2][2] < s[5][2][2]

    six = [t for t in itertools.product(range(1, 7), repeat=5) for t in [t]]
    many = [t + (w,) for t in six for w in range(9) if fits(t + (w,))]
    twenty = [t for t in many if max(t[:5]) <= 4]

    def touch(t, h, j):
        s, c = starts(t, h)
        return s[2][j - 1] + c[2][j - 1] == s[1][j] + c[1][j]
    ten = [t for t in twenty if touch(t, 2, 1)]
    four = [t for t in ten if touch(t, 4, 2)]
    rows = [[a - b for a, b in zip(t, twenty[0])] for t in twenty]
    rank = 0
    rows = [list(map(F, r)) for r in rows]
    for c in range(6):
        p = next((i for i in range(rank, len(rows)) if rows[i][c]), None)
        if p is None:
            continue
        rows[rank], rows[p] = rows[p], rows[rank]
        for i in range(len(rows)):
            if i != rank and rows[i][c]:
                f = rows[i][c] / rows[rank][c]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[rank])]
        rank += 1
    motion = {tuple(tuple(b - a for a, b in zip(sum(starts(t, 0)[0], []), sum(starts(t, h)[0], []))) for h in range(8)) for t in four}
    need(len(motion) == 1, "a bell tells them apart")
    got = (len(many), len(twenty), len(ten), len(four), four, [starts(t, 0)[0][2][2] for t in four], 6 - rank)
    need(got == claim, got)
    return len(six) * 9


mutant("marionettes", "nineteen tables", (306, 19, 10, 4, [(4, 1, z, 1, z, 5) for z in range(1, 5)], [9, 10, 11, 12], 3))
mutant("marionettes", "same starting hour", (306, 20, 10, 4, [(4, 1, z, 1, z, 5) for z in range(1, 5)], [9, 9, 9, 9], 3))


def normal_form(net):
    if net[0] == "one":
        return net[1], net[2]
    (a, b), (c, d) = normal_form(net[1]), normal_form(net[2])
    return (max(c, a + d), b + d) if net[0] == "seq" else (max(a, c), max(b, d))


@check(normal_form)
def relay(claim):
    """Random networks of waits, run directly and through one wait max(a, x + b)."""
    rng = random.Random(4)

    def build(k):
        if k == 0:
            return ("one", rng.randint(-9, 9), rng.randint(-4, 6))
        i = rng.randrange(k)
        return (rng.choice(("seq", "par")), build(i), build(k - 1 - i))

    def run(net, x):
        if net[0] == "one":
            return max(net[1], x + net[2])
        if net[0] == "seq":
            return run(net[2], run(net[1], x))
        return max(run(net[1], x), run(net[2], x))
    for _ in range(600):
        net = build(rng.randint(0, 7))
        a, b = claim(net)
        for x in range(-40, 41):
            need(run(net, x) == max(a, x + b), net, x)
    return 600 * 81


mutant("relay", "doors do not shift", lambda net: normal_form(net) if net[0] != "seq" else
       (max(normal_form(net[1])[0], normal_form(net[2])[0]), normal_form(net[1])[1] + normal_form(net[2])[1]))


# ---------------------------------------------------------------- batches

def layers(window):
    return [sum(1 for x in window if x > k) for k in range(max(window))] if any(window) else []


def simple(load, W):
    return sum(-(-h // W) for w in load for h in layers(w))


def best(load, W):
    """Shortest plan over all windows, built and checked."""
    tot = [sum(c) for c in zip(*load)]
    D = max(max(tot), -(-sum(tot) // W))
    if D == 0:
        return 0
    jobs = [c for c, k in enumerate(tot) for _ in range(k)]
    for r in range(D):
        batch = jobs[r::D]
        need(len(batch) <= W and len(set(batch)) == len(batch), "plan")
    return D


@check((F(11, 4), F(25, 9), F(41, 25)))
def batches(claim):
    """Witness loads reach the ratios and 30,000 random loads never pass the bounds."""
    capped, free, byte = claim

    def leaders(d, e):
        return [[d, 0] + [e] * 9, [0, d] + [0] * 9]
    a, b = leaders(4, 3), leaders(9, 7)
    need(max(map(max, a)) <= 8, "cap")
    need(F(simple(a, 9), best(a, 9)) == capped and F(simple(b, 9), best(b, 9)) == free, "witness")
    win = [[5 + 3] * 4 + [5] * 5] * 22 + [[6 + 2] * 4 + [6] * 5] * 3
    opt = sum(best([w], 8) for w in win)
    need((simple(win, 8), opt) == (328, 200) and F(328, 200) == byte, "byte case")
    squares = sum(h * h for w in win for h in layers(w))
    need(squares == 8 * sum(map(sum, win)), "skew")
    rng = random.Random(5)
    for i in range(30000):
        top = rng.randint(1, 8)
        load = [[rng.randint(0, top) if rng.random() < .6 else 0 for _ in range(11)] for _ in range(2)]
        N, D = simple(load, 9), best(load, 9)
        need(N <= capped * D, "over the cap ratio", load)
        W, m = rng.randint(1, 9), max(map(max, load))
        N1, D1 = simple(load[:1], W), best(load[:1], W)
        need(not D1 or N1 <= (2 - F(1, min(W, max(max(load[0]), 1)))) * D1, "one window")
        need(simple(load, W) * W <= W * best(load, W) + (W - 1) * 2 * min(best(load, W), m), "all windows")
    for W in range(2, 9):
        w = [W] + [W - 1] * W                     # W - 1 layers of W + 1, one layer of 1
        need(F(simple([w], W), best([w], W)) == 2 - F(1, W), "one window sharp", W)
    # the exact cap: 1 + max floor(2 d 8/9)/d over d <= 8
    need(1 + max(F(2 * d * 8 // 9, d) for d in range(1, 9)) == capped, "cap formula")
    need(1 + max(F(2 * d * 8 // 9, d) for d in range(1, 200)) == free, "free formula")
    return 30000


mutant("batches", "cap ratio 5/2", (F(5, 2), F(25, 9), F(41, 25)))
mutant("batches", "no cap needed", (F(25, 9), F(25, 9), F(41, 25)))
mutant("batches", "byte case 15/8", (F(11, 4), F(25, 9), F(15, 8)))


# ---------------------------------------------------------------- windows

def clog(n):
    return (n - 1).bit_length()


def second_code(m, p, C, alone):
    """Bits a place for windows of m: a mark a line, a mark a cell by its count, then which places."""
    f0 = (1 - p) ** (m * (C if alone else 1))
    pay = sum(comb(m, w) * p ** w * (1 - p) ** (m - w) * (clog(m) + clog(comb(m, w))) for w in range(1, m + 1))
    return (F(1, C) + 1 - f0 + pay) / m


@check(({4: 893718, 8: 982012, 16: 958426, 32: 891707},
        {2: 790498, 4: 764624, 8: 778016, 16: 768370, 32: 717268, 64: 674241}))
def window_costs(claim):
    together, apart = claim
    for m, f in together.items():
        c = second_code(m, F(6, 25), 20, False)
        need(c.numerator * 10 ** 6 // c.denominator == f, "in step", m)
    for m, f in apart.items():
        c = second_code(m, F(3, 20), 20, True)
        need(c.numerator * 10 ** 6 // c.denominator == f, "apart", m)
    return len(together) + len(apart)


mutant("window_costs", "982013 at eight places", ({4: 893718, 8: 982013}, {}))
mutant("window_costs", "one dip only", ({}, {4: 764624, 8: 764624}))


@check((lambda A, B, m: A > 2 * m * m * B, lambda p, b, m: (1 - p) * (1 - p * (1 - b)) ** (m - 1)))
def window_rules(claim):
    """The doubling rule, the chance of silence summed over all rows, and the single dip."""
    doubling, silence = claim
    n = 0
    for A in range(0, 60):
        for B in range(1, 8):
            for m in range(1, 6):
                need((F(A, 2 * m) + 2 * m * B < F(A, m) + m * B) == doubling(A, B, m), "doubling", A, B, m)
                n += 1
    for p in (F(1, 5), F(2, 7)):
        for b in (F(0), F(1, 3), F(3, 4)):
            step = lambda x, y: b * (x == y) + (1 - b) * (p if y else 1 - p)
            for m in range(1, 7):
                # sum over the state before the window as well
                tot = F(0)
                for before in (0, 1):
                    pr = p if before else 1 - p
                    for _ in range(m):
                        pr *= step(before, 0)
                        before = 0
                    tot += pr
                need(tot == silence(p, b, m), "silence", p, b, m)
                n += 1
    for lines in (1, 2, 5, 20):
        for p in (F(1, 40), F(1, 12), F(1, 5), F(2, 5)):
            for b in (F(0), F(1, 3), F(3, 4), F(9, 10)):
                # the two-level code when whole lines are never empty
                cost = [(1 + F(1, lines)) / m + 1 - (1 - p) * (1 - p * (1 - b)) ** (m - 1) for m in range(1, 60)]
                up = [i for i in range(len(cost) - 1) if cost[i + 1] > cost[i]]
                need(not up or up == list(range(up[0], up[-1] + 1)), "two dips", lines, p, b)
                n += 1
    return n


mutant("window_rules", "A/B > m^2", (lambda A, B, m: A > m * m * B, CHECKS["window_rules"][1][1]))
mutant("window_rules", "silence without clumps", (CHECKS["window_rules"][1][0], lambda p, b, m: (1 - p) ** m))


# ---------------------------------------------------------------- unequal letters

@check((lambda k, u: u ** (k + 1) <= 4 and u != 2, F(1475, 10000)))
def unequal_letters(claim):
    """Trees of words, the gap of equal use, the price rule and the two guesses."""
    below, loss = claim
    n = 0
    for k in range(1, 8):
        for d in range(1, 25):
            for a in range(d + 1, 4 * d):
                u = F(a, d)
                if below(k, u):
                    need(u ** k - u ** (k - 1) - 1 < 0, "root", k, u)
                    n += 1
    for a, c in ((1, 1), (1, 2), (1, 3), (2, 3)):
        # all trees by cost limit, as sets of possible leaf counts
        memo = {}

        def sizes(b):
            if b not in memo:
                s = {1}
                if a <= b and c <= b:
                    s |= {x + y for x in sizes(b - a) for y in sizes(b - c)}
                memo[b] = s
            return memo[b]
        most = [1]
        for b in range(1, 15):
            most.append(max(1, (most[b - a] if b >= a else 0) + (most[b - c] if b >= c else 0)) if b >= max(a, c) else 1)
            need(max(sizes(b)) == most[b], "tree", a, c, b)
            n += 1
    words = [w for l in range(0, 4) for w in itertools.product(range(3), repeat=l)]
    free = [len(u) + len(v) for u in words for v in words if u[:len(v)] != v and v[:len(u)] != u]
    need(min(free) == 2, "price rule")
    p = (F(55, 100), F(45, 100))
    need((p[0] + p[1]) - (p[0] + p[0] ** 2) == loss, "two guesses")
    return n


mutant("unequal_letters", "bound 5 for 4", (lambda k, u: u ** (k + 1) <= 5 and u != 2, F(1475, 10000)))
mutant("unequal_letters", "loss 0.1375", (lambda k, u: u ** (k + 1) <= 4 and u != 2, F(1375, 10000)))


# ---------------------------------------------------------------- copying

@check((6, 4, lambda n: n))
def copying(claim):
    """Six signs for each of 64 words, the shifted key, and the memory a summary needs."""
    match, other, bits = claim
    codes = list(itertools.product((1, -1), repeat=6))
    scores = {sum(a * b for a, b in zip(u, v)) for u in codes for v in codes if u != v}
    need({sum(a * a for a in u) for u in codes} == {match} and max(scores) == other, "codes")
    rng = random.Random(6)
    for _ in range(300):
        text = rng.sample(range(64), 12)
        i = rng.randrange(11)
        now = text[i]                               # the present word was last seen at place i
        keys = [((0,) * 6 if t == 0 else codes[text[t - 1]]) + codes[text[t]] for t in range(12)]
        ask = codes[now] + (0,) * 6
        s = [sum(a * b for a, b in zip(ask, k)) for k in keys]
        need(s.index(max(s)) == i + 1 and s.count(max(s)) == 1, "wrong place")
        # integer form of 2 beta > ln(N - 1 + V): with x = N + V the match outweighs the rest
        N, V, x = 12, 5, 17
        need(x > (N - 1) + V, "outweighs")
    for n in range(1, 7):
        texts = 2 ** n
        need(2 ** bits(n) >= texts and 2 ** (bits(n) - 1) < texts, "summary", n)
    for f in itertools.product(range(3), repeat=3):
        need(sum(f[w] for w in (0, 1, 2)) == sum(f[w] for w in (0, 2, 1)), "order")
    return 300


mutant("copying", "near misses score 5", (6, 5, lambda n: n))
mutant("copying", "one bit less", (6, 4, lambda n: n - 1))


# ---------------------------------------------------------------- archive numbers

@check({"russell": 550881, "hooke": 177382, "bits": 5931, "entropy": 57193, "mean": 968981, "saved": 2015})
def picture_and_clock(claim):
    def width(n, scale):
        # phi^-n for even n is (L - sqrt(L^2 - 4))/2
        L = lucas_v(1, n)
        s = 10 ** 60
        return round(F(86400 * scale) * F(L * s - isqrt((L * L - 4) * s * s), 2 * s))
    need(width(44, 10 ** 10) == claim["russell"], "russell")
    need(width(32, 10 ** 7) == claim["hooke"], "hooke")
    K, N = 1038, 20640
    C = comb(N, K)
    need(2 ** (claim["bits"] - 1) < C <= 2 ** claim["bits"], "bits")
    p = F(K, N)
    # N h(p) / K = log2(1/p) + (1-p)/p log2(1/(1-p))
    e = (F(log2_floor(N, K, 12), 10 ** 12) + (1 - p) / p * F(log2_floor(N, N - K, 12), 10 ** 12))
    need(int(e * 10 ** 4) == claim["entropy"], "entropy", float(e))
    hit = lambda j: 1 - F(comb(N - j, K), C)
    mean = 129 + 2580 * hit(160) + 20640 * hit(8)
    need(int(mean * 100) == claim["mean"], "mean")
    need(int((mean - 7737) / mean * 10000) == claim["saved"], "saved")
    return 6


mutant("picture_and_clock", "5,930 bits", {**CHECKS["picture_and_clock"][1], "bits": 5930})
mutant("picture_and_clock", "sampled mean 9687.36", {**CHECKS["picture_and_clock"][1], "mean": 968736})


@check({"wool": "1011100", "stamp": "2026-12-19 05:53:25.644434", "miss": 1, "pairs": (45, 7, 26, 58),
        "themes": F(125340995, 885522432)})
def small_codes(claim):
    wool = "".join(str(len(w) % 2) for w in "I hear her through the winter wool".split())
    need(wool == claim["wool"], wool)
    stamp = datetime.datetime(1970, 1, 1) + datetime.timedelta(microseconds=1797659605644434)
    need(str(stamp) == claim["stamp"], stamp)
    need(sum(a != b for a, b in zip("衣春梳秋雪成將春", "穿春梳秋雪成將春")) == claim["miss"], "diagonal")
    need(sum(claim["pairs"]) == comb(17, 2) and claim["pairs"][0] + claim["pairs"][2] == 71, "pairs")
    for s in range(1, 30):
        c = F(comb(2 * s, s), 4 ** s) ** 93 * F(1, 2 ** (4 * s))
        need(c <= F(1, 2 ** 97) and (c == F(1, 2 ** 97)) == (s == 1), "one or two")
    a = [419, 300, 250, 179, 164, 154, 94, 32, 27, 20, 20, 16, 14, 0, 0]
    b = [300169, 115076, 135613, 94324, 116558, 93969, 36697, 21028, 5491, 23551, 6136, 10563, 18311, 63174, 7916]
    need((sum(a), sum(b)) == (1689, 2 ** 20), "totals")
    need(sum(abs(F(x, 1689) - F(y, 2 ** 20)) for x, y in zip(a, b)) / 2 == claim["themes"], "themes")
    return 35


mutant("small_codes", "announced copy is right", {**CHECKS["small_codes"][1], "miss": 0})
mutant("small_codes", "18 December", {**CHECKS["small_codes"][1], "stamp": "2026-12-18 05:53:25.644434"})


def main():
    bad, lines = 0, []

    def say(s):
        lines.append(s)
        print(s, flush=True)
    for name, (fn, claim) in CHECKS.items():
        try:
            say("PASS %-18s %s" % (name, fn(claim)))
        except Refuted as why:
            bad += 1
            say("FAIL %-18s %s" % (name, str(why)[:160]))
    if "--quick" not in sys.argv[1:]:
        for name, label, claim in MUTANTS:
            try:
                CHECKS[name][0](claim)
            except Refuted:
                say("REFUTED %-15s %s" % (name, label))
            else:
                bad += 1
                say("SURVIVED %-14s %s" % (name, label))
        for name in CHECKS:
            if not any(m[0] == name for m in MUTANTS):
                bad += 1
                say("NO MUTANT %s" % name)
    say("%d checks, %d damaged claims, %d problems" % (len(CHECKS), len(MUTANTS), bad))
    print("output sha256 " + hashlib.sha256("\n".join(lines).encode()).hexdigest())
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
