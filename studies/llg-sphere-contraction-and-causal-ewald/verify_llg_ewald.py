#!/usr/bin/env python3
"""Exact oracle for the llg-sphere-contraction-and-causal-ewald study.

Standard library only; integers and fractions.Fraction throughout, no floating point, no bare
`assert`. Identities are checked exactly over Q (or Q(i)). Exponential-sum errors are rigorous
enclosures in 256-bit fixed point, printed only to digits on which both ends agree.

    python3 -I -B verify_llg_ewald.py
    python3 -I -O -B verify_llg_ewald.py
    python3 -I -B -W error verify_llg_ewald.py
"""
import json
import os
import random
import sys
from fractions import Fraction as Q
from math import isqrt

HERE = os.path.dirname(os.path.abspath(__file__))
COUNT = {"checks": 0, "controls": 0}


class OracleFailure(Exception):
    pass


def require(cond, msg):
    if not cond:
        raise OracleFailure(msg)
    COUNT["checks"] += 1


def control(broken_holds, msg):
    """A deliberately wrong statement must be rejected."""
    if broken_holds:
        raise OracleFailure("negative control not detected: " + msg)
    COUNT["controls"] += 1


# ---------------------------------------------------------------- vectors over Q

def dot(a, b):
    return sum((x * y for x, y in zip(a, b)), Q(0))


def cross(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def scale(c, a):
    return tuple(c * x for x in a)


def rodrigues(om, s, coeff=2):
    u = cross(om, s)
    return add(s, scale(Q(coeff) / (1 + dot(om, om)), add(u, cross(om, u))))


def llg(g, a, s, field):
    c = cross(s, field)
    return sub(scale(-g, c), scale(a, cross(s, c)))


def llg_step(h, g, a, field, s):
    return rodrigues(scale(h / 2, add(scale(g, field), scale(a, cross(s, field)))), s)


def solve(mat, rhs):
    n = len(rhs)
    m = [list(r) + [v] for r, v in zip(mat, rhs)]
    for k in range(n):
        p = next(i for i in range(k, n) if m[i][k] != 0)
        m[k], m[p] = m[p], m[k]
        m[k] = [v / m[k][k] for v in m[k]]
        for i in range(n):
            if i != k and m[i][k] != 0:
                t = m[i][k]
                m[i] = [x - t * y for x, y in zip(m[i], m[k])]
    return tuple(r[n] for r in m)


def cayley_apply(mat, h, s):
    """Solve (I - h/2 A) y = (I + h/2 A) s."""
    n = len(s)
    lhs = [[Q(int(i == j)) - h / 2 * mat[i][j] for j in range(n)] for i in range(n)]
    rhs = [s[i] + h / 2 * dot(mat[i], s) for i in range(n)]
    return solve(lhs, rhs)


def rq(rng, bound=9, den=7):
    return Q(rng.randint(-bound, bound), rng.randint(1, den))


def sphere_point(p, q):
    """Rational point of S^2 by stereographic projection."""
    d = 1 + p * p + q * q
    return (2 * p / d, 2 * q / d, (p * p + q * q - 1) / d)


# ---------------------------------------------------------------- printing

def sci(lo, hi, digits=10):
    """Scientific notation of a positive number known to lie in [lo, hi]; truncated digits."""
    def fmt(x):
        if x == 0:
            return "0"
        e = 0
        while x >= 10:
            x /= 10
            e += 1
        while x < 1:
            x *= 10
            e -= 1
        m = str(int(x * 10 ** (digits - 1)))
        return "%s.%se%+03d" % (m[0], m[1:], e)
    a, b = fmt(Q(lo)), fmt(Q(hi))
    require(a == b, "enclosure too wide to print")
    return a


def sq(x, digits=5):
    return sci(x, x, digits)


# ---------------------------------------------------------------- family 1

def family1():
    print("== Family 1: sphere invariance, energy, contraction (exact over Q)")
    rng = random.Random(20261224)
    for _ in range(200):
        s, field, om = (tuple(rq(rng) for _ in range(3)) for _ in range(3))
        g, a, h = rq(rng), rq(rng), rq(rng)
        f = llg(g, a, s, field)
        c = cross(s, field)
        require(dot(s, f) == 0, "orthogonality")
        require(dot(scale(-1, field), f) == -a * dot(c, c), "energy identity")
        y = rodrigues(om, s)
        require(dot(y, y) == dot(s, s), "rodrigues norm")
        mat = [[Q(0), -om[2], om[1]], [om[2], Q(0), -om[0]], [-om[1], om[0], Q(0)]]
        require(cayley_apply(mat, Q(2), s) == y, "rodrigues equals cayley")
        z = llg_step(h, g, a, field, s)
        require(dot(z, z) == dot(s, s), "llg step norm")
        if any(cross(om, s)):
            bad = rodrigues(om, s, coeff=1)
            control(dot(bad, bad) == dot(s, s), "rodrigues with coefficient 1")
        if any(f) and h != 0:
            e = add(s, scale(h, f))
            require(dot(e, e) - dot(s, s) == h * h * dot(f, f), "euler defect")
            control(dot(e, e) == dot(s, s), "explicit Euler preserves the sphere")
    print("orthogonality, energy, Rodrigues = Cayley, step norm : 200 random rational cases, 0 defects")
    for n in range(2, 8):
        for _ in range(6):
            mat = [[Q(0)] * n for _ in range(n)]
            for i in range(n):
                for j in range(i):
                    mat[i][j] = rq(rng)
                    mat[j][i] = -mat[i][j]
            s = tuple(rq(rng) for _ in range(n))
            y = cayley_apply(mat, rq(rng), s)
            require(dot(y, y) == dot(s, s), "n-dim cayley")
    print("Cayley transform of random skew matrices, n = 2..7   : 36 cases, ||C(A)s||^2 = ||s||^2")

    pole = (Q(2, 3), Q(2, 3), Q(1, 3))
    require(dot(pole, pole) == 1, "unit pole")
    for _ in range(120):
        s = sphere_point(rq(rng), rq(rng))
        g, al, eta = rq(rng), Q(rng.randint(1, 9), rng.randint(1, 7)), Q(rng.randint(1, 9), 4)
        h = Q(rng.randint(1, 63), 32) / (al * eta)
        a, b, z = h * g * eta / 2, h * al * eta / 2, dot(s, pole)
        y = llg_step(h, g, al, scale(eta, pole), s)
        rho = 1 - 2 * b * (1 + z) * (1 - b * z) / (1 + a * a + b * b * (1 - z * z))
        d0, d1 = sub(s, pole), sub(y, pole)
        require(dot(d1, d1) == rho * dot(d0, d0), "nonlinear contraction identity")
        require(dot(y, pole) >= z, "discrete Lyapunov")
        for z0 in (Q(-1, 2), Q(0), Q(1, 2)):
            if z >= z0:
                cap = 1 - 2 * b * (1 - b) * (1 + z0) / (1 + a * a + b * b)
                require(0 <= rho <= cap < 1, "cap factor")
        q2 = ((1 - h * al * eta) ** 2 + a * a) / (1 + a * a)
        require(1 - 4 * b * (1 - b) / (1 + a * a) == q2 < 1, "rho(1) = q^2 < 1")
    print("||s'-n||^2 = rho(z) ||s-n||^2                        : 120 cases on S^2(Q), exact")
    for num, inside in ((63, True), (64, False), (65, False)):
        x = Q(num, 32)
        require(((1 - x) ** 2 + 1) / 2 < 1 if inside else ((1 - x) ** 2 + 1) / 2 >= 1, "window edge")
    require(llg_step(Q(1), Q(3), Q(1), pole, scale(-1, pole)) == scale(-1, pole), "antipode fixed")
    require(llg_step(Q(1), Q(3), Q(1), pole, scale(Q(5, 4), pole)) == scale(Q(5, 4), pole),
            "radial direction neutral")
    print("window 0 < h alpha |H| < 2 is sharp; -n and every c n are fixed points (obstructions 1, 2)")
    print("step factor q^2 = ((1-x)^2+(x g)^2/4)/(1+(x g)^2/4), x = h alpha |H|, g = gamma/alpha:")
    for g in (Q(0), Q(1), Q(4), Q(10)):
        row = []
        for x in (Q(1, 4), Q(1, 2), Q(1), Q(3, 2)):
            q2 = ((1 - x) ** 2 + (x * g / 2) ** 2) / (1 + (x * g / 2) ** 2)
            eu = (1 - x) ** 2 + (x * g) ** 2
            row.append("x=%s: %s (Euler %s)" % (x, q2, eu))
        print("   g=%-3s %s" % (g, "; ".join(row)))


# ---------------------------------------------------------------- family 2

ONE = 1 << 15


def round_q115(x):
    """Nearest multiple of 2^-15 (ties up, as Mathlib's `round`), saturated to [-1, 1-2^-15]."""
    r = (2 * x * ONE + 1).__floor__() // 2
    return Q(max(-ONE, min(ONE - 1, r)), ONE)


def trunc_q115(x):
    """Truncation toward zero."""
    m = (abs(x) * ONE).__floor__()
    return Q(m if x >= 0 else -m, ONE)


def family2():
    print("\n== Family 2: rounding stability (exact over Q)")
    rng = random.Random(1215)
    delta = Q(1, ONE)
    require(abs(round_q115(Q(1)) - 1) == delta, "saturation at 1")
    for _ in range(2000):
        x = Q(rng.randint(-10 ** 6, 10 ** 6), 10 ** 6)
        require(abs(round_q115(x) - x) <= delta, "Q1.15 error")
    print("Q1.15 rounding error on [-1,1] <= 2^-15, attained at x = 1 (saturation)")
    print("contracting affine maps of [-1,1]^3 in the sup metric, 160 iterates:")
    for q in (Q(1, 2), Q(7, 8), Q(31, 32), Q(127, 128)):
        mat = [[q / 2, q / 4, -q / 4], [-q / 4, q / 2, q / 4], [q / 4, -q / 4, q / 2]]
        off = [(1 - q) * Q(k, 7) for k in (3, -5, 2)]
        x = y = (Q(9, 10), Q(-4, 5), Q(1, 3))
        worst = Q(0)
        for k in range(1, 161):
            x = tuple(dot(r, x) + o for r, o in zip(mat, off))
            y = tuple(round_q115(dot(r, y) + o) for r, o in zip(mat, off))
            err = max(abs(u - v) for u, v in zip(x, y))
            require(err <= delta * (1 - q ** k) / (1 - q), "finite-depth bound")
            worst = max(worst, err)
        require(worst > 0, "rounding error is not zero")
        print("   q=%-8s worst error %s   bound 2^-15/(1-q) = %s" % (
            q, sq(worst), sq(delta / (1 - q))))
    for q in (Q(1, 2), Q(9, 10), Q(11, 10), Q(3, 2), Q(2)):
        x = y = Q(0)
        for k in range(1, 61):
            x, y = q * x, q * y + delta
            require(y - x == delta * (q ** k - 1) / (q - 1), "witness equality")
        print("   witness q=%-6s d_60 = delta (q^60-1)/(q-1) = %s" % (q, sq(y - x)))
    control(abs(delta * (Q(3, 2) ** 60 - 1) / Q(1, 2)) <= delta / Q(1, 2), "uniform bound for q > 1")
    q, eps = Q(3, 2), Q(1, 100)
    x, y = Q(0), eps
    for k in range(1, 41):
        x, y = q * x, q * y - delta
        require(y - x >= q ** k * (eps - delta / (q - 1)) + delta / (q - 1) - 2 * q ** k * delta
                / (q - 1), "escape sanity")
        require(y - x == q ** k * (eps - delta / (q - 1)) + delta / (q - 1), "escape is attained")
    print("   escape bound attained by the adversarial perturbation F~ = qx - delta (40 steps)")
    q, x, y = Q(4, 5), Q(1, 3), Q(1, 3)
    for _ in range(7):
        x, y = q * x + 1, q * y + 1
    y += eps
    for k in range(1, 31):
        x, y = q * x + 1, q * y + 1
        require((y - x) / eps == q ** k, "kick residual")
    print("   kick recovery: residual fraction = q^dk exactly for the affine map q = 4/5")
    llg_orbits()


def normalize(v, bits=80):
    """Unit vector up to 2^-bits, by integer square root."""
    n2 = dot(v, v)
    r = Q(isqrt((n2.numerator << (2 * bits + 8)) // n2.denominator), 1 << (bits + 4))
    return tuple(Q((x / r * (1 << bits)).__floor__(), 1 << bits) for x in v)


def llg_orbits():
    """Fixed-point LLG orbits: truncation with and without renormalisation."""
    pole = (Q(2, 3), Q(2, 3), Q(1, 3))
    h, g, al = Q(1, 2), Q(1), Q(1)
    start = sphere_point(Q(3, 2), Q(-1, 4))
    print("LLG-Cayley orbit, |H| = 1, h alpha = 1/2, gamma = alpha; defect = 1 - ||s||^2, dist to n:")
    a, b = h * g / 2, h * al / 2
    z0 = dot(start, pole)
    cap = 1 - 2 * b * (1 - b) * (1 + z0) / (1 + a * a + b * b)
    r2 = 2 * (1 - z0)

    def upper_sqrt(x):
        return Q(isqrt((x.numerator << 80) // x.denominator) + 1, 1 << 40)

    qc, rad = upper_sqrt(cap), upper_sqrt(r2)
    dl = 2 * upper_sqrt(Q(3)) * Q(1, ONE)
    require(qc < 1 and dl <= (1 - qc) * (rad - Q(1, 1 << 40)), "hypotheses of q115_llg_uniform")
    floor_bound = dl / (1 - qc)
    for name, rnd, renorm in (("truncate, no renormalisation", trunc_q115, False),
                              ("nearest,  no renormalisation", round_q115, False),
                              ("nearest  + renormalisation", round_q115, True)):
        s, out = start, []
        for k in range(1, 4097):
            s = tuple(rnd(x) for x in llg_step(h, g, al, pole, s))
            if renorm:
                s = normalize(s)
                d = sub(s, pole)
                if k in (1, 16, 64, 256, 1024, 4096):
                    # Slack 2^-60 covers the 2^-80 normalisation of this simulation.
                    bound = qc ** k * rad + floor_bound + Q(1, 1 << 60)
                    require(dot(d, d) <= bound * bound, "uniform LLG bound")
            if k in (64, 1024, 4096):
                d = sub(s, pole)
                defect = abs(1 - dot(s, s))
                out.append("K=%d: %s, %s" % (
                    k, sq(defect, 3) if defect > Q(1, 1 << 60) else "<2^-60",
                    sq(upper_sqrt(dot(d, d)), 3)))
        print("   %-29s %s" % (name, " | ".join(out)))
    print("   theorem floor 2 sqrt(3) 2^-15/(1-q) = %s with q = qCap < %s" % (
        sq(floor_bound, 3), sq(qc, 4)))
    print("same step, field axis cycling through 3 rational poles (state never settles); 1 - ||s||^2:")
    poles = (pole, (Q(-2, 7), Q(3, 7), Q(6, 7)), (Q(4, 9), Q(-4, 9), Q(7, 9)))
    require(all(dot(v, v) == 1 for v in poles), "unit poles")
    seen = {}
    for name, rnd in (("truncate", trunc_q115), ("nearest", round_q115)):
        s, out = start, []
        for k in range(1, 4097):
            s = tuple(rnd(x) for x in llg_step(h, g, al, poles[k % 3], s))
            if k in (64, 512, 4096):
                defect = 1 - dot(s, s)
                seen[name, k] = defect
                out.append("K=%d: %s%s" % (k, "-" if defect < 0 else "", sq(abs(defect), 3)))
        print("   %-9s no renormalisation  %s" % (name, " | ".join(out)))
    require(seen["truncate", 4096] > 6 * seen["truncate", 512] > 36 * seen["truncate", 64] > 0,
            "truncation drift grows about linearly in depth")


# ---------------------------------------------------------------- family 3

def cmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def cadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


def family3_algebra():
    print("\n== Family 3: exponential-sum semigroup (exact over Q and Q(i))")
    rng = random.Random(331)
    lam = [(Q(9, 10), Q(0)), (Q(3, 5), Q(4, 5)), (Q(3, 5), Q(-4, 5)), (Q(0), Q(0)), (Q(-1), Q(0)),
           (Q(1, 2), Q(1, 3))]
    c = [(rq(rng), rq(rng)) for _ in lam]
    u = [(rq(rng), Q(0)) for _ in range(40)]
    powers = []
    for v in lam:
        row = [(Q(1), Q(0))]
        for _ in range(40):
            row.append(cmul(row[-1], v))
        powers.append(row)
    state = [(Q(0), Q(0)) for _ in lam]
    wcore = 5
    core = [None] + [(rq(rng), Q(0)) for _ in range(wcore)]
    for t in range(41):
        lhs = (Q(0), Q(0))
        for cm, sm in zip(c, state):
            lhs = cadd(lhs, cmul(cm, sm))
        rhs = full = (Q(0), Q(0))
        for j in range(1, t + 1):
            k = (Q(0), Q(0))
            for cm, row in zip(c, powers):
                k = cadd(k, cmul(cm, row[j - 1]))
            rhs = cadd(rhs, cmul(k, u[t - j]))
            full = cadd(full, cmul(cadd(k, core[j]) if j <= wcore else k, u[t - j]))
        require(lhs == rhs, "recurrence equals convolution")
        fir = lhs
        for j in range(1, min(t, wcore) + 1):
            fir = cadd(fir, cmul(core[j], u[t - j]))
        require(fir == full, "hybrid equals convolution")
        if t < 40:
            state = [cadd(cmul(v, sm), u[t]) for v, sm in zip(lam, state)]
    print("recurrence = convolution, and FIR + recurrence = hybrid, for t = 0..40, six modes")
    print("   (lambda in {9/10, (3+4i)/5, (3-4i)/5, 0, -1, 1/2+i/3}, unimodular and zero included)")
    for m in (4, 8, 12):
        p = [Q(1)]
        for k in range(m):
            p.append(p[-1] * -Q((m - k) * (m + k + 1), (k + 1) ** 2))
        mom = [sum((pk / (i + k + 1) for k, pk in enumerate(p)), Q(0)) for i in range(m + 1)]
        require(all(v == 0 for v in mom[:m]), "Prony annihilator")
        control(mom[m] == 0, "annihilation one order too far")
    print("Prony on 1/j, j <= 2M: annihilator is the shifted Legendre polynomial (M = 4, 8, 12), so the")
    print("   exact Prony interpolant is the M-point Gauss-Legendre rule for int_0^1 lambda^(j-1)")


P = 256


class Fit:
    """Rigorous enclosure of f(j) - sum c lambda^(j-1) for 1 <= j <= N, in units of 2^-P."""

    def __init__(self, c, lam, bits, beta, n):
        require(all(0 < v < (1 << bits) for v in lam), "0 < lambda < 1")
        self.n, m = n, len(c)
        self.err, self.slack = [None] * (n + 1), [None] * (n + 1)
        v = [x << (P - bits) for x in c]
        for j in range(1, n + 1):
            f = (1 << P) // j if beta == "1" else isqrt((1 << (2 * P)) // j)
            self.err[j] = f - sum(v)
            self.slack[j] = m * j + 1
            v = [(x * y) >> bits for x, y in zip(v, lam)]

    def norms(self, first):
        """((linf lo, hi), (l1 lo, hi), argmax, sign runs, min over runs of run maxima)."""
        top = arg = tot = wid = 0
        runs, last = [], None
        for j in range(first, self.n + 1):
            a, s = abs(self.err[j]), self.slack[j]
            require(a > s, "sign of the error is certified")
            tot += a
            wid += s
            if a > top:
                top, arg = a, j
            sign = self.err[j] > 0
            if sign != last:
                runs.append(a)
                last = sign
            else:
                runs[-1] = max(runs[-1], a)
        w = self.slack[self.n]
        unit = 1 << P
        return ((Q(top - w, unit), Q(top + w, unit)), (Q(tot - wid, unit), Q(tot + wid, unit)),
                arg, len(runs), Q(min(runs) - w, unit))


def truncation(beta, n):
    """tail[W] = enclosure numerator of sum_{W < j <= N} j^-beta, plus its width in ulps."""
    tail = [0] * (n + 2)
    for j in range(n, 0, -1):
        f = (1 << P) // j if beta == "1" else isqrt((1 << (2 * P)) // j)
        tail[j - 1] = tail[j] + f
    return tail


def family3_fits():
    with open(os.path.join(HERE, "expsum_fits.json"), encoding="utf-8") as fh:
        data = json.load(fh)
    n, bits = data["horizon"], data["denominator_log2"]
    unit = 1 << P
    tails = {b: truncation(b, n) for b in ("1", "1/2")}
    print("\nexponential-sum fits of j^-beta on W < j <= %d; certified errors (truncated digits)" % n)
    print("%-15s %-4s %-3s %-3s %-4s %-14s %-14s %-6s %-6s %s" % (
        "construction", "beta", "W", "M", "wt", "l-infinity", "l1", "argmax", "runs",
        "window with same l1"))
    kept = {}
    for r in data["fits"]:
        c, lam = [int(x) for x in r["c_num"]], [int(x) for x in r["lambda_num"]]
        beta, w, m = r["beta"], r["W"], r["M"]
        require(len(c) == len(lam) == m, "mode count")
        fit = Fit(c, lam, bits, beta, n)
        linf, l1, arg, runs, low = fit.norms(w + 1)
        # Smallest window whose truncation l1 error is no worse than this fit.
        tail = tails[beta]
        need = next(k for k in range(n + 1) if Q(tail[k], unit) <= l1[0])
        kept[(r["construction"], beta, w, m, r["weight"])] = (linf, l1, fit, c, lam)
        print("%-15s %-4s %-3d %-3d %-4s %-14s %-14s %-6d %-6s %d" % (
            r["construction"], beta, w, m, r["weight"], sci(*linf), sci(*l1), arg,
            "%d/%d" % (runs, 2 * m + 1), need))
        if r["construction"] == "minimax":
            require(runs >= 2 * m + 1, "equioscillation count")
            if r["weight"] == "abs":
                require(low > linf[1] * (1 - Q(1, 10 ** 6)), "equioscillation level")
        # Independent exact evaluation at a few lags.
        for j in (1, 2, 17, 64):
            val = sum((Q(a, 1 << bits) * Q(b, 1 << bits) ** (j - 1) for a, b in zip(c, lam)), Q(0))
            approx = Q(fit.err[j], unit)
            if beta == "1":
                require(abs(Q(1, j) - val - approx) <= Q(fit.slack[j], unit), "exact cross-check")
            else:
                e_lo, e_hi = approx - Q(fit.slack[j], unit), approx + Q(fit.slack[j], unit)
                require((val + e_lo) ** 2 <= Q(1, j) <= (val + e_hi) ** 2, "exact cross-check")
    print("\nsliding-window truncation K(j) 1_{j<=W}: l-infinity = K(W+1), l1 = sum_{W<j<=%d} K(j)" % n)
    for beta in ("1", "1/2"):
        row = []
        for w in (4, 8, 12, 24, 44, 256, 1024, 2048):
            f = Q(1, w + 1)
            if beta == "1":
                li = sq(f, 4)
            elif isqrt(w + 1) ** 2 == w + 1:
                li = sq(Q(1, isqrt(w + 1)), 4)
            else:
                x = isqrt((1 << (2 * P)) // (w + 1))
                li = sci(Q(x, unit), Q(x + 1, unit), 4)
            t = tails[beta][w]
            row.append("W=%d: %s, %s" % (w, li, sci(Q(t, unit), Q(t + n, unit), 4)))
        print("   beta=%-4s %s" % (beta, " | ".join(row[:4])))
        print("             %s" % " | ".join(row[4:]))
    print("\nminimax fit against truncation at equal state (window W = M) and equal parameters (W = 2M):")
    for beta in ("1", "1/2"):
        for m in (4, 8, 12):
            linf, l1a = kept[("minimax", beta, 0, m, "abs")][:2]
            l1r = kept[("minimax", beta, 0, m, "rel")][1]
            l1 = min(l1a, l1r)
            t1, t2 = Q(tails[beta][m], unit), Q(tails[beta][2 * m], unit)
            require(l1[1] < t2, "fit beats truncation in l1")
            print("   beta=%-4s M=%-3d l1 fit %s | l1 window M %s, 2M %s | ratio(2M) %s" % (
                beta, m, sci(*l1, digits=4), sq(t1, 4), sq(t2, 4), sci(t2 / l1[1], t2 / l1[0], 3)))
    return kept, bits, n


def family3_transfer(kept, bits, n):
    print("\nerror transfer |(K*u)_t - (K'*u)_t| <= eps_1 B, exact over Q, beta = 1, M = 4, t = 48:")
    _, l1, fit, c, lam = kept[("minimax", "1", 0, 4, "abs")]
    t, bound = 48, Q(7, 3)
    cq, lq = [Q(x, 1 << bits) for x in c], [Q(x, 1 << bits) for x in lam]
    pw = [Q(1)] * 4
    err = [None]
    for j in range(1, t + 1):
        err.append(Q(1, j) - sum((a * p for a, p in zip(cq, pw)), Q(0)))
        pw = [p * v for p, v in zip(pw, lq)]
    eps_t = sum((abs(e) for e in err[1:]), Q(0))
    require(eps_t <= l1[1], "partial l1 below full l1")

    def gap(u):
        state = [Q(0)] * 4
        for i in range(t):
            state = [v * s + u[i] for v, s in zip(lq, state)]
        exact = sum((Q(1, j) * u[t - j] for j in range(1, t + 1)), Q(0))
        return exact - sum((a * s for a, s in zip(cq, state)), Q(0))

    rng = random.Random(48)
    for _ in range(20):
        u = [bound * Q(rng.randint(-100, 100), 100) for _ in range(t)]
        require(abs(gap(u)) <= eps_t * bound, "transfer bound")
    worst = [bound if err[t - i] >= 0 else -bound for i in range(t)]
    require(gap(worst) == eps_t * bound, "transfer bound attained")
    print("   20 random inputs below the bound; the sign-matched input attains it with equality")
    print("\nfixed-point cautions for the tail (M = 12, minimax, weight abs):")
    for beta in ("1", "1/2"):
        _, _, _, c, lam = kept[("minimax", beta, 0, 12, "abs")]
        one = 1 << bits
        slow = Q(one - max(lam), one)
        gain = sum((Q(x, one) / Q(one - y, one) for x, y in zip(c, lam)), Q(0))
        sh = bits - 15
        lam15 = [min(ONE - 1, (y + (1 << (sh - 1))) >> sh) << sh for y in lam]
        linf, l1 = Fit(c, lam15, bits, beta, n).norms_unsigned()
        print("   beta=%-4s 1-lambda_max = %s; state-rounding gain sum c/(1-lambda) = %s" % (
            beta, sq(slow, 4), sq(gain, 4)))
        print("             storing lambda itself in Q1.15 raises l-inf to %s and l1 to %s" % (
            sci(*linf, digits=4), sci(*l1, digits=4)))


def norms_unsigned(self):
    """Norms without the certified-sign requirement (used for degraded parameters)."""
    unit = 1 << P
    top = max(abs(v) for v in self.err[1:])
    tot, wid = sum(abs(v) for v in self.err[1:]), sum(self.slack[1:])
    w = self.slack[self.n]
    return (Q(top - w, unit), Q(top + w, unit)), (Q(tot - wid, unit), Q(tot + wid, unit))


Fit.norms_unsigned = norms_unsigned


def main():
    try:
        family1()
        family2()
        family3_algebra()
        family3_transfer(*family3_fits())
    except OracleFailure as exc:
        print("FAIL: %s" % exc)
        return 1
    print("\nPASS: %d exact checks, %d negative controls rejected" % (
        COUNT["checks"], COUNT["controls"]))
    return 0


if __name__ == "__main__":
    sys.exit(main())
