#!/usr/bin/env python3
"""Generate expsum_fits.json: positive exponential-sum fits of j^(-beta) on W < j <= 4096.

Standard library only. This script is NOT trusted: it proposes dyadic parameters (c_m, lambda_m),
and verify_llg_ewald.py measures their error exactly. Two constructions are produced.

  minimax         discrete Remez exchange (Newton on an equioscillation system) for the
                  weighted error w(j) * (j^-beta - sum_m c_m lambda_m^(j-1)),
                  w = 1 ("abs", targets l-infinity) or w = j^beta ("rel", targets l1).
  gauss_legendre  M-point Gauss-Legendre rule in s = log x applied to
                  j^-beta = 1/Gamma(beta) * int_0^oo x^(beta-1) e^(-j x) dx,
                  on the best range [2^-a/N, 2^b] of a small grid.

Usage: python3 -I -B fit_expsum.py [--check]     (--check compares with the committed file)
"""
import json
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from decimal import Decimal as D, getcontext

PREC = 50
getcontext().prec = PREC
N = 4096
BITS = 64
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "expsum_fits.json")
PI = D("3.14159265358979323846264338327950288419716939937510582097")
MODES = (4, 8, 12)
KERNELS = ("1", "1/2")
SPLIT = 32


def kernel(beta):
    if beta == "1":
        return [None] + [1 / D(j) for j in range(1, N + 1)]
    return [None] + [1 / D(j).sqrt() for j in range(1, N + 1)]


def solve(a, b):
    """Gaussian elimination with partial pivoting."""
    n = len(b)
    m = [row[:] + [v] for row, v in zip(a, b)]
    for k in range(n):
        p = max(range(k, n), key=lambda i: abs(m[i][k]))
        if m[p][k] == 0:
            raise ArithmeticError("singular system")
        m[k], m[p] = m[p], m[k]
        inv = 1 / m[k][k]
        for i in range(k + 1, n):
            t = m[i][k] * inv
            if t:
                rk, ri = m[k], m[i]
                for q in range(k, n + 1):
                    ri[q] -= t * rk[q]
    x = [D(0)] * n
    for k in range(n - 1, -1, -1):
        x[k] = (m[k][n] - sum((m[k][q] * x[q] for q in range(k + 1, n)), D(0))) / m[k][k]
    return x


def sums(cs, ls, w):
    """S(j) for every j in (W, N], by repeated multiplication."""
    tot = [D(0)] * (N + 1)
    for c, lam in zip(cs, ls):
        v = c * lam ** w
        for j in range(w + 1, N + 1):
            tot[j] += v
            v *= lam
    return tot


def model(cs, ls, pts, log_params):
    """Model value and its derivatives, in (log c, log x) or in (c, lambda), at given points."""
    out = []
    for j in pts:
        p = [lam ** (j - 2) if j > 1 else D(0) for lam in ls]
        q = [a * lam if j > 1 else D(1) for a, lam in zip(p, ls)]
        val = sum((c * v for c, v in zip(cs, q)), D(0))
        dl = [c * (j - 1) * a for c, a in zip(cs, p)]
        if log_params:
            out.append((val, [c * v for c, v in zip(cs, q)]
                        + [g * lam * lam.ln() for g, lam in zip(dl, ls)]))
        else:
            out.append((val, q + dl))
    return out


def equispaced(w, m, half):
    lo, hi = (D(1) / D(N)).ln(), (D(2) / D(w + 1)).ln()
    step = (hi - lo) / (m - 1)
    lx = [lo + step * i for i in range(m)]
    return [(b / 2 if half else b) + step.ln() for b in lx], lx


def least_squares(f, wt, w, m, lc, lx, tol):
    """Levenberg-Marquardt on a log-spaced sample, in (log c, log x) with lambda = e^-x."""
    n = 10 * m
    span = (D(N) / (w + 1)).ln()
    pts = sorted({min(N, max(w + 1, int((w + 1) * (span * i / (n - 1)).exp()))) for i in range(n)})
    mu, k = D("0.01"), 2 * m

    def unpack(lc, lx):
        return [a.exp() for a in lc], [(-(b.exp())).exp() for b in lx]

    for _ in range(300):
        rs = model(*unpack(lc, lx), pts, True)
        res = [wt[j] * (f[j] - s) for j, (s, _) in zip(pts, rs)]
        jac = [[wt[j] * g for g in gs] for j, (_, gs) in zip(pts, rs)]
        cost = sum((r * r for r in res), D(0))
        cols = list(zip(*jac))
        ata = [[D(0)] * k for _ in range(k)]
        for p in range(k):
            for q in range(p, k):
                ata[p][q] = ata[q][p] = sum(map(D.__mul__, cols[p], cols[q]), D(0))
        atb = [sum(map(D.__mul__, cols[p], res), D(0)) for p in range(k)]
        for _ in range(30):
            d = solve([[v * (1 + mu) if p == q else v for q, v in enumerate(row)]
                       for p, row in enumerate(ata)], atb)
            big = max(abs(v) for v in d)
            if big > 1:
                d = [v / big for v in d]
            nc, nx = [a + v for a, v in zip(lc, d)], [a + v for a, v in zip(lx, d[m:])]
            new = sum(((wt[j] * (f[j] - s)) ** 2
                       for j, (s, _) in zip(pts, model(*unpack(nc, nx), pts, True))), D(0))
            if new < cost:
                break
            mu *= 4
        else:
            break
        lc, lx, mu = nc, nx, max(mu / 5, D("1e-25"))
        if cost - new < cost * tol and big < D("0.05"):
            break
    return lc, lx


def reference(err, w, need):
    """Extremum of each sign run of the error, trimmed to `need` consecutive runs."""
    runs, cur = [], None
    for j in range(w + 1, N + 1):
        s = err[j] > 0
        if cur is None or s != cur[0]:
            cur = [s, j, j]
            runs.append(cur)
        else:
            cur[2] = j
            if abs(err[j]) > abs(err[cur[1]]):
                cur[1] = j
    pts, found = [r[1] for r in runs], len(runs)
    if found == need - 1 and runs[0][2] > w + 1:
        # The continuous extremum near the left end can fall between integers: split the run.
        pts[0] = max(range(w + 2, runs[0][2] + 1), key=lambda j: abs(err[j]))
        pts.insert(0, w + 1)
    while len(pts) > need:
        pts.pop(0 if abs(err[pts[0]]) < abs(err[pts[-1]]) else -1)
    return pts, found


def remez(f, wt, w, m, cs, ls, tol, limit=40):
    """Newton-Remez exchange in (c, lambda) with step halving; lambda may cross zero."""
    need = 2 * m + 1

    def state(cs, ls):
        tot = sums(cs, ls, w)
        err = [None] * (w + 1) + [wt[j] * (f[j] - tot[j]) for j in range(w + 1, N + 1)]
        pts, found = reference(err, w, need)
        return max(abs(v) for v in err[w + 1:]), err, pts, found

    def ratio(st):
        return st[0] / min(abs(st[1][j]) for j in st[2])

    cur = state(cs, ls)
    best = (cur[0], cs, ls, cur[3], ratio(cur))
    for _ in range(limit):
        _, err, pts, found = cur
        if len(pts) < need or found >= need and ratio(cur) < 1 + tol:
            break
        last = 1 if err[pts[-1]] > 0 else -1
        signs = [last * (-1) ** (len(pts) - 1 - k) for k in range(len(pts))]
        base = [wt[j] * (f[j] - v) for j, (v, _) in zip(pts, model(cs, ls, pts, False))]
        t, new = D(1), None
        for _ in range(8):
            # Newton-correct onto the partial target (1 - t) * current + t * equioscillating.
            nc, nl = cs, ls
            try:
                for _ in range(4):
                    rs = model(nc, nl, pts, False)
                    d = solve([[wt[j] * g for g in gs] + [t * sg]
                               for j, (_, gs), sg in zip(pts, rs, signs)],
                              [wt[j] * (f[j] - v) - (1 - t) * e
                               for j, (v, _), e in zip(pts, rs, base)])[:-1]
                    nc, nl = [a + v for a, v in zip(nc, d)], [a + v for a, v in zip(nl, d[m:])]
                    if max(abs(v) for v in nl) >= 1:
                        raise ArithmeticError("node left the unit disc")
                new = state(nc, nl)
            except ArithmeticError:
                t /= 2
                continue
            if len(new[2]) == need and (new[0] < cur[0] or ratio(new) < ratio(cur)):
                break
            t /= 2
        else:
            break
        cs, ls, cur = nc, nl, new
        if cur[3] >= best[3] and (cur[0] < best[0] or cur[3] > best[3]):
            best = (cur[0], cs, ls, cur[3], ratio(cur))
    return best


def resample(lc, lx, m, half):
    """Transfer the node profile log x(u), u = (i + 1/2)/M, and the density c/x^beta to M = m."""
    k = len(lx)
    dens = [c - (x / 2 if half else x) for c, x in zip(lc, lx)]

    def at(v, u):
        i = min(max(int(u), 0), k - 2)
        return v[i] + (u - i) * (v[i + 1] - v[i])

    grid = [(D(i) + D("0.5")) * k / m - D("0.5") for i in range(m)]
    nx = [at(lx, u) for u in grid]
    nc = [at(dens, u) + (D(k) / m).ln() + (x / 2 if half else x) for u, x in zip(grid, nx)]
    return nc, nx


def minimax(beta, w, m, weight):
    """Relative-error fit by continuation in M, then a homotopy w = j^(theta beta), 1 -> 0."""
    f, half = kernel(beta), beta != "1"
    wt = [None] + [1 / f[j] for j in range(1, N + 1)]
    lc, lx = equispaced(w, 4, half)
    trace, prev = [], None
    for k in range(4, m + 1):
        if k > 4:
            start = resample(lc, lx, k, half)
            if prev:
                # Second-order predictor: continue the drift of the profile from M-2 to M-1.
                two = resample(*prev, k, half)
                start = tuple([2 * a - b for a, b in zip(p, q)] for p, q in zip(start, two))
            prev = (lc, lx)
            lc, lx = start
        for tol in (None, D("1e-2"), D("1e-4"), D("1e-6")):
            if tol is not None:
                lc, lx = least_squares(f, wt, w, k, lc, lx, tol)
            cs, ls = [a.exp() for a in lc], [(-(b.exp())).exp() for b in lx]
            best = remez(f, wt, w, k, cs, ls, D("0.05"))
            if best[3] >= 2 * k + (w > 0) and best[4] < D("1.2"):
                break
        trace.append("%d:%d/%d:%.1e" % (k, best[3], 2 * k + 1, best[0]))
        if min(best[1]) > 0 and min(best[2]) > 0:
            order = sorted(range(k), key=lambda i: -best[2][i])
            lc = [best[1][i].ln() for i in order]
            lx = [(-(best[2][i].ln())).ln() for i in order]
    if os.environ.get("FIT_TRACE"):
        print(beta, w, m, weight, *trace, file=sys.stderr)
    final = D("1e-9")
    if weight == "rel":
        return remez(f, wt, w, m, best[1], best[2], final)
    # Adaptive steps in theta; Newton starts from a secant predictor in (log c, log x).
    logs = [None] + [v.ln() for v in wt[1:]]
    theta, step, older = D(1), D("0.125"), None
    here = [c.ln() for c in best[1]] + [(-(v.ln())).ln() for v in best[2]]
    while theta > 0:
        nxt = max(D(0), theta - step)
        guess = here
        if older:
            q = (nxt - theta) / (theta - older[0])
            guess = [a + q * (a - b) for a, b in zip(here, older[1])]
        wt = [None] + [(v * nxt).exp() for v in logs[1:]]
        trial = remez(f, wt, w, m, [v.exp() for v in guess[:m]],
                      [(-(v.exp())).exp() for v in guess[m:]], D("0.02"), 6)
        if trial[3] >= 2 * m and trial[4] < D("1.2") and min(trial[1]) > 0 and min(trial[2]) > 0:
            older = (theta, here)
            theta, best, step = nxt, trial, step * D("1.5")
            here = [c.ln() for c in best[1]] + [(-(v.ln())).ln() for v in best[2]]
        else:
            step /= 2
            if step < D("0.004"):
                break
    # If the path hits a kink of the integer reference set, finish with damped steps at theta = 0.
    return remez(f, [None] + [D(1)] * N, w, m, best[1], best[2], final)


def gauss_legendre(m):
    """Nodes and weights on [-1, 1] by Newton iteration on P_m."""
    out = []
    for i in range(1, m + 1):
        # Tricomi start; cos via its Taylor series keeps this portable.
        t = PI * (4 * i - 1) / (4 * m + 2)
        term, x, k = D(1), D(1), 0
        while abs(term) > D(10) ** -PREC:
            k += 2
            term = -term * t * t / (k * (k - 1))
            x += term
        for _ in range(60):
            p0, p1 = D(1), x
            for k in range(2, m + 1):
                p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
            dp = m * (x * p1 - p0) / (x * x - 1)
            dx = p1 / dp
            x -= dx
            if abs(dx) < D(10) ** (5 - PREC):
                break
        out.append((x, 2 / ((1 - x * x) * dp * dp)))
    return out


def log_quadrature(beta, m):
    """Gauss-Legendre in s = log x on [log(2^-a / N), log 2^b]; (a, b) scanned for least l-inf."""
    f, rule, best = kernel(beta), gauss_legendre(m), None
    gamma = D(1) if beta == "1" else PI.sqrt()
    for a in range(-4, 13):
        for b in range(-1, 6):
            lo, hi = (D(2) ** -a / N).ln(), (D(2) ** b).ln()
            cs, ls = [], []
            for t, wt in rule:
                x = ((lo + hi) / 2 + (hi - lo) / 2 * t).exp()
                lam = (-x).exp()  # e^(-j x) = lam * lam^(j-1), so lam also enters the weight
                cs.append(wt * (hi - lo) / 2 * (x if beta == "1" else x.sqrt()) / gamma * lam)
                ls.append(lam)
            tot = sums(cs, ls, 0)
            top = max(abs(f[j] - tot[j]) for j in range(1, N + 1))
            if best is None or top < best[0]:
                best = (top, cs, ls, a, b)
    return best


def dyadic(v):
    return int((v * (1 << BITS)).to_integral_value())


def job(args):
    kind, beta, w, m, weight = args
    getcontext().prec = PREC
    t0 = time.perf_counter()
    if kind == "minimax":
        res = minimax(beta, w, m, weight)
        top, cs, ls, runs = res[:4]
        note = "E=%.6e runs=%d/%d level=%.9f %.0fs" % (
            top, runs, 2 * m + 1, res[4], time.perf_counter() - t0)
    else:
        top, cs, ls, a, b = log_quadrature(beta, m)
        note = "E=%.6e range=[2^%d/N, 2^%d]" % (top, -a, b)
    order = sorted(range(m), key=lambda i: -ls[i])
    rec = {"construction": kind, "beta": beta, "weight": weight, "W": w, "M": m,
           "c_num": [str(dyadic(cs[i])) for i in order],
           "lambda_num": [str(dyadic(ls[i])) for i in order]}
    return rec, note


def main():
    jobs = [("minimax", b, w, m, k) for w, k in ((0, "abs"), (0, "rel"), (SPLIT, "abs"))
            for b in KERNELS for m in MODES]
    jobs += [("gauss_legendre", b, 0, m, "none") for b in KERNELS for m in MODES]
    recs = []
    with ProcessPoolExecutor(max_workers=12) as ex:
        for (rec, note), j in zip(ex.map(job, jobs), jobs):
            print(*j, note, file=sys.stderr)
            recs.append(rec)
    text = json.dumps({"horizon": N, "denominator_log2": BITS, "fits": recs}, indent=1) + "\n"
    if "--check" in sys.argv[1:]:
        with open(OUT, encoding="utf-8") as fh:
            same = fh.read() == text
        print("expsum_fits.json reproduced byte for byte" if same else "MISMATCH")
        return 0 if same else 1
    with open(OUT, "w", encoding="utf-8") as fh:
        fh.write(text)
    return 0


if __name__ == "__main__":
    sys.exit(main())
