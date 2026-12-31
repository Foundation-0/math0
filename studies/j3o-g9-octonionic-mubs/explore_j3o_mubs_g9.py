#!/usr/bin/env python3
"""explore_j3o_mubs_g9.py -- NON-CERTIFYING floating-point exploration for the study of J3(O).

Nothing here is used by the verifier.  Sections (select with argv, default all; each takes seconds):
  mub4   Levenberg-Marquardt for 4th frames D unbiased to the maximal triple with prescribed 54 Phi8 values
  mubH   largest MUB sets in H3(C) and H3(H)
  g9max  maximisation of <G9,I>, |G9|^2, |G8|^2 over spin-1 triples and over general traceless triples
  hess   Hessian spectrum of |G9|^2 at its numerical maximiser (C fixed, 48-dim (A,B) manifold)
Run: python3 -B explore_j3o_mubs_g9.py [section ...]   (needs numpy, scipy, torch)
CPU only (numpy, scipy, torch on CPU).
"""
import itertools
import json
import multiprocessing as mp
import os
import sys
os.environ["CUDA_VISIBLE_DEVICES"] = ""
os.environ.setdefault("OMP_NUM_THREADS", "1")
import numpy as np
import torch
from scipy.optimize import least_squares, minimize
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import verify_j3o_g9_mubs as V

torch.set_num_threads(1)
torch.set_default_dtype(torch.float64)
WORKERS = min(10, os.cpu_count() or 2)
T = np.zeros((27, 27, 27))
for i in range(27):
    for j, k, c in V.ROWS[i]:
        T[i, j, k] += c / 2
G = np.array(V.METRIC, float)
I = np.array(V.ID, float)
Tk = np.transpose(T, (2, 1, 0))
Tf = T.reshape(729, 27)
w3 = np.exp(2j * np.pi / 3)


def J(x, y):
    return np.outer(x, y).ravel() @ Tf


def L(x):
    return np.tensordot(Tk, x, axes=(2, 0))


def ip(x, y):
    return float(np.sum(x * y * G))


def num(x):
    return np.array([complex(float(c[0]) + float(c[1]) * 3 ** .5, float(c[2]) + float(c[3]) * 3 ** .5)
                     for c in (V.K.lift(t).c for t in x)])


def frame(u):
    return [(I + 2 * (w3 ** -j * u).real) / 3 for j in range(3)]


def base():
    u = V.grading()
    return {g: num(u[g]) for g in V.POINTS}


def Kmat(F1, F2):
    """Q8(A,B,C) = C^T K C', C' = (C^2)_0 (coordinate-free formula)"""
    tl = lambda x: x - x[:3].sum() / 3 * I
    a, b = [(f[0] - f[2], tl(f[0] + f[2])) for f in (F1, F2)]
    r = np.zeros((27, 27))
    for i, j in itertools.product((0, 1), repeat=2):
        t = 2 * (L(a[1 - i]).T @ np.diag(G) @ L(J(a[i], b[j])) @ L(b[1 - j]))
        t += .75 * ip(a[i], b[j]) * np.outer(a[1 - i] * G, b[1 - j] * G)
        r += (-1) ** (i + j) * (t.T - t)
    return r


def mub4_job(a):
    seed, tgt = a
    u = base()
    B = [u[g] for g in ((1, 0, 0), (0, 1, 0), (0, 0, 1))]
    F3 = [frame(b) for b in B]
    W = np.array([f for F in F3 for f in F]) * G
    KS = [Kmat(F3[i], F3[j]) for i, j in ((0, 1), (0, 2), (1, 2))]
    E, Z = np.eye(27), np.zeros_like(W)

    def raw(v):
        f = frame(v[:27] + 1j * v[27:])
        c = f[0] - f[2]
        d = J(c, c)
        return np.array([c @ K @ (d - d[:3].sum() / 3 * I) * 54 / 8 for K in KS])
    p = [(2 / 3 * np.cos(2 * np.pi * j / 3), 2 / 3 * np.sin(2 * np.pi * j / 3)) for j in range(3)]
    kap = (p[0][0] - p[2][0]) * (-p[1][1]) - (p[0][1] - p[2][1]) * (-p[1][0])   # C ^ C' = kap Re u ^ Im u

    def e(v):
        x, y = v[:27], v[27:]
        xx, yy, xy = J(x, x), J(y, y), J(x, y)
        return np.r_[xx - yy - x, 2 * xy + y, xx + yy - I, W @ x, W @ y, [kap * 54 / 8 * x @ K @ y for K in KS] - tgt]

    def jac(v):
        La, Lb = L(v[:27]), L(v[27:])
        top = np.block([[2 * La - E, -2 * Lb], [2 * Lb, 2 * La + E], [2 * La, 2 * Lb], [W, Z], [Z, W]])
        return np.r_[top, [np.r_[kap * 54 / 8 * K @ v[27:], kap * 54 / 8 * v[:27] @ K] for K in KS]]
    r = least_squares(e, np.random.default_rng(seed).normal(size=54) * .5, jac, xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=500)
    F = frame(r.x[:27] + 1j * r.x[27:])
    hit = [g for g, x in u.items() if max(min(abs(p_ - q).max() for q in F) for p_ in frame(x)) < 1e-4]
    return r.cost, hit, float(abs(raw(r.x) - tgt).max())


def sec_mub4(pool):
    out = []
    tg = [(0, 0, 0), (1, 1, 1), (1, 1, -1), (1, -1, 1), (-1, 1, 1), (1, 1, .5), (1, 0, 0), (.5, .5, .5)]
    rng = np.random.default_rng(7)
    tg += [tuple(rng.uniform(-1, 1, 3)) for _ in range(12)]
    for t in tg:
        r = pool.map(mub4_job, [(s, np.array(t, float)) for s in range(16)])
        ok = [x for x in r if x[0] < 1e-18]
        out.append({"target_54Phi8_ABD_ACD_BCD": [round(float(x), 4) for x in t], "solved": len(ok), "of": 16,
                    "distinct_grading_frames_hit": sorted({str(h) for x in ok for h in x[1]}),
                    "all_hit_grading_frames": bool(ok) and all(x[1] for x in ok),
                    "max_phi_error": max([x[2] for x in ok] or [None])})
    return out


def mubH_job(a):
    m, k, seed = a
    idx = [i for i in range(27) if i < 3 or (i - 3) % 8 < m]
    n, f = len(idx), k - 1
    Tm, Gm, Im, E = Tk[np.ix_(idx, idx, idx)], G[idx], I[idx], np.eye(len(idx))
    prs = [(i, j) for i in range(2 * f) for j in range(i) if i // 2 != j // 2]

    def e(v):
        X = v.reshape(2 * f, n)
        l, o = np.tensordot(X, Tm, axes=(1, 2)), []
        for q in range(f):
            a_, b, la, lb = X[2 * q], X[2 * q + 1], l[2 * q], l[2 * q + 1]
            o += [la @ a_ - lb @ b - a_, 2 * la @ b + b, la @ a_ + lb @ b - Im, a_[:3], b[:3]]
        g = (X * Gm) @ X.T
        return np.concatenate(o + [np.array([g[p] for p in prs])])

    def jac(v):
        X = v.reshape(2 * f, n)
        l, R = np.tensordot(X, Tm, axes=(1, 2)), []
        for q in range(f):
            la, lb, s = l[2 * q], l[2 * q + 1], 2 * q * n
            B = np.zeros((3 * n + 6, 2 * f * n))
            B[:3 * n, s:s + 2 * n] = np.block([[2 * la - E, -2 * lb], [2 * lb, 2 * la + E], [2 * la, 2 * lb]])
            for t in range(3):
                B[3 * n + t, s + t] = B[3 * n + 3 + t, s + n + t] = 1
            R.append(B)
        g = np.zeros((len(prs), 2 * f * n))
        for r, (i, j) in enumerate(prs):
            g[r, i * n:i * n + n], g[r, j * n:j * n + n] = X[j] * Gm, X[i] * Gm
        return np.vstack(R + [g])
    return least_squares(e, np.random.default_rng(seed).normal(size=2 * f * n) * .4, jac, xtol=1e-15, ftol=1e-15,
                         gtol=1e-15, max_nfev=300).cost


def sec_mubH(pool):
    out = []
    for m, k, N in ((2, 4, 24), (2, 5, 24), (4, 4, 48), (4, 5, 60), (4, 6, 40), (4, 7, 24)):
        r = sorted(pool.map(mubH_job, [(m, k, s) for s in range(N)], chunksize=1))
        out.append({"algebra": {2: "H3(C)", 4: "H3(H)"}[m], "frames": k, "starts": N, "best_residual": float("%.3g" % r[0]),
                    "median_residual": float("%.3g" % r[N // 2]), "solved_below_1e-15": int(sum(x < 1e-15 for x in r))})
    return out


Tt, Gt, It = torch.tensor(Tf), torch.tensor(G), torch.tensor(I)
C0 = torch.zeros(27)
C0[0], C0[2] = 1, -1


def tP(x, y):
    return 2 * (torch.outer(x, y).reshape(-1) @ Tt)


def tU4(x, y):
    return 2 * tP(x, tP(x, y)) - tP(tP(x, x), y)


def tU2(x, z, y):
    return tP(x, tP(z, y)) + tP(z, tP(x, y)) - tP(tP(x, z), y)


def tH9(x, y, z):
    return (2 * tP(tU4(x, z), tU2(y, x, tU4(z, tP(y, y)))) - tU4(x, tU4(z, tU2(x, y, tU4(y, z))))) / 128


def tH8(x, y, z):
    w = tP(x, y)
    return (2 * tU2(tU4(x, tU4(y, z)), w, z) - tU4(x, tU4(y, tU4(z, w)))) / 64


def tip(x, y):
    return (x * y * Gt).sum()


def value(kind, a, b, c):
    if kind == "|G8|^2":
        g = tH8(a, b, c) - tH8(b, a, c)
        return tip(g, g)
    g = tH9(a, b, c) - tH9(b, a, c)
    return g[:3].sum() if kind == "<G9,I>" else tip(g, g)


def spin1(x):
    x = x - x[:3].sum() / 3 * It
    x2 = tP(x, x) / 2
    t2, d = x2[:3].sum() / 2, tip(x2, x) / 3
    R = 2 * torch.sqrt(t2 / 3)
    th = torch.acos(torch.clamp(4 * d / R ** 3, -1 + 1e-14, 1 - 1e-14)) / 3
    r = sorted([R * torch.cos(th - 2 * np.pi * k / 3) for k in range(3)], key=lambda t: -t.item())
    pr = lambda i, a, b: (x2 - (a + b) * x + a * b * It) / ((r[i] - a) * (r[i] - b))
    return pr(0, r[1], r[2]) - pr(2, r[0], r[1])


def unit(x):
    x = x - x[:3].sum() / 3 * It
    return x * torch.sqrt(2 / tip(x, x))


def g9_job(a):
    kind, general, seed = a

    def triple(t):
        if general:
            return unit(t[:27]), unit(t[27:54]), unit(t[54:])
        return spin1(t[:27]), spin1(t[27:]), C0

    def f(v):
        t = torch.tensor(v, requires_grad=True)
        val = -value(kind, *triple(t))
        val.backward()
        return val.item(), t.grad.numpy()
    r = minimize(f, np.random.default_rng(seed).normal(size=81 if general else 54), jac=True, method="L-BFGS-B",
                 options=dict(maxiter=4000, ftol=1e-16, gtol=1e-11))
    X = [x.numpy() for x in triple(torch.tensor(r.x))]
    return -r.fun, X


V_EXACT = (50053 + 95489 * 2329 ** .5) / 6718464


def sec_g9max(pool):
    out = []
    ref = {"<G9,I>": 8 / 9, "|G9|^2": V_EXACT, "|G8|^2": 32 / 81}
    for kind in ref:
        for general in (False, True):
            r = [x[0] for x in pool.map(g9_job, [(kind, general, s) for s in range(48)])]
            out.append({"functional": kind, "domain": "general traceless, tr X^2=2" if general else "spin-1", "starts": 48,
                        "best": float(max(r)), "reference": ref[kind], "best_minus_reference": float(max(r) - ref[kind]),
                        "starts_within_1e-7": int(sum(abs(x - ref[kind]) < 1e-7 for x in r))})
    return out


def sec_hess(pool):
    best, X = max(pool.map(g9_job, [("|G9|^2", False, s) for s in range(10)]), key=lambda t: t[0])
    ds = [(V.E(i), V.E(V.OFF[s] + e)) for i, s in ((0, 3), (1, 1), (2, 2)) for e in range(8)]
    ds += [(V.E(3 + i), V.E(3 + j)) for i in range(8) for j in range(i)]
    D = np.array([[V.add(V.P(x, V.P(y, V.E(k))), V.P(y, V.P(x, V.E(k))), -1) for k in range(27)] for x, y in ds], float)
    bas = []
    for x in X[:2]:                                      # orthonormal tangent frame of each spin-1 orbit
        t = np.einsum("dki,k->di", D, x) * np.sqrt(G)
        u, s, _ = np.linalg.svd(t, full_matrices=False)
        co = (u[:, :24] / s[:24]).T
        bas.append(torch.tensor(np.einsum("ad,dki->aki", co, D)))

    def f(t):
        y = []
        for x, b, c in ((X[0], bas[0], t[:24]), (X[1], bas[1], t[24:])):
            x = torch.tensor(x)
            M = torch.einsum("a,aki->ki", c, b)
            x1 = x @ M
            y.append(x + x1 + x1 @ M / 2)
        return value("|G9|^2", y[0], y[1], C0)
    H = torch.autograd.functional.hessian(f, torch.zeros(48)).numpy()
    ev = np.linalg.eigvalsh(H)
    return {"value": best, "n_negative": int((ev < -1e-5).sum()), "n_zero": int((abs(ev) <= 1e-5).sum()),
            "n_positive": int((ev > 1e-5).sum()), "largest_nonzero": float(ev[ev < -1e-5].max()),
            "expected_zero_modes_free_orbit": "28 = dim so(8)"}


def main():
    sec = {"mub4": sec_mub4, "mubH": sec_mubH, "g9max": sec_g9max, "hess": sec_hess}
    names = [a for a in sys.argv[1:] if a in sec] or list(sec)
    with mp.get_context("fork").Pool(WORKERS) as pool:
        out = {n: sec[n](pool) for n in names}
    out["status"] = "NON-CERTIFYING floating-point exploration"
    print(json.dumps(out, indent=1))
    if len(names) == len(sec):
        with open(os.path.join(HERE, "EXPLORE_SUMMARY.json"), "w", encoding="utf-8") as fh:
            json.dump(out, fh, indent=1)
            fh.write("\n")


if __name__ == "__main__":
    main()
