"""Finite flag expansion and CSDP search. Never imported by the verifier."""

from itertools import combinations as choose, permutations as perm
from functools import cache
from math import comb
from fractions import Fraction as F
from pathlib import Path
import numpy as np
import tempfile, subprocess, sys


@cache
def edges(n, r):
    return list(choose(range(n), r))


def enc(n, r, E):
    return sum(1 << edges(n, r).index(tuple(sorted(e))) for e in E)


def part(n, r, P):
    return np.array(
        [[edges(n, r).index(tuple(sorted(p[j] for j in e))) for e in edges(len(p), r)] for p in P],
        np.int64,
    )


def apply(H, M):
    """Evaluate all injections on all hosts using chunk lookup."""
    A = np.asarray(H, dtype=np.int64)
    out = np.zeros((len(A), len(M)), np.int64)
    if not M.size:
        return out
    for i in range(0, int(M.max()) + 1, 8):
        v = M - i
        idx = np.where((v >= 0) & (v < 8), v, 9)
        lut = np.zeros((256, len(M)), np.int64)
        for j in range(8):
            col = (idx == j).astype(np.int64) @ (1 << np.arange(M.shape[1]))
            lut.reshape(-1, 2, 1 << j, len(M))[:, 1, :] += col
        out += lut[(A >> i) & 255]
    return out


def family(problem):
    return {
        "tetra": [(4, list(choose(range(4), 3)))],
        "minus": [(4, [(0, 1, 2), (0, 1, 3), (0, 2, 3)])],
        "f5": [(5, [(0, 1, 2), (0, 1, 3), (2, 3, 4)]), (4, [(0, 1, 2), (0, 1, 3), (0, 2, 3)])],
        "tight5": [(5, [tuple((i + j) % 5 for j in range(3)) for i in range(5)])],
        "pentagon": [(3, [(0, 1), (0, 2), (1, 2)])],
    }.get(problem, [])


def hosts(n, r, prob):
    avoid = set()
    for k, E in family(prob):
        for p in perm(range(n), k):
            avoid.add(enc(n, r, [[p[j] for j in e] for e in E]))
    M = part(n, r, list(perm(range(n))))
    now = [0]
    allH = []
    while now:
        allH.extend(now)
        aug = {h | 1 << j for h in now for j in range(comb(n, r)) if not (h >> j & 1)}
        aug = list(aug)
        for a in sorted(avoid):
            aug = [h for h in aug if a & h != a]
        can = set()
        for j in range(0, len(aug), 3000):
            can.update(apply(aug[j : j + 3000], M).min(axis=1).tolist())
        now = sorted(can)
    return sorted(allH)


def objective(H, n, r, prob):
    if r == 3:
        return [F(h.bit_count(), comb(n, r)) for h in H]
    k = {"m3": 3, "m4": 4, "m5": 5, "p4": 4, "claw": 4, "pentagon": 5, "c5": 5}[prob]
    if prob.startswith("m"):
        good = {0, (1 << comb(k, r)) - 1}
    else:
        E = (
            [(0, 1), (0, 2), (0, 3)]
            if prob == "claw"
            else [(i, i + 1) for i in range(k - 1)] + ([(0, 4)] if k == 5 else [])
        )
        good = set(apply([enc(k, r, E)], part(k, r, list(perm(range(k)))))[0].tolist())
    T = apply(H, part(n, r, list(choose(range(n), k))))
    return [F(int(a), T.shape[1]) for a in np.isin(T, list(good)).sum(axis=1)]


def blocks(H, n, r, t, m):
    u = 2 * m - t
    P = [
        p
        for p in perm(range(n), u)
        if tuple(sorted(p[t:m])) == p[t:m] and tuple(sorted(p[m:])) == p[m:]
    ]
    A = apply(H, part(n, r, [p[:m] for p in P]))
    B = apply(H, part(n, r, [p[:t] + p[m:] for p in P]))
    types = apply(H, part(n, r, [p[:t] for p in P]))
    vals = np.unique(types)
    sig = apply(vals, part(t, r, list(perm(range(t))))).min(axis=1)
    V = np.unique(A)
    U = apply(V, part(m, r, [tuple(range(t)) + q for q in perm(range(t, m))])).min(axis=1)
    lut = np.zeros(int(V.max()) + 1, np.int64)
    lut[V] = U
    A = lut[A]
    B = lut[B]
    for s in vals[vals == sig]:
        row, col = np.where(types == s)
        if not len(row):
            continue
        fl, I = np.unique(A[row, col], return_inverse=True)
        J = np.searchsorted(fl, B[row, col])
        yield dict(t=t, m=m, s=int(s), flags=fl.tolist(), denom=len(P), row=row, i=I, j=J)


def design(prob, n):
    r = 3 if prob in ("tetra", "minus", "f5", "tight5") else 2
    H = hosts(n, r, prob)
    y = objective(H, n, r, prob)
    sgn = -1 if prob in ("m3", "m4", "m5") else 1
    print(prob, n, len(H), "hosts", flush=True)
    Bs = []
    for t in range(n % 2, n - 1, 2):
        for b in blocks(H, n, r, t, (n + t) // 2):
            if len(b["flags"]) > 1:
                Bs.append(b)
    print("dims", [(b["t"], b["s"], len(b["flags"])) for b in Bs], flush=True)
    return H, y, sgn, Bs


def setup(H, b):
    """Integer coefficients of (B v)^T Q (B v), before division."""
    if "explicit" in b:
        return b["explicit"]
    d = len(b["flags"])
    row, i, j = b["row"], b["i"], b["j"]
    Z = np.zeros((len(H), d, d), np.int64)
    np.add.at(Z, (row, i, j), 1)
    if "basis" in b:
        X = np.array(b["basis"], np.int64)
        Z = (X @ Z) @ X.T
    return Z


def solve(H, y, sgn, Bs, penalty=0):
    """maximize -z with sgn*y + Gram + slack = z (shift z up 1 for lower bounds)."""
    p = len(H)
    dims = [len(b.get("basis", b["flags"])) for b in Bs]
    rhs = [float(-(sgn < 0) - sgn * a) for a in y]
    with tempfile.TemporaryDirectory() as folder:
        root = Path(folder)
        with (root / "in").open("w") as out:
            print(p, len(Bs) + 1, file=out, sep="\n")
            print(*dims, -p - 1, file=out)
            print(*rhs, file=out)
            z = len(Bs) + 1
            print(0, z, p + 1, p + 1, -1, file=out)
            for k, b in enumerate(Bs):
                if penalty:
                    for j in range(dims[k]):
                        print(0, k + 1, j + 1, j + 1, -penalty, file=out)
                A = setup(H, b)
                a, i, j = np.nonzero(np.triu(A))
                for h, l, r, w in zip(
                    a.tolist(), i.tolist(), j.tolist(), (A[a, i, j] / b["denom"]).tolist()
                ):
                    print(h + 1, k + 1, l + 1, r + 1, w, file=out)
            for a in range(p):
                print(a + 1, z, a + 1, a + 1, 1, file=out)
                print(a + 1, z, p + 1, p + 1, -1, file=out)
        (root / "param.csdp").write_text("axtol=1e-10\natytol=1e-10\nobjtol=1e-10\nperturbobj=0\n")
        sub = subprocess.run(["csdp", "in", "out"], cwd=root, stdout=subprocess.PIPE, text=True)
        print(sub.stdout[-665:], flush=True)
        if sub.returncode not in (0, 3, 4, 5, 6, 7):
            raise ValueError(sub.returncode)
        Q = [np.zeros((d, d)) for d in dims]
        with (root / "out").open() as inp:
            next(inp)
            for ln in inp:
                mat, k, i, j, w = ln.split()
                if int(mat) != 2:
                    continue
                l, a, c = int(k) - 1, int(i) - 1, int(j) - 1
                if l == len(Q):
                    if a == p:
                        val = float(w)
                else:
                    Q[l][a, c] = Q[l][c, a] = float(w)
        print("primal", sgn * (val - (sgn < 0)), flush=True)
        return Q


if __name__ == "__main__":
    prob, n = sys.argv[1], int(sys.argv[2])
    H, y, sgn, Bs = design(prob, n)
    if "solve" in sys.argv:
        solve(H, y, sgn, Bs)
