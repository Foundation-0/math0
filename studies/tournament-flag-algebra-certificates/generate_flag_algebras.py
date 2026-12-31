"""CPU-only numerical search. No part is imported by the checker."""

import os

os.environ["CUDA_VISIBLE_DEVICES"] = ""
for name in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[name] = "1"
import json
import math
from fractions import Fraction
from itertools import permutations
from pathlib import Path

import numpy as np
import scipy.linalg as la
import scipy.sparse as sp


def pairs(n):
    return [(i, j) for j in range(n) for i in range(j)]


def mask(n, win):
    return sum(int(win(i, j)) << b for b, (i, j) in enumerate(pairs(n)))


def edge(x, i, j):
    if i > j:
        return 1 - edge(x, j, i)
    return x >> (j * (j - 1) // 2 + i) & 1


def relabel(x, order):
    return mask(len(order), lambda i, j: edge(x, order[i], order[j]))


def canon(x, n, root=0):
    return min(relabel(x, tuple(range(root)) + tail) for tail in permutations(range(root, n)))


def degs(x, n):
    return sorted(sum(edge(x, i, j) for j in range(n) if i != j) for i in range(n))


def tour(n, win):
    return canon(mask(n, win), n)


def g3(i, j):
    if i == 0:
        return j % 2
    return (j - i) % 2 == 0


def tournaments():
    single = {
        "sandwich": tour(5, lambda i, j: i == 0 or j == 4 or j - i == 1),
        "twotop": tour(5, lambda i, j: i < 2 or j - i == 1),
        "cone": tour(5, lambda i, j: i == 0 or j - i <= 2),
        "G3": tour(7, g3),
        "R7": tour(7, lambda i, j: j - i <= 3),
        "P7": tour(7, lambda i, j: j - i in (1, 2, 4)),
    }
    return single


def representations(n):
    e = pairs(n)
    a = np.array(list(permutations(range(n))), dtype=np.int32)
    i, j = a[:, [x for x, y in e]], a[:, [y for x, y in e]]
    idx = np.maximum(i, j)
    idx = idx * (idx - 1) // 2 + np.minimum(i, j)
    flips = (i > j) @ (1 << np.arange(len(e), dtype=np.int32))
    powers = 1 << np.arange(len(e), dtype=np.int32)
    # A row for every relabelling of an input tournament.
    seen = np.zeros(1 << len(e), dtype=bool)
    reps = []
    for x in range(len(seen)):
        if not seen[x]:
            v = (((x >> idx) & 1) @ powers) ^ flips
            seen[v] = True
            reps.append(v)
    return np.stack(reps)


def restrict(v, subset):
    pos = {e: t for t, e in enumerate(pairs(7))}
    out = np.zeros_like(v)
    for b, (i, j) in enumerate(pairs(len(subset))):
        out |= ((v >> pos[subset[i], subset[j]]) & 1) << b
    return out


def prepare():
    v = representations(7)
    reps = v[:, 0].tolist()
    blocks = {}
    for t in (1, 3, 5):
        m = (7 + t) // 2
        k = math.comb(t, 2)
        roots = v & ((1 << k) - 1)
        left = v & ((1 << math.comb(m, 2)) - 1)
        right = restrict(v, list(range(t)) + list(range(m, 7)))
        for r in np.unique(roots).tolist():
            if canon(r, t) != r:
                continue
            labels = [canon(r + (i << k), m, t) for i in range(1 << (math.comb(m, 2) - k))]
            flags = sorted(set(labels))
            d = len(flags)
            idx = np.array([flags.index(a) for a in labels])
            row, col = np.nonzero(roots == r)
            coord = (row * d + idx[left[row, col] >> k]) * d + idx[right[row, col] >> k]
            cnt = np.bincount(coord, minlength=len(reps) * d * d).reshape(-1, d, d)
            if not np.array_equal(cnt, cnt.transpose(0, 2, 1)):
                raise ArithmeticError("asymmetric product")
            blocks[t, r] = cnt
    H = tournaments()
    subsets = sorted(set(canon(x, 5) for x in range(1024)))
    E5 = [x for x in subsets if len({i % 2 for i in degs(x, 5)}) == 1]
    objectives = {}
    for name in ("E5", "sandwich", "twotop", "cone"):
        members = E5 if name == "E5" else [H[name]]
        valid = np.array([int(canon(x, 5) in members) for x in range(1024)])
        objectives[name] = valid[v & 1023].sum(1)
    for name in ("G3", "P7", "R7", "E7", "Reg7", "other7"):

        def good(x):
            if name == "E7":
                return all(k % 2 for k in degs(x, 7))
            if name in ("Reg7", "other7"):
                if name == "other7" and x in (H["R7"], H["P7"]):
                    return False
                return degs(x, 7) == [3] * 7
            return x == H[name]

        objectives[name] = np.array([5040 * int(good(x)) for x in reps])
    return reps, blocks, objectives, (v == v[:, 0:1]).sum(1)


def sym(x):
    return (x + x.T) * 0.5


class NTBlock:
    """One cone of X=A p, Y positive semidefinite. T X T' = T^(-T) Y T^(-1)."""

    def __init__(self, counts):
        self.d = counts.shape[1]
        self.rows = np.flatnonzero(np.any(counts, axis=(1, 2)))
        self.factor = 1.0 / np.max(abs(counts))
        self.B = counts[self.rows] * self.factor
        self.a = sp.csr_matrix(self.B.reshape(len(self.rows), -1))
        self.X = np.eye(self.d) * 0.01
        self.Y = np.eye(self.d) * 0.1

    def assemble(self, p, H):
        L = np.linalg.cholesky(sym(self.X))
        w, P = np.linalg.eigh(sym(L.T @ self.Y @ L))
        self.D = D = np.sqrt(np.maximum(w, 1e-30))
        T = self.T = np.sqrt(D)[:, None] * (P.T @ np.linalg.inv(L))
        G = T.T @ T
        # Dually scaled Hessian. Reuse its factorization for the corrector.
        self.GB = G @ self.B @ G
        r = self.rows
        H[np.ix_(r, r)] += self.a @ self.GB.reshape(len(r), -1).T
        self.Ap = (self.a.T @ p[r]).reshape(self.d, self.d)
        self.affine = -G @ self.Ap @ G
        self.mu = D @ D

    def rhs(self, vec, center):
        if center is None:
            self.base = self.affine
        else:
            T, D = self.T, self.D
            Ti = np.linalg.inv(T)
            dx = T @ self.dx @ T.T
            dy = Ti.T @ self.dy @ Ti
            corr = np.diag(center / D) - 2 * sym(dx @ dy) / (D[:, None] + D)
            self.base = self.affine + T.T @ corr @ T
        vec[self.rows] += self.a @ (self.Y + self.base).ravel()

    def direction(self, dp):
        r = self.rows
        self.dx = sym((self.a.T @ dp[r]).reshape(self.d, self.d) + self.Ap - self.X)
        self.dy = sym(self.base - (dp[r] @ self.GB.reshape(len(r), -1)).reshape(self.d, self.d))
        D = self.D
        U = self.T / np.sqrt(D)[:, None]
        V = np.linalg.inv(U)
        return (
            -np.linalg.eigvalsh(sym(U @ self.dx @ U.T))[0],
            -np.linalg.eigvalsh(sym(V.T @ self.dy @ V) / np.outer(D, D))[0],
        )


def solve(blocks, objective, iterations=62, verbose=False):
    # Infeasible-start predictor-corrector with Nesterov-Todd scaling.
    b = objective / 5040
    n = len(b)
    p = np.full(n, 1.0 / n)
    z = np.full(n, 0.1)
    u = 0.1
    cones = [NTBlock(a) for a in blocks.values()]
    for c in cones:
        c.X += (c.a.T @ p[c.rows]).reshape(c.d, c.d)
        c.X += np.eye(c.d) * max(0.0, 0.001 - np.linalg.eigvalsh(c.X)[0])
    dim = n + sum(c.d for c in cones)
    best = float("inf")
    for it in range(iterations):
        H = np.diag(z / p)
        for c in cones:
            c.assemble(p, H)
        mu = (p @ z + sum(c.mu for c in cones)) / dim
        scale = 1 / np.sqrt(H.diagonal())
        L = la.cho_factor(sym(H) * np.outer(scale, scale) + np.eye(n) * 1e-13)

        def inverse(x):
            return scale * la.cho_solve(L, scale * x)

        e = inverse(np.ones(n))
        target = dp = dz = None
        for center in (False, True):
            h = 0 if not center else (target - dp * dz) / p
            rhs = b - u + h
            for c in cones:
                c.rhs(rhs, target if center else None)
            tmp = inverse(rhs)
            du = (tmp.sum() + p.sum() - 1) / e.sum()
            dp = tmp - e * du
            dz = h - z - (z / p) * dp
            steps = [c.direction(dp) for c in cones]
            safety = 0.976 if center else 1.0
            ap = min(1.0, safety / max(1e-20, max(-dp / p), max(a for a, b0 in steps)))
            ad = min(1.0, safety / max(1e-20, max(-dz / z), max(b0 for a, b0 in steps)))
            if not center:
                ma = (p + ap * dp) @ (z + ad * dz)
                for c in cones:
                    ma += np.sum((c.X + ap * c.dx) * (c.Y + ad * c.dy))
                target = mu * min(0.6, max(0.02, (ma / (dim * mu)) ** 3))
        p += ap * dp
        u += ad * du
        z += ad * dz
        val = b.copy()
        for c in cones:
            c.X += ap * c.dx
            c.Y += ad * c.dy
            val[c.rows] += c.a @ c.Y.ravel()
        if verbose:
            print(
                "%2d %.12f %.12f %.12f %.2g %.2f %.2f" % (it, b @ p, u, max(val), mu, ap, ad),
                flush=True,
            )
        if max(val) < best:
            best = max(val)
            ans = {k: sym(c.Y) * c.factor * 5040 for k, c in zip(blocks, cones)}
        if mu * dim < 1e-10 or min(ap, ad) < 1e-6:
            break
    return ans


def echelon(a):
    a = [[Fraction(int(x)) for x in row] for row in a]
    piv = []
    for i in range(len(a[0])):
        j = next((k for k in range(len(piv), len(a)) if a[k][i]), None)
        if j is None:
            continue
        p = len(piv)
        a[j], a[p] = a[p], a[j]
        a[p] = [x / a[p][i] for x in a[p]]
        for k, row in enumerate(a):
            if k != p and row[i]:
                a[k] = [x - row[i] * y for x, y in zip(row, a[p])]
        piv.append(i)
        if len(piv) == len(a):
            break
    return piv, a


# Sparse vectors retained after facial reduction on circular support.
# Entries are signed one-based flag indices. Unmentioned flags contribute
# their unit vectors. These are a search choice, never read by the verifier.
G3_SPACE = {
    (1, 0): [(2, -4, -5, 7), (1, -4, -5, 8), (-1, 2, -4, 10), (1, -2, -5, 11)],
    (3, 0): [
        (28, -29, -36, 37),
        (13, -26, -39, 52),
        (10, -15, -50, 55),
        (7, -9, -56, 58),
        (5, -25, -40, 60),
        (1, -8, -57, 64),
    ],
    (3, 2): [
        (28, -29, -36, 37),
        (20, -30, -35, 45),
        (19, -22, -43, 46),
        (14, -18, -47, 51),
        (13, -26, -39, 52),
        (10, -15, -50, 55),
    ],
    (5, 0): [(-1, 2, -4, 8, -16, 17, -25, 29, -31, 32)],
    (5, 64): [(-2, 4, -8, -15, 16, -17, 18, 25, -29, 31)],
    (5, 72): [(-2, 4, 7, -8, -15, 18, 25, -26, -29, 31)],
    (5, 200): [(-4, -7, 8, -13, 15, -18, 20, -25, 26, 29)],
}
REG7_SPACE = {
    (5, 8): [(-8, 25), (-4, 29), (-2, 31)],
    (5, 65): [(-16, 17), (-8, 25), (-4, 29)],
    (5, 66): [(-15, 18), (-4, 29), (-2, 31)],
    (5, 81): [(-14, 19), (-13, 20), (-6, 27)],
}


def basis(name, k, d):
    rule = G3_SPACE.get(k, REG7_SPACE.get(k, []) if name == "Reg7" else [])
    mentioned = {abs(i) for v in rule for i in v}
    cols = list(rule) + [(j,) for j in range(1, d + 1) if j not in mentioned]
    B = np.zeros((d, len(cols)), dtype=np.int64)
    for j, col in enumerate(cols):
        for i in col:
            B[abs(i) - 1, j] = 1 if i > 0 else -1
    return B


def sharp(blocks, obj, name):
    u = Fraction(7 if name == "G3" else 1, 64)
    bases = {k: basis(name, k, x.shape[-1]) for k, x in blocks.items()}
    M = solve({k: B.T @ blocks[k] @ B for k, B in bases.items()}, obj)
    scores = obj + sum(
        (blocks[k] @ (B @ M[k] @ B.T)).trace(axis1=1, axis2=2) for k, B in bases.items()
    )
    tight = np.sort(np.argsort(-scores)[: 10 if name == "G3" else 26])
    # QR chooses columns. Fraction elimination, not QR, repairs equalities.
    D = 10**8
    reduced = {}
    cols = []
    addr = []
    for k, a in blocks.items():
        B = bases[k]
        R = M[k]
        reduced[k] = np.rint(R * D).astype(np.int64)
        c = B.T @ a[tight] @ B
        i, j = np.triu_indices(len(R))
        cols.append(c[:, i, j] * (1 + (i != j)))
        addr.extend((k, x, y) for x, y in zip(i, j))
    A = np.concatenate(cols, axis=1)
    residual = (int(5040 * D * u) - D * obj[tight]) - A @ np.array(
        [reduced[k][i, j] for k, i, j in addr]
    )
    _, _, perm = la.qr(A.astype(float), pivoting=True, mode="economic")
    rank = np.linalg.matrix_rank(A)
    piv, rows = echelon(np.column_stack([A[:, perm[:rank]], residual]))
    if len(piv) != rank:
        raise ArithmeticError("inconsistent equalities")
    mult = math.lcm(*(row[-1].denominator for row in rows))
    for k in blocks:
        reduced[k] = reduced[k].astype(object) * mult
    for j in range(rank):
        k, x, y = addr[perm[j]]
        reduced[k][x, y] += int(mult * rows[j][-1])
        reduced[k][y, x] = reduced[k][x, y]
    return D * mult, {k: B @ reduced[k] @ B.T for k, B in bases.items()}


def rounded(q):
    D = 10**12
    mats = {}
    for k, v in q.items():
        # Clip, round, and dominate the symmetric perturbation in operator norm.
        w, P = np.linalg.eigh(sym(v))
        h = sym((P * np.maximum(0, w)) @ P.T)
        Z = np.rint(h * D).astype(np.int64)
        Z += len(w) * np.eye(len(w), dtype=np.int64)
        mats[k] = Z
    return D, mats


def tour_data(n, x):
    return {"n": n, "edges": [[i, j] if edge(x, i, j) else [j, i] for i, j in pairs(n)]}


def ratio(x):
    return [x.numerator, x.denominator]


def write(dest, cert, scores, reps, aut, extra):
    den = cert["D"] * math.factorial(cert["N"])
    U = Fraction(max(scores) + extra, den)
    cert["U"] = ratio(U)
    cert["models"] = [
        [x, int(a), U.numerator * den - U.denominator * v] for x, a, v in zip(reps, aut, scores)
    ]
    print(cert["name"], U, float(U), flush=True)
    with (dest / (cert["name"] + ".json")).open("w") as f:
        json.dump(cert, f, separators=(",", ":"), allow_nan=False)
        f.write("\n")


def controls(dest):
    # The three hand certificates use the same two-flag contrast.
    for name, f, n, d, w in [
        ("Mantel", "graph", 3, 2, 1),
        ("C3", "tournament", 3, 4, 3),
        ("two_triples", "3graph", 4, 4, 3),
    ]:
        forbidden = []
        if name == "Mantel":
            H = {"n": 2, "edges": [[0, 1]]}
            forbidden = [{"n": 3, "edges": [[0, 1], [0, 2], [1, 2]]}]
            reps = [0, 1, 3]
            aut = [6, 2, 2]
            scores = [6, 2, 6]
        elif name == "C3":
            H = tour_data(3, 2)
            reps = [0, 2]
            aut = [1, 3]
            scores = [6, 6]
        else:
            H = {"n": 4, "edges": [[0, 1, 2], [0, 1, 3]]}
            reps = [0, 1, 3, 7, 15]
            aut = [24, 6, 4, 6, 24]
            scores = [72, 0, 72, 0, 72]
        cert = dict(
            version=1,
            name=name,
            family=f,
            N=n,
            H=[H],
            F=forbidden,
            D=d,
            blocks=[{"type": {"n": n - 2, "edges": []}, "Q": [[w, -w], [-w, w]]}],
        )
        write(dest, cert, scores, reps, aut, 0)


def generate():
    dest = Path(__file__).resolve().parent / "certificates"
    dest.mkdir(exist_ok=True)
    controls(dest)
    reps, blocks, objectives, aut = prepare()
    for name, b in objectives.items():
        if name == "R7":
            continue
        a = {k: v for k, v in blocks.items() if name != "Reg7" or k[0] == 5}
        exact = name in ("G3", "Reg7")
        D, q = sharp(a, b, name) if exact else rounded(solve(a, b))
        scores = [D * int(z) for z in b]
        for k, X in q.items():
            rows = sp.csr_matrix(a[k].reshape(len(reps), -1))
            v = [int(z) for z in X.flat]
            for i in range(len(reps)):
                scores[i] += sum(
                    int(rows.data[j]) * v[rows.indices[j]]
                    for j in range(rows.indptr[i], rows.indptr[i + 1])
                )
        if exact and Fraction(max(scores), 5040 * D) != Fraction(7 if name == "G3" else 1, 64):
            raise ArithmeticError("projection did not close")
        if name == "E5":
            H = [tour_data(5, x) for x in (9, 200)]
        elif name in ("sandwich", "cone", "twotop"):
            H = [tour_data(5, tournaments()[name])]
        else:
            H = [tour_data(7, x) for i, x in enumerate(reps) if b[i]]
        cert = dict(
            version=1,
            name=name,
            family="tournament",
            N=7,
            H=H,
            F=[],
            D=D,
            blocks=[{"type": tour_data(*k), "Q": X.tolist()} for k, X in q.items()],
        )
        write(dest, cert, scores, reps, aut, int(not exact))


if __name__ == "__main__":
    generate()
