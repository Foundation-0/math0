"""Directed triangle threshold via five-vertex flags and outdegree constraints."""

from itertools import permutations, combinations
from fractions import Fraction as F
from pathlib import Path
import json
import subprocess
import tempfile
import numpy as np
from project import round_pd

P = list(permutations(range(5)))


def encode(A, p):
    """Base three, least significant pair first. A contains directed 0/1 adjacency matrices."""
    if len(p) < 2:
        return np.zeros(len(A), dtype=np.int64)
    return sum((A[:, x, y] + 2 * A[:, y, x]) * 3**i for i, (x, y) in enumerate(combinations(p, 2)))


def hosts():
    X = np.arange(3**10, dtype=np.int64)
    A = np.zeros((len(X), 5, 5), dtype=np.int64)
    for i, (x, y) in enumerate(combinations(range(5), 2)):
        digit = X // 3**i % 3
        A[:, x, y] = digit == 1
        A[:, y, x] = digit == 2
    A = A[np.trace(A @ A @ A, axis1=1, axis2=2) == 0]
    for p in P[1:]:
        A = A[encode(A, P[0]) <= encode(A, p)]
    return A


def design():
    A = hosts()
    H = encode(A, P[0]).tolist()

    def table(paths):
        return np.stack([encode(A, p) for p in paths], axis=1)

    # A rooted four-vertex flag is determined up to permutation of its last three points.
    rooted = np.minimum.reduce(
        [table([(p[0], p[i], p[j], p[k]) for p in P]) for i, j, k in permutations(range(1, 4))]
    )
    U, I = np.unique(rooted, return_inverse=True)
    dims = (len(A), len(U))
    K = np.zeros(dims, dtype=np.int64)
    O = np.zeros_like(K)
    index = (np.arange(len(A))[:, None], I.reshape(rooted.shape))
    np.add.at(K, index, 1)
    np.add.at(O, index, A[:, [p[0] for p in P], [p[4] for p in P]])
    blocks = []
    for t in [1, 3]:
        m = (5 + t) // 2
        typ = table([p[:t] for p in P])
        canon = np.minimum.reduce(
            [table([tuple(p[i] for i in q) for p in P]) for q in permutations(range(t))]
        )

        def extend(subset):
            return np.minimum.reduce(
                [table([p[:t] + tuple(p[i] for i in q) for p in P]) for q in permutations(subset)]
            )

        left = extend(range(t, m))
        right = extend(range(m, 5))
        for s in np.unique(canon):
            a, b = np.where((typ == canon) & (typ == s))
            flags, I = np.unique(left[a, b], return_inverse=True)
            J = np.searchsorted(flags, right[a, b])
            V = np.zeros((len(A), len(flags), len(flags)), dtype=np.int64)
            np.add.at(V, (a, I.reshape(-1), J), 1)
            blocks.append((dict(t=t, m=m, s=int(s), flags=flags.tolist(), denom=120), V))
    return H, U.tolist(), K, O, blocks


def optimize(data, alpha):
    H, U, K, O, blocks = data
    n, u = len(H), len(U)
    dims = [B.shape[1] for _, B in blocks]
    # Last diagonal block holds n residuals, z, nonnegative weights, budget slack.
    diag = n + 2 + u
    b = len(dims) + 1
    with tempfile.TemporaryDirectory() as folder:
        root = Path(folder)
        with (root / "in").open("w") as out:

            def put(*args):
                print(*args, file=out)

            put(n + 1)
            put(b)
            put(*dims, -diag)
            put(*([-1] * n), 100)
            put(0, b, n + 1, n + 1, -1)
            for i, (_, V) in enumerate(blocks):
                r, s, t = np.nonzero(np.triu(V))
                for h, j, k, w in zip(
                    r.tolist(), s.tolist(), t.tolist(), (V[r, s, t] / 120).tolist()
                ):
                    put(h + 1, i + 1, j + 1, k + 1, w)
            for h in range(n):
                put(h + 1, b, h + 1, h + 1, 1)
                put(h + 1, b, n + 1, n + 1, -1)
                for j in np.flatnonzero(K[h]):
                    w = (O[h, j] - float(alpha) * K[h, j]) / 120
                    put(h + 1, b, n + 2 + j, n + 2 + j, w)
            for j in range(n + 2, diag + 1):
                put(n + 1, b, j, j, 1)
        (root / "param.csdp").write_text("axtol=1e-10\natytol=1e-10\nobjtol=1e-10\nperturbobj=0\n")
        p = subprocess.run(["csdp", "in", "out"], cwd=root, text=True, stdout=subprocess.PIPE)
        if p.returncode not in (0, 3, 4, 5, 6, 7):
            raise RuntimeError(p.stdout)
        Q = [np.zeros((d, d)) for d in dims]
        diagvals = np.zeros(diag)
        with (root / "out").open() as inp:
            next(inp)
            for ln in inp:
                mat, k, i, j, w = ln.split()
                if int(mat) != 2:
                    continue
                l, a, c = int(k) - 1, int(i) - 1, int(j) - 1
                if l == len(Q):
                    diagvals[a] = float(w)
                else:
                    Q[l][a, c] = Q[l][c, a] = float(w)
    weights = diagvals[n + 1 : n + 1 + u].copy()
    print("trial", alpha, "z", diagvals[n], flush=True)
    return Q, weights, diagvals[n]


def project(data, alpha, Q, weights):
    """Forget solver tolerances. Compute the exact worst host and all slacks."""
    H, U, K, O, blocks = data
    raw = [max(0, round(float(w) * 10**11)) for w in weights]
    scale = max(10**11, (sum(raw) + 99) // 100)
    W = [F(w, scale) for w in raw]
    degree = [
        sum((int(a) - alpha * int(b)) * w for a, b, w in zip(arow, brow, W)) / 120
        for arow, brow in zip(O, K)
    ]
    scores = [1 + d for d in degree]
    saved = []
    for q, (meta, V) in zip(Q, blocks, strict=True):
        M, den, (L, D) = round_pd(q)
        totals = (V * np.array(M, dtype=object)).sum(axis=(1, 2))
        coeff = [F(int(z), 120 * den) for z in totals]
        scores = [x + c for x, c in zip(scores, coeff)]
        saved.append(dict(meta, Q=M, scale=den, L=L, D=D, coeff=list(map(str, coeff))))
    z = max(scores)
    if z >= 1:
        raise ValueError("No exact contradiction after rounding")
    print("exact threshold", alpha, "margin", 1 - z, flush=True)
    return dict(
        problem="ch",
        n=5,
        bound=str(alpha),
        hosts=H,
        blocks=saved,
        rooted=U,
        weights=list(map(str, W)),
        degree=list(map(str, degree)),
        z=str(z),
        slack=[str(z - v) for v in scores],
    )


if __name__ == "__main__":
    data = design()
    alpha = F(344359, 10**6)
    Q, w, _ = optimize(data, alpha)
    cert = project(data, alpha, Q, w)
    Path("certificates/ch_5.json").write_text(json.dumps(cert, separators=(",", ":")) + "\n")
