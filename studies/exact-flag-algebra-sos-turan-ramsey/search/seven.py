"""Seven-vertex K4-minus search using types of orders 1, 3 and 5.
Project the S3 action onto smaller flag subspaces, then use cutting planes.
Only final full-host coefficients are used in the proof.
"""

from flags import np, hosts, objective, part, perm, apply, solve, blocks
from project import finish, round_pd
from scipy.sparse import csr_matrix
from flags import edges, choose, cache, enc
from itertools import product


@cache
def support(n):
    # All n-point samples of the iterated six-part extremal construction
    if n <= 2:
        return [0]
    base = 242467
    samples = set()
    for k in range(2, min(6, n) + 1):
        for ids in choose(range(6), k):
            for splits in choose(range(1, n), k - 1):
                parts = [list(range(a, b)) for a, b in zip((0,) + splits, splits + (n,))]
                cross = enc(
                    n,
                    3,
                    [
                        e
                        for i, j, l in edges(k, 3)
                        if base >> edges(6, 3).index((ids[i], ids[j], ids[l])) & 1
                        for e in product(parts[i], parts[j], parts[l])
                    ],
                )
                inn = [
                    [
                        enc(
                            n,
                            3,
                            [
                                tuple(p[t] for t in e)
                                for j, e in enumerate(edges(len(p), 3))
                                if g >> j & 1
                            ],
                        )
                        for g in support(len(p))
                    ]
                    for p in parts
                ]
                for u in product(*inn):
                    samples.add(cross + sum(u))
    return sorted(set(apply(list(samples), part(n, 3, list(perm(range(n))))).min(axis=1).tolist()))


def split(b):
    fl = b["flags"]
    P = [p + q for p in perm(range(3)) for q in perm((3, 4))]
    maps = apply(fl, part(5, 3, P)).reshape(len(fl), 6, 2).min(axis=2)
    I = np.searchsorted(fl, maps)
    U = np.eye(len(fl), dtype=np.int32)[I]
    for row in (
        U.sum(1),
        U[:, [0, 3, 4]].sum(1) - U[:, [1, 2, 5]].sum(1),
        3 * (U[:, 0] + U[:, 1]) - U.sum(1),
    ):
        X = []
        for a in row:
            if np.linalg.matrix_rank(X + [a]) > len(X):
                X.append(a)
        if X:
            X = np.array(X)
            X //= np.gcd.reduce(X, axis=1)[:, None]
            yield dict(b, basis=X.tolist())


def encode(n, b):
    X = csr_matrix(b.get("basis", np.eye(len(b["flags"]), dtype=np.int32)), dtype=np.int32)
    sz = X.shape[1]
    M = csr_matrix(
        (np.ones(len(b["row"]), np.int32), (b["row"], b["i"] * sz + b["j"])), shape=(n, sz * sz)
    )
    from scipy.sparse import kron

    return (M @ kron(X.T, X.T, format="csr")).toarray().reshape(n, X.shape[0], X.shape[0])


def model():
    H = hosts(7, 3, "minus")
    y = objective(H, 7, 3, "minus")
    B = list(blocks(H, 7, 3, 1, 4))
    for b in blocks(H, 7, 3, 3, 5):
        B.extend(split(b))
    for b in blocks(H, 7, 3, 5, 6):
        # Constant, pair incidences, small nonlinear link statistics.
        e = [i for i, edge in enumerate(edges(6, 3)) if 5 in edge]
        fl = b["flags"]
        A = np.array([[(h >> j) & 1 for h in fl] for j in e])
        rows = [np.ones(len(fl), int), *A]
        rows.extend((A.sum(0) == k).astype(int) for k in (0, 1, 2, 3, 4))
        X = []
        for row in rows:
            if np.linalg.matrix_rank(X + [row]) > len(X):
                X.append(row)
        b["basis"] = np.array(X).tolist()
        B.append(b)
    n = len(H)
    Z = [encode(n, b) for b in B]
    print(n, [A.shape for A in Z], flush=True)
    return H, y, B, Z


def main():
    H, y, B, Z = model()
    n = len(H)
    vals = np.array(y, float)
    pick = np.argsort(vals)[-85:].tolist()
    pick += np.random.default_rng(61).choice(n, 65, replace=False).tolist()
    base = [H.index(g) for g in support(7)]
    pick += base
    prev = 1
    best = None
    for turn in range(35):
        pick = sorted(set(pick))
        print(turn, len(pick), flush=True)
        qs = solve(
            pick,
            [y[i] for i in pick],
            1,
            [dict(b, explicit=A[pick]) for b, A in zip(B, Z)],
            penalty=max(1e-9, 1e-5 * 0.5**turn),
        )
        u = vals.copy()
        for A, b, q in zip(Z, B, qs):
            u += np.einsum("ijk,jk->i", A, q) / b["denom"]
        gap = u.max() - u[pick].max()
        print("all-host worst", u.max(), "gap", gap, flush=True)
        if u.max() < prev:
            best = qs
            prev = u.max()
        if gap < 1e-8 and turn >= 9:
            break
        pick = base + [i for i in pick if u[i] >= u[pick].max() - 0.00001]
        seen = set(pick)
        pick += [i for i in np.argsort(-u) if i not in seen and u[i] > u[pick].max() + 1e-9][:90]

    if best is None:
        raise RuntimeError("No useful candidate found")
    finish("minus", 7, H, y, 1, B, [round_pd(q) for q in best])


if __name__ == "__main__":
    main()
