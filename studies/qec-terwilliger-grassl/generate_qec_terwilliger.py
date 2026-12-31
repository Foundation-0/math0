"""CPU discovery only. All results are checked independently after rounding."""

import os

os.environ.update(
    CUDA_VISIBLE_DEVICES="", WEIGHTS="0", OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1"
)
import sys
import json
from pathlib import Path
from math import comb, sqrt, isqrt
from fractions import Fraction as Q

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import verify_qec_terwilliger as v


def sdp(
    n,
    K,
    d,
    mode="all",
    add=False,
    verbose=False,
    power=2,
    repair=True,
    split=False,
):
    import numpy as np
    import scipy.sparse as sp
    import clarabel as cl

    V, A, active, eq, pos, blocks = v.moment(n, K, d, mode, split, add)
    free = sorted(active - {A[0]})
    print("search", n, K, d, mode, add, len(free), flush=True)
    dim = len(free)
    col = {o: i for i, o in enumerate(free)}
    typ = 1 / (K * 2**n)
    scale = {o: typ if o in A else typ**power for o in free}
    scale[A[0]] = 1
    rr, cc, dd, rhs = [], [], [], []

    def push(row, mul):
        for o, x in row.items():
            if o != A[0] and x:
                rr.append(len(rhs))
                cc.append(col[o])
                dd.append(-x * mul * scale[o])
        rhs.append(row.get(A[0], 0) * mul)

    lin = []
    for group in (eq, pos):
        for name, row in group.items():
            norm = max([abs(c) * scale[o] for o, c in row.items()] + [1.0e-30])
            push(row, 1 / norm)
            lin.append((name, 1 / norm))
    if add:
        for o in free:
            push({o: 1}, 1 / scale[o])
    cones = [cl.ZeroConeT(len(eq)), cl.NonnegativeConeT(len(rhs) - len(eq))]
    off = len(rhs)
    maps = []
    for key, (idx, entries) in blocks.items():
        diag = [
            1 / sqrt(max(abs(x) * scale[o] for o, x in entries[i, i].items()))
            for i in idx
        ]
        cones.append(cl.PSDTriangleConeT(len(idx)))
        for j, b in enumerate(idx):
            for i, a in enumerate(idx[: j + 1]):
                u = diag[i] * diag[j]
                push(entries.get((a, b), {}), u if i == j else sqrt(2) * u)
                maps.append((key, i, j, u if i == j else u / sqrt(2)))
    mat = sp.csc_matrix((dd, (rr, cc)), shape=(len(rhs), dim))
    st = cl.DefaultSettings()
    st.verbose = verbose
    st.max_threads = 1
    st.max_iter = 120
    st.tol_infeas_abs = st.tol_infeas_rel = 1.0e-10
    sol = cl.DefaultSolver(
        sp.csc_matrix((dim, dim)), np.zeros(dim), mat, np.array(rhs), cones, st
    ).solve()
    print(sol.status, sol.iterations, sol.solve_time, flush=True)
    if "Solved" in str(sol.status):
        return
    den = 10**45
    out = {
        "linear": {
            k: round(den * y * f) if k in eq else max(0, round(den * y * f))
            for (k, f), y in zip(lin, sol.z)
        },
        "psd": {k: [[0] * len(ix) for i in ix] for k, (ix, _) in blocks.items()},
    }
    for (key, i, j, m), y in zip(maps, sol.z[off:]):
        B = out["psd"][key]
        B[i][j] = B[j][i] = round(m * den * y)

    def residual():
        coeff = {o: 0 for o in active}
        for key, y in out["linear"].items():
            for o, c in (eq | pos)[key].items():
                coeff[o] += y * c
        for key, (idx, entries) in blocks.items():
            for (a, b), row in entries.items():
                y = out["psd"][key][idx.index(a)][idx.index(b)]
                for o, c in row.items():
                    coeff[o] += y * c * (1 + (a != b))
        return coeff

    if not add and repair:
        import scipy.linalg as la

        # Project back onto the affine dual constraints. Work in cone coordinates.
        T = sp.vstack([mat[: len(eq)], mat[off:]]).T.toarray()
        norms = np.linalg.norm(T, axis=1)
        T /= norms[:, None]
        gram = T @ T.T
        chol = la.cho_factor(gram)
        for _ in range(3):
            R = residual()
            e = np.array([R[o] / den * scale[o] for o in free]) / norms
            dz = T.T @ la.cho_solve(chol, e)
            for (key, f), y in zip(lin, dz[: len(eq)]):
                out["linear"][key] += round(den * y * f)
            for (key, i, j, m), y in zip(maps, dz[len(eq) :]):
                B = out["psd"][key]
                B[i][j] += round(den * m * y)
                B[j][i] = B[i][j]
        # Conjugated identity padding must leave all off-shell coefficients zero.
        # For each block identity, the primal entries still contain off-shell
        # moments. Instead add one global multiple of trace(Gamma).
    slack = 0
    for key, B in out["psd"].items():
        r, s = map(int, key.split("."))
        idx = blocks[key][0]
        mult = 2**r * comb(n, r) * (comb(n - r, s) - (comb(n - r, s - 1) if s else 0))
        h = [blocks[key][1][i, i][A[i]] for i in idx]
        try:
            v.fracfree(B)
        except ValueError:
            if add:
                shift = 1
                while True:
                    for i, row in enumerate(B):
                        row[i] += shift
                    try:
                        v.fracfree(B)
                        break
                    except ValueError:
                        shift *= 10
            else:
                factors = np.sqrt(np.array(h) / mult)
                D = np.array(B, dtype=float) / den * factors[:, None] * factors[None, :]
                slack = max(slack, -np.linalg.eigvalsh(D)[0])
    if not add and slack:
        shift = slack * 1.01
        for key, B in out["psd"].items():
            r, s = map(int, key.split("."))
            idx = blocks[key][0]
            mult = (
                2**r * comb(n, r) * (comb(n - r, s) - (comb(n - r, s - 1) if s else 0))
            )
            for i, a in enumerate(idx):
                B[i][i] += round(den * shift * mult / blocks[key][1][a, a][A[a]])
        out["linear"]["D0"] -= round(den * shift / K)
        print("padding", shift * 2**n / K)
    coeff = residual()
    gap = Q(-coeff.pop(A[0]))
    print("constant", float(gap / den))
    for o, c in coeff.items():
        if c < 0 and (add or o in A):
            continue
        a, b, e, h = o
        x, y, _ = sorted([V[a + b + h], V[a + e + h], V[b + e + h]], reverse=True)
        gap -= abs(c) * min(Q(1), Q(2**n, K * isqrt(x * y)))
    print("margin", float(gap / den), flush=True)
    if gap > 0:
        out["margin"] = [gap.numerator, gap.denominator]
        v.check_moment(n, K, d, mode, out, add, split)
        return out


def basic(mat, target, free):
    # Solve columns * y = target. Recover the selected basis over Q.
    import numpy as np
    from scipy.optimize import linprog
    from math import gcd, lcm

    a = np.array(mat, dtype=float)
    a /= np.maximum(abs(a).max(axis=1), 1)[:, None]
    s = np.maximum(abs(a).max(axis=0), 1.0e-22)
    result = linprog(
        [0] * len(mat),
        A_eq=(a / s).T,
        b_eq=np.array(target) / s,
        bounds=[(None, None)] * free + [(0, None)] * (len(mat) - free),
        method="highs-ds",
        options={"primal_feasibility_tolerance": 1.0e-9},
    )
    if result.x is None:
        return
    basis = [i for i, x in enumerate(result.x) if x != 0]
    A = [[mat[i][j] for i in basis] + [t] for j, t in enumerate(target)]
    for i in range(len(basis)):
        j = next((k for k in range(i, len(A)) if A[k][i]), None)
        if j is None:
            return
        A[i], A[j] = A[j], A[i]
        for j in range(i + 1, len(A)):
            if A[j][i]:
                row = [A[i][i] * x - A[j][i] * y for x, y in zip(A[j], A[i])]
                g = gcd(*row) or 1
                A[j] = [x // g for x in row]
    if any(row[-1] for row in A[len(basis) :]):
        return
    sol = [Q(0)] * len(mat)
    for i in reversed(range(len(basis))):
        sol[basis[i]] = Q(
            A[i][-1] - sum(A[i][j] * sol[basis[j]] for j in range(i + 1, len(basis))),
            A[i][i],
        )
    if any(x < 0 for x in sol[free:]):
        return
    m = lcm(*(x.denominator for x in sol))
    return [int(m * x) for x in sol]


def dual(model):
    eq, pos = model
    R = eq | pos
    n = len(next(iter(R.values())))
    mat = list(R.values()) + [[int(i == j) for j in range(n)] for i in range(1, n)]
    y = basic(mat, [-1] + [0] * (n - 1), len(eq))
    if y:
        p = {k: t for k, t in zip(R, y) if t}
        v.farkas(model, p)
        return p


def primal(model):
    eq, pos = model
    R = eq | pos
    n = len(next(iter(R.values())))
    mat = [list(c) for c in zip(*R.values())]
    mat += [[-int(i == k) for i in R] for k in pos]
    # Apply left scaling for the high-weight rows before choosing a basis.
    sol = basic(mat[1:], [-x for x in mat[0]], 0)
    if sol:
        # Recover scale using a nonzero right hand side.
        j = next(i for i, t in enumerate(mat[0]) if t)
        u = -sum(x * r[j] for x, r in zip(sol, mat[1:])) // mat[0][j]
        x = [u] + sol[: n - 1]
        v.feasible(model, x)
        return x


def cells():
    table = json.loads((ROOT / "grassl.json").read_bytes())
    for m, L in sorted(table["distance"].items(), key=lambda x: int(x[0])):
        for d in range(3, 8):
            lo, hi = [
                max((k for k, p in enumerate(L) if p[j] >= d), default=-1)
                for j in (0, 1)
            ]
            if hi >= 0:
                yield int(m), d, lo, hi


def point(n, K, d, mode="all"):
    eq, pos = v.lp(n, K, d, mode)
    for j in (d, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, n):
        x = primal((eq, {s: r for s, r in pos.items() if s == "I" or int(s[1:]) <= j}))
        if x:
            try:
                v.feasible((eq, pos), x)
                return x
            except ValueError:
                pass
    if K == 1:
        for j in range(n + 1):
            for h in range(n + 1):
                x = primal(
                    (
                        {
                            s: r
                            for s, r in eq.items()
                            if s.startswith("P") or int(s[1:]) <= j
                        },
                        {s: r for s, r in pos.items() if int(s[1:]) <= h},
                    )
                )
                if x:
                    try:
                        v.feasible((eq, pos), x)
                        return x
                    except ValueError:
                        pass


def ceiling(n, d, h):
    a, b = 1, 2 ** (h + 2)
    while a + 1 < b:
        K = (a + b) // 2
        if dual(v.lp(n, K, d, "all")):
            b = K
        else:
            a = K
    y = dual(v.lp(n, b, d, "all"))
    x = point(n, a, d)
    return b, y, x


LIMITS = {
    (14, 3, 5): {
        "a1": 0,
        "a3": 0,
        "t0": 1,
        "a2": 2,
        "a5": 2,
        "t1": 2,
        "t2": 2,
        "a4": 3,
        "a6": 13,
    },
    (15, 7, 4): {
        "a1": 0,
        "a2": 0,
        "a3": 0,
        "a4": 0,
        "a5": 0,
        "t0": 0,
        "a6": 1,
        "a7": 2,
        "t1": 2,
        "a8": 6,
        "a9": 14,
    },
    (16, 5, 5): {
        "a1": 0,
        "a3": 0,
        "t1": 0,
        "a2": 1,
        "a5": 1,
        "t0": 1,
        "a4": 2,
        "t2": 5,
        "a7": 7,
        "t3": 7,
        "a6": 8,
    },
    (19, 13, 3): {
        **{"a" + str(i): 0 for i in list(range(1, 12)) + [18, 19]},
        "t0": 0,
        "t1": 3,
        "a12": 1,
    },
}


def box(n, k, d, mode):
    import math

    limits = LIMITS[n, k, d]
    z = dict(limits=limits, bounds={}, candidates=[], refutations=[])
    for label, model in v.box_rows(n, k, d, limits):
        if label:
            z["bounds"][label] = dual(model)
            if not z["bounds"][label]:
                raise ValueError(("no bound", n, label))
        else:
            rows, _ = model
    N = n + 1
    mat = [
        list(map(Q, row)) + [Q(int(i == j)) for j in range(N)]
        for i, row in enumerate(rows)
    ]
    for i in range(N):
        j = next(t for t in range(i, N) if mat[t][i])
        mat[i], mat[j] = mat[j], mat[i]
        mat[i] = [x / mat[i][i] for x in mat[i]]
        for j in range(N):
            if j != i:
                mat[j] = [a - mat[j][i] * b for a, b in zip(mat[j], mat[i])]
    m = math.lcm(*(a.denominator for row in mat for a in row))
    z["denominator"] = m
    z["inverse"] = [[int(a * m) for a in row[N:]] for row in mat]
    z["candidates"] = v.enumerate_box(n, k, d, mode, z)
    z["refutations"] = [
        dual(v.reference(n, k, d, a, 4)) if n == 16 else "packing"
        for a in z["candidates"]
    ]
    print("enumerators", n, k, len(z["candidates"]), flush=True)
    v.check_box(n, k, d, mode, z)
    return z


# Tuples are n, K, d. Do not issue a second proof for a #509 exclusion.
PREVIOUS = {
    (4, 1, 3),
    (5, 3, 3),
    (6, 3, 3),
    (7, 4, 3),
    (8, 9, 3),
    (8, 10, 3),
    (9, 14, 3),
    (10, 25, 3),
    (11, 54, 3),
    (6, 2, 4),
    (7, 1, 4),
    (7, 2, 4),
    (10, 5, 4),
    (10, 6, 4),
    (11, 8, 4),
    (12, 3, 5),
}
# n, K, d, mode, additive, power for scaling orbit variables, split Fourier rows
TARGETS = [
    (11, 43, 3, "all", False, 1.5, False),
    (13, 1, 6, "all", False, 1.5, False),
    (14, 10, 5, "all", False, 1.5, False),
    (14, 296, 3, "all", False, 1.85, True),
    (15, 139, 4, "all", False, 1.75, False),
    (16, 1171, 3, "all", False, 1.75, False),
    (17, 60, 5, "all", False, 1.85, False),
    (18, 922, 4, "all", False, 1.85, True),
    (19, 250, 5, "all", False, 1.85, True),
    (19, 1, 8, "all", False, 1.5, False),
    (16, 256, 4, "all", True, 1.8, False),
    (17, 64, 5, "all", True, 1.5, False),
    (17, 64, 5, "pure", True, 2, False),
    (18, 4096, 3, "all", True, 1.8, False),
    (6, 2, 3, "pure", True, 1.8, False),
]


def generate(destination):
    if destination.exists() and any(destination.iterdir()):
        raise ValueError("use a fresh output directory")
    target = destination / "certificates"
    target.mkdir(parents=True, exist_ok=True)
    data = (ROOT / "grassl.json").read_bytes()
    (destination / "grassl.json").write_bytes(data)
    checks = json.loads(data)["checks"]
    manifest = {"grassl": v.digest(data), "records": []}

    def write(n, K, d, kind, proof, mode="all", scope="general_quantum"):
        if kind != "witness" and (n, K, d) in PREVIOUS and kind not in ("ame3", "ame4"):
            raise ValueError("overlap")
        meta = v.describe(n, K, d, scope, kind, mode)
        cert = meta | {"proof": proof}
        f = target / (meta["id"] + ".json")
        if f.exists():
            raise ValueError("duplicate")
        v.check(cert, meta)
        raw = v.canonical(cert)
        f.write_bytes(raw)
        manifest["records"].append(dict(meta=meta, sha256=v.digest(raw)))

    for n, d, l, h in cells():
        rows = checks[f"{n}_{l}_{d}"]
        m = v.witness(n, l, d, rows)
        write(n, 1 << l, d, "witness", dict(rows=rows, minS=m), scope="stabilizer")
        b, y, x = ceiling(n, d, h)
        if (n, b, d) not in PREVIOUS:
            write(n, b, d, "lp", dict(dual=y, below=x))
        for k in range(l + 1, h + 1):
            K = 1 << k
            write(n, K, d, "point", point(n, K, d))
            write(
                n,
                K,
                d,
                "css",
                [dual(v.css(n, k, d, r)) for r in range((n - k) // 2 + 1)],
                "css",
                "stabilizer",
            )
            z = dual(v.lp(n, K, d, "impure"))
            if z:
                write(n, K, d, "impurity", z, "impure", "stabilizer")
    for name, rows in checks.items():
        n, k, d = map(int, name.split("_"))
        if k == 0 and not (target / f"s{n:02}_1_{d}_witness_all.json").exists():
            write(n, 1, d, "witness", dict(rows=rows, minS=d), scope="stabilizer")
    for D, ns in [
        (2, range(13, 26)),
        (3, [12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]),
        (4, [16, 20, 24, 25]),
    ]:
        for n in ns:
            if D == 2 and n in (14, 16):
                continue
            a, t = min(
                (
                    sum(
                        (-1) ** i
                        * comb(t, i)
                        * comb(n - t, j)
                        * D ** (n // 2 - min(i + j, n - i - j))
                        for i in range(t + 1)
                        for j in range(n + 1 - t)
                    ),
                    t,
                )
                for t in range(n + 1)
            )
            write(n, 1, 1 + n // 2, "ame" + str(D), dict(minus=t, scaled=a))
    for n, d in [
        (8, 5),
        (9, 5),
        (10, 5),
        (11, 6),
        (12, 7),
        (14, 7),
        (15, 7),
        (16, 7),
        (17, 8),
        (18, 9),
    ]:
        write(n, 1, d, "lp", dict(dual=dual(v.lp(n, 1, d, "all"))))
    for n, k, d in LIMITS:
        mode = "impure" if n == 16 else "all"
        write(n, 1 << k, d, "box", box(n, k, d, mode), mode, "stabilizer")
    for n, K, d, mode, add, p, split in TARGETS:
        scope = (
            ("pure_stabilizer" if mode == "pure" else "stabilizer")
            if add
            else "general_quantum"
        )
        z = sdp(n, K, d, mode, add, power=p, split=split, repair=n not in (11, 13))
        if not z:
            raise ValueError(("no exact SDP dual", n, K, d, mode))
        write(
            n,
            K,
            d,
            "split" if split else "sdp",
            dict(dual=z, point=point(n, K, d, mode)),
            mode,
            scope,
        )
    raw = v.canonical(manifest)
    (destination / "manifest.json").write_bytes(raw)
    print("checked", len(manifest["records"]), "manifest", v.digest(raw))


if __name__ == "__main__":
    generate(Path(sys.argv[1]))
