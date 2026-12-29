"""Project numerical SDPs to exact strict LDL certificates.
Run from repository root with python search/project.py <problem> <order>.
"""

from flags import design, solve, setup, F, np, Path, sys
from math import lcm
from itertools import combinations_with_replacement
import json


def ldl(M, den):
    """Bareiss elimination on an integer numerator matrix."""
    A = [row[:] for row in M]
    L = [[F(0)] * len(A) for row in A]
    D = []
    prev = 1
    for k, row in enumerate(A):
        p = row[k]
        if p <= 0:
            return None
        D.append(F(p, prev * den))
        L[k][k] = F(1)
        for i in range(k + 1, len(A)):
            L[i][k] = F(row[i], p)
            for j in range(i, len(A)):
                A[i][j] = (p * A[i][j] - row[i] * row[j]) // prev
        prev = p
    return [[str(x) for x in row[: i + 1]] for i, row in enumerate(L)], list(map(str, D))


def round_pd(q):
    den = 10**11
    v = np.rint((q + q.T) * (den / 2)).astype(np.int64).tolist()
    shift = 0
    while True:
        M = [[x + shift * (i == j) for j, x in enumerate(row)] for i, row in enumerate(v)]
        factor = ldl(M, den)
        if factor:
            return M, den, factor
        shift = 2 * shift if shift else 1


def rref(rows, n):
    piv = []
    for k in range(n):
        t = len(piv)
        j = next((i for i in range(t, len(rows)) if rows[i][k]), None)
        if j is None:
            continue
        rows[t], rows[j] = rows[j], rows[t]
        rows[t] = [a / rows[t][k] for a in rows[t]]
        for i in range(len(rows)):
            if i != t and rows[i][k]:
                rows[i] = [u - rows[i][k] * v for u, v in zip(rows[i], rows[t])]
        piv.append(k)
    if any(row[-1] for row in rows[len(piv) :]):
        raise ValueError("inconsistent")
    return piv


def project_sharp(H, y, B, Q, c):
    """Infer the face by reconstructing a rational basis of the row space,
    then solve the active coefficient constraints exactly."""
    vals = np.array(y, float)
    x = []
    for b, q in zip(B, Q):
        vals += (setup(H, b) * q).sum((1, 2)) / b["denom"]
        J = []
        for j in range(len(q)):
            T = J + [j]
            if np.linalg.eigvalsh(q[np.ix_(T, T)])[0] > 0.00001:
                J = T
        a = q[np.ix_(J, J)]
        E = np.linalg.solve(a, q[J, :])
        rows = [[F(float(w)).limit_denominator(70) for w in z] for z in E]
        d = [lcm(*(u.denominator for u in row)) for row in rows]
        b["basis"] = [[int(w * h) for w in row] for row, h in zip(rows, d)]
        x.extend(
            F(round(float(a[i, j] / d[i] / d[j]) * 1000000), 1000000)
            for i, j in combinations_with_replacement(range(len(J)), 2)
        )
    active = np.where(abs(vals - float(c)) < 1e-6)[0].tolist()
    A = [setup(H, b) for b in B]
    rows = []
    for h in active:
        row = [
            F(int(z[h, i, j]) * (1 + (i != j)), b["denom"])
            for b, z in zip(B, A)
            for i, j in combinations_with_replacement(range(len(b["basis"])), 2)
        ]
        rows.append(row + [c - y[h]])
    piv = rref(rows, len(x))
    for j, row in zip(piv, rows):
        x[j] = row[-1] - sum(a * w for i, (a, w) in enumerate(zip(row, x)) if i != j)
    it = iter(x)
    result = []
    for b in B:
        d = len(b["basis"])
        q = [[None] * d for _ in range(d)]
        for i, j in combinations_with_replacement(range(d), 2):
            q[i][j] = q[j][i] = next(it)
        den = lcm(*(w.denominator for line in q for w in line))
        M = [[int(w * den) for w in line] for line in q]
        result.append((M, den, ldl(M, den)))
    return result


def finish(prob, n, H, y, sgn, B, R):
    val = [sgn * a for a in y]
    out = []
    for b, (M, den, (L, D)) in zip(B, R, strict=True):
        item = {key: b[key] for key in ("s", "t", "m", "flags", "denom", "basis") if key in b}
        item.update(Q=M, scale=den, L=L, D=D)
        # Integer matrix products and integer accumulation.
        W = np.array(M, dtype=object)
        if "basis" in b:
            X = np.array(b["basis"], dtype=object)
            W = X.T @ W @ X
        co = np.zeros(len(H), dtype=object)
        np.add.at(co, b["row"], W[b["i"], b["j"]])
        terms = [F(int(z), b["denom"] * den) for z in co]
        item["coeff"] = list(map(str, terms))
        val = [x + z for x, z in zip(val, terms)]
        out.append(item)
    z = max(val)
    c = sgn * z
    cert = dict(
        problem=prob, n=n, bound=str(c), hosts=H, blocks=out, slack=[str(z - x) for x in val]
    )
    if len(R) != len(out) or c <= 0 or c > 1:
        raise ValueError(("bad bound", c))
    print("exact", c, float(c), "tight", val.count(z), flush=True)
    path = Path("certificates") / f"{prob}_{n}.json"
    path.write_text(json.dumps(cert, separators=(",", ":")) + "\n")
    return c


def run(prob, n):
    if prob == "minus" and n == 7:
        from seven import main

        return main()
    H, y, sgn, B = design(prob, n)
    if prob == "f5" and n == 5:
        # Compress the projected solution to three one-dimensional forms.
        for b, k in zip(B, [[2, -7], [0, 1, -1, 0, 0, 0, 0], [0, 1, -1, 0]], strict=True):
            b["basis"] = [k]
        c = F(2, 9)
        R = [([[i]], j, ldl([[i]], j)) for i, j in [(1, 18), (3, 2), (3, 2)]]
    elif prob == "m3":
        B[0]["basis"] = [[1, -1]]
        R = [([[3]], 4, ldl([[3]], 4))]
    elif prob == "claw":
        B = B[:1]
        B[0]["basis"] = [[1, -1]]
        R = [([[1]], 2, ldl([[1]], 2))]
    else:
        Q = solve(H, y, sgn, B)
        if prob in ("pentagon", "f5"):
            c = F(24, 625) if prob == "pentagon" else F(2, 9)
            R = project_sharp(H, y, B, Q, c)
        else:
            R = [round_pd(q) for q in Q]
    c0 = finish(prob, n, H, y, sgn, B, R)
    if prob in ("pentagon", "f5") and c0 != c:
        raise ValueError("projection missed target")


if __name__ == "__main__":
    run(sys.argv[1], int(sys.argv[2]))
