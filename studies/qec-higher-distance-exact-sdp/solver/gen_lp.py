"""Solver side: exact-rational LP Farkas refutations and exact LP-feasible witnesses for ((n,K,d))_q.
Floats are used only to find candidate supports; every output is exact Fraction and re-checked exactly here
and again (independently) by verify_qec_higher_distance.py."""
import sys, json
from fractions import Fraction as Fr
from math import comb
import numpy as np
from scipy.optimize import linprog


def kraw(j, i, n, Q):
    return sum((-1) ** s * (Q - 1) ** (j - s) * comb(i, s) * comb(n - i, j - s) for s in range(j + 1))


def shadow(j, i, n, q):
    return sum(comb(i, s) * (-1) ** (i - s) * comb(n - i, j - s) * (q + 1) ** (j - s) * (q - 1) ** (n - i - j + s)
               for s in range(max(0, i + j - n), min(i, j) + 1))


def rows(n, K, d, q):
    """(kind, name, c[0..n]) : kind eq => sum c_i A_i = 0 ; ge => >= 0 ; A_0 = 1."""
    N = q ** n
    out = []
    for j in range(n + 1):
        c = [K * kraw(j, i, n, q * q) - (N if i == j else 0) for i in range(n + 1)]
        if j < d:
            out.append(('eq', f'KL{j}', c))
        elif K == 1:
            out.append(('eq', f'PS{j}', c))
        else:
            out.append(('ge', f'BA{j}', c))
    if K == 1:   # ((n,1,d)) is defined as a pure state: A_j = 0 for 1 <= j < d
        for j in range(1, d):
            out.append(('eq', f'PU{j}', [1 if i == j else 0 for i in range(n + 1)]))
    for j in range(n + 1):
        out.append(('ge', f'SH{j}', [shadow(j, i, n, q) for i in range(n + 1)]))
    return out


def solve_exact(M, b, guess):
    """Solve M x = b exactly (Fractions); free variables set to rational rounding of guess. None if inconsistent."""
    m, k = len(M), len(M[0]) if M else 0
    A = [list(M[r]) + [b[r]] for r in range(m)]
    piv = []
    r = 0
    for c in range(k):
        p = next((i for i in range(r, m) if A[i][c] != 0), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        inv = 1 / A[r][c]
        A[r] = [x * inv for x in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[r])]
        piv.append(c)
        r += 1
        if r == m:
            break
    if any(all(x == 0 for x in A[i][:k]) and A[i][k] != 0 for i in range(m)):
        return None
    free = [c for c in range(k) if c not in piv]
    x = [Fr(0)] * k
    for c in free:
        x[c] = Fr(float(guess[c])).limit_denominator(10 ** 6)
    for i, c in enumerate(piv):
        x[c] = A[i][k] - sum(A[i][f] * x[f] for f in free)
    return x


def farkas(n, K, d, q):
    R = rows(n, K, d, q)
    m = len(R)
    nr = [max(abs(x) for x in c) or 1 for _, _, c in R]
    Mf = np.array([[x / nr[r] for x in R[r][2]] for r in range(m)], dtype=float)
    bounds = [(None, None) if R[r][0] == 'eq' else (0, None) for r in range(m)]
    cost = np.array([0.0 if R[r][0] == 'eq' else 1.0 for r in range(m)])
    res = linprog(cost, A_ub=Mf[:, 1:].T, b_ub=np.zeros(n), A_eq=Mf[:, :1].T, b_eq=[-1.0], bounds=bounds, method='highs')
    if res.status != 0:
        return None
    w = res.x / np.array(nr)
    col = [sum(w[r] * R[r][2][i] for r in range(m)) for i in range(n + 1)]
    scale = max(abs(x) for x in col[1:] + [1.0])
    for tol in (1e-9, 1e-7, 1e-5, 1e-11):
        active = [r for r in range(m) if R[r][0] == 'eq' or w[r] > tol * max(abs(w))]
        tight = [i for i in range(1, n + 1) if col[i] > -tol * scale]
        M = [[Fr(R[r][2][i]) for r in active] for i in tight] + [[Fr(R[r][2][0]) for r in active]]
        b = [Fr(0)] * len(tight) + [Fr(-1)]
        x = solve_exact(M, b, [w[r] for r in active])
        if x is None:
            continue
        y = {R[r][1]: x[k] for k, r in enumerate(active) if x[k] != 0}
        if check_farkas(n, K, d, q, y):
            return y
    return None


def check_farkas(n, K, d, q, y):
    R = {name: (kind, c) for kind, name, c in rows(n, K, d, q)}
    tot = [Fr(0)] * (n + 1)
    for name, v in y.items():
        kind, c = R[name]
        if kind == 'ge' and v < 0:
            return False
        for i in range(n + 1):
            tot[i] += v * c[i]
    return all(t <= 0 for t in tot[1:]) and tot[0] < 0


def feasible_point(n, K, d, q):
    R = rows(n, K, d, q)
    Aeq, beq, Aub, bub = [], [], [], []
    for kind, name, c in R:
        s = max(abs(x) for x in c) or 1
        lhs = [x / s for x in c[1:]]
        if kind == 'eq':
            Aeq.append(lhs); beq.append(-c[0] / s)
        else:
            Aub.append([-x for x in lhs]); bub.append(c[0] / s)
    objs = [np.zeros(n)] + [sg * np.eye(n)[k] for k in range(n) for sg in (-1, 1)]
    for cost in objs:
        res = linprog(cost, A_ub=Aub or None, b_ub=bub or None, A_eq=Aeq, b_eq=beq, bounds=[(0, None)] * n, method='highs-ds')
        if res.status != 0:
            if res.status == 2:
                return None
            continue
        xf = res.x
        for tol in (1e-12, 1e-10, 1e-9, 1e-8, 1e-7, 1e-6):
            eqs = []
            for kind, name, c in R:
                val = c[0] + sum(c[i] * xf[i - 1] for i in range(1, n + 1))
                if kind == 'eq' or abs(val) <= tol * max(abs(x) for x in c):
                    eqs.append(([Fr(x) for x in c[1:]], Fr(-c[0])))
            for i in range(n):
                if xf[i] <= tol:
                    e = [Fr(0)] * n; e[i] = Fr(1); eqs.append((e, Fr(0)))
            x = solve_exact([e for e, _ in eqs], [b for _, b in eqs], xf)
            if x is not None and check_point(n, K, d, q, [Fr(1)] + x):
                return [Fr(1)] + x
    return None


def check_point(n, K, d, q, A):
    if A[0] != 1 or any(a < 0 for a in A):
        return False
    for kind, name, c in rows(n, K, d, q):
        v = sum(c[i] * A[i] for i in range(n + 1))
        if (kind == 'eq' and v != 0) or (kind == 'ge' and v < 0):
            return False
    return True


S = lambda x: f"{x.numerator}/{x.denominator}" if x.denominator != 1 else str(x.numerator)

if __name__ == '__main__':
    mode = sys.argv[1]
    q, n, K, d = map(int, sys.argv[2:6])
    if mode == 'farkas':
        y = farkas(n, K, d, q)
        print(json.dumps(None if y is None else {k: S(v) for k, v in y.items()}))
    else:
        A = feasible_point(n, K, d, q)
        print(json.dumps(None if A is None else [S(a) for a in A]))
