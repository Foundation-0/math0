#!/usr/bin/env python3
"""Exact R4 verifier for 16-pt Walsh-Hadamard, Cholesky/GPTQ error diffusion,
and closed-form Leave-One-Out (LOO) Ridge Gram-inverse shortcut.

Pure Python stdlib (int and fractions.Fraction only, zero floats, zero bare asserts).
Deterministic across python3 -I -B, -I -O -B, and -I -B -W error.
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import sys


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"CHECK_FAILED: {msg}")


def wht16(v: list[int]) -> list[int]:
    a = list(v)
    for step in (1, 2, 4, 8):
        for start in range(0, 16, 2 * step):
            for k in range(step):
                x = a[start + k]
                y = a[start + k + step]
                a[start + k] = x + y
                a[start + k + step] = x - y
    return a


def solve_linear_exact(mat: list[list[Fraction]], rhs: list[Fraction]) -> list[Fraction]:
    """Exact rational Gauss-Jordan solver."""
    n = len(rhs)
    aug = [list(mat[i]) + [rhs[i]] for i in range(n)]
    for col in range(n):
        piv = col
        while piv < n and aug[piv][col] == 0:
            piv += 1
        require(piv < n, "singular matrix")
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [x / pv for x in aug[col]]
        for row in range(n):
            if row != col and aug[row][col] != 0:
                fac = aug[row][col]
                aug[row] = [aug[row][j] - fac * aug[col][j] for j in range(n + 1)]
    return [aug[i][n] for i in range(n)]


def main() -> int:
    # 1. Exact 16-pt WHT involution, Parseval, and inner-product checks on 8 deterministic vectors
    test_vecs = [
        [i + 1 for i in range(16)],
        [((-1) ** i) * (2 * i + 3) for i in range(16)],
        [(i * i - 7 * i + 5) for i in range(16)],
        [1 if i == 0 else 0 for i in range(16)],
        [1 if i == 5 else 0 for i in range(16)],
        [1 if i == 11 else 0 for i in range(16)],
        [1 if i == 15 else 0 for i in range(16)],
        [3 * (i % 5) - 4 for i in range(16)],
    ]
    for u in test_vecs:
        wu = wht16(u)
        wwu = wht16(wu)
        require(wwu == [16 * x for x in u], "WHT16 involution failed")
        require(sum(x * x for x in wu) == 16 * sum(x * x for x in u), "WHT16 Parseval failed")
    for idx in range(len(test_vecs) - 1):
        u, v = test_vecs[idx], test_vecs[idx + 1]
        duv = sum(a * b for a, b in zip(u, v))
        dwuv = sum(a * b for a, b in zip(wht16(u), wht16(v)))
        require(dwuv == 16 * duv, "WHT16 inner product failed")

    # 2. Exact 3x3 Cholesky/GPTQ backward error diffusion vs naive scalar rounding
    L = [
        [Fraction(3), Fraction(0), Fraction(0)],
        [Fraction(2), Fraction(5), Fraction(0)],
        [Fraction(-4), Fraction(3), Fraction(2)],
    ]
    # H = L L^T
    H = [
        [sum(L[i][k] * L[j][k] for k in range(3)) for j in range(3)]
        for i in range(3)
    ]
    d3 = Fraction(1, 4)
    # Naive rounding of coordinate 3 only: e_naive = (0, 0, d3)
    e_naive = [Fraction(0), Fraction(0), d3]
    loss_naive = sum(e_naive[i] * H[i][j] * e_naive[j] for i in range(3) for j in range(3))
    # Backward Cholesky compensation solving L^T e = (0, 0, L[2][2] * d3)
    e2 = -(L[2][1] / L[1][1]) * d3
    e1 = -(L[1][0] * e2 + L[2][0] * d3) / L[0][0]
    e_gptq = [e1, e2, d3]
    loss_gptq = sum(e_gptq[i] * H[i][j] * e_gptq[j] for i in range(3) for j in range(3))
    expected_gptq = (L[2][2] * d3) ** 2
    require(loss_gptq == expected_gptq, "GPTQ exact loss identity failed")
    require(loss_gptq < loss_naive, "GPTQ should strictly beat naive rounding")
    gptq_ratio = loss_naive / loss_gptq

    # 3. Exact closed-form LOO Ridge shortcut vs brute-force N separate matrix inversions (N = 6)
    X = [
        [Fraction(1), Fraction(2), Fraction(-1)],
        [Fraction(2), Fraction(-1), Fraction(3)],
        [Fraction(-1), Fraction(3), Fraction(2)],
        [Fraction(3), Fraction(1), Fraction(-2)],
        [Fraction(-2), Fraction(2), Fraction(1)],
        [Fraction(1), Fraction(-3), Fraction(2)],
    ]
    y = [Fraction(5), Fraction(-3), Fraction(7), Fraction(2), Fraction(-4), Fraction(6)]
    lam = Fraction(2)
    n = len(X)
    K = [[sum(X[i][d] * X[j][d] for d in range(3)) for j in range(n)] for i in range(n)]
    M = [[K[i][j] + (lam if i == j else Fraction(0)) for j in range(n)] for i in range(n)]

    alpha_full = solve_linear_exact(M, y)
    # Compute exact diagonal of M^{-1}
    minv_diag = []
    for i in range(n):
        ei = [Fraction(1) if j == i else Fraction(0) for j in range(n)]
        col = solve_linear_exact(M, ei)
        minv_diag.append(col[i])
    loo_shortcut = [alpha_full[i] / minv_diag[i] for i in range(n)]

    # Brute-force LOO: drop row/col i from M and solve (n-1)x(n-1) system for each i
    loo_bruteforce = []
    for i in range(n):
        idx = [j for j in range(n) if j != i]
        M_sub = [[M[r][c] for c in idx] for r in idx]
        y_sub = [y[r] for r in idx]
        a_sub = solve_linear_exact(M_sub, y_sub)
        pred_i = sum(K[i][idx[k]] * a_sub[k] for k in range(n - 1))
        loo_bruteforce.append(y[i] - pred_i)

    require(loo_shortcut == loo_bruteforce, "LOO shortcut != brute-force LOO")

    lines = [
        "=== HADAMARD-16 + CHOLESKY-GPTQ + EXACT LOO VERIFIER ===",
        f"wht16_vectors_checked={len(test_vecs)}",
        "wht16_involution_parseval_dot=EXACT_PASS",
        f"gptq_loss_naive={loss_naive}",
        f"gptq_loss_compensated={loss_gptq}",
        f"gptq_loss_reduction_ratio={gptq_ratio}",
        f"loo_n={n}",
        "loo_max_abs_diff=0",
        "loo_residuals=" + ",".join(str(r) for r in loo_shortcut),
    ]
    body = "\n".join(lines) + "\n"
    body_sha = hashlib.sha256(body.encode("utf-8")).hexdigest()[:16]
    sys.stdout.write(body)
    sys.stdout.write(f"body_sha256={body_sha}\nHADAMARD_CHOLESKY_LOO_R4_PASS\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
