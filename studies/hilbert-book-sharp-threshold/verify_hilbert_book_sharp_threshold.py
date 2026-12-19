#!/usr/bin/env python3
"""Exact-integer verification oracle for Hilbert-Book universal obstructions and
exact sharp thresholds r = 37 (matrix coercivity) and r = 42 (star-cone coercivity).

Zero bare assert statements; zero floating-point arithmetic; stdlib only.
Run under strict Python modes:
  python3 -I -B verify_hilbert_book_sharp_threshold.py
  python3 -I -O -B verify_hilbert_book_sharp_threshold.py
  python3 -I -B -W error verify_hilbert_book_sharp_threshold.py
"""
from __future__ import annotations

from fractions import Fraction as F
from math import isqrt


def check(ok: bool, msg: str = "verification failed") -> None:
    if not ok:
        raise ArithmeticError(msg)


def ceil_sqrt(n: int) -> int:
    s = isqrt(n)
    return s if s * s == n else s + 1


# ---------------------------------------------------------------------------
# Three-moment parameters (unified K = 10000 family for r >= 37 and r >= 42)
# ---------------------------------------------------------------------------

def params_unified(r: int) -> tuple[int, int, int, int]:
    """Return (u, D, C, d) matching HilbertBookSharpThreshold.lean (K = 10000)."""
    u = isqrt(10**8 * r) + 2
    L = r**6
    D = u * L * L
    C = 10000 * L * L
    d = u * L
    return u, D, C, d


def certificate_matrix(r: int) -> bool:
    """Exact integer certificate for Formulation A (r >= 37, alpha = 1/10)."""
    u, D, C, d = params_unified(r)
    return (
        D >= 40000
        and 10000 * D == u * C
        and C >= 2 * d * r * r
        and r * (C + d * r * r) ** 2 <= D * D
        and (D - 1) ** 2 + r * (2 * r * r) ** 2 <= D * D
        and d * d >= 8 * D + 640000 * r**5
        and C * C >= 10000 * (8 * D + 640000 * r**5)
        and 29999 * (199990 * r + 290000) >= 10 * (2 * u + 30000) ** 2
    )


def certificate_cone(r: int) -> bool:
    """Exact integer certificate for Formulation B (r >= 42, +2t^2)."""
    u, D, C, d = params_unified(r)
    return (
        D >= 40000
        and 10000 * D == u * C
        and C >= 2 * d * r * r
        and r * (C + d * r * r) ** 2 <= D * D
        and (D - 1) ** 2 + r * (2 * r * r) ** 2 <= D * D
        and d * d >= 8 * D + 640000 * r**5
        and C * C >= 10000 * (8 * D + 640000 * r**5)
        and 29999 * (19999 * r + 10000) >= (2 * u + 30000) ** 2
    )


def build_three_moment(r: int) -> tuple[int, list[list[int]]]:
    """Explicit (2r + 3) x r nonnegative integer matrix matching tmMat in Lean."""
    _, D, C, d = params_unified(r)
    J = range(r)
    A: list[list[int]] = [[D if i == j else 0 for j in J] for i in J]
    A += [
        [(D - 1) if i == j else 2 * (i - j) ** 2 - 2 for j in J]
        for i in J
    ]
    A += [
        [C + d * j for j in J],
        [C + d * j * j for j in J],
        [C - d * j * (j + 1) for j in J],
    ]
    return D, A


# ---------------------------------------------------------------------------
# Exact fraction-free Bareiss-Sylvester positive-definiteness oracle
# ---------------------------------------------------------------------------

def valid_gram(D: int, A: list[list[int]], offset: int = 0) -> bool:
    """Exact Sylvester-Bareiss check of row norms and strict coercivity.

    offset = 0: Formulation A (||Ax - t*1||^2 > 2*D^2*||x||^2), denom k = n.
    offset = 2: Formulation B (||Ax - t*1||^2 > 2*D^2*||x||^2 + 2*t^2), denom k = n - 2.
    """
    n = len(A)
    k = n - offset
    if D <= 0 or n == 0 or k <= 0:
        return False
    r = len(A[0])
    if r == 0:
        return False
    for row in A:
        if len(row) != r or min(row) < 0 or sum(a * a for a in row) > D * D:
            return False
    cols = list(zip(*A))
    s = [sum(col) for col in cols]
    H = [
        [
            k * (sum(x * y for x, y in zip(v, w)) - (2 * D * D if i == j else 0))
            - s[i] * s[j]
            for j, w in enumerate(cols)
        ]
        for i, v in enumerate(cols)
    ]
    prev = 1
    for p_idx in range(r):
        piv = H[p_idx][p_idx]
        if piv <= 0:
            return False
        for i in range(p_idx + 1, r):
            for j in range(i, r):
                q, rem = divmod(piv * H[i][j] - H[p_idx][i] * H[p_idx][j], prev)
                check(rem == 0, "Bareiss exact division failed")
                H[i][j] = q
        prev = piv
    return True


def audit_coord_slack(D: int, A: list[list[int]], k: int, offset: int = 0) -> int:
    """Verify exact coordinate-test slack identity and return min gap."""
    n, r = len(A), len(A[0])
    extra = offset  # 0 for Formulation A, 2 for Formulation B (+2 D^2)
    gaps = [
        sum((k * a - D) ** 2 for a in col) - (2 * k * k + extra) * D * D
        for col in zip(*A)
    ]
    loss = k * (k - 2) * sum(D * D - sum(a * a for a in row) for row in A)
    loss += 2 * k * sum(a * (D - a) for row in A for a in row)
    check(loss >= 0, "slack loss must be nonnegative")
    expected = (n * (k * (k - 2) + r) - r * (2 * k * k + extra)) * D * D
    check(sum(gaps) + loss == expected, "coordinate slack identity mismatch")
    if min(gaps) > 0:
        check(sum(gaps) >= r, "positive gaps must sum to >= r")
        check(n >= (11 if offset == 2 else 9), "universal n floor violated")
        check(n >= 2 * r + 3, "2r + 3 lower bound violated")
    return min(gaps)


# ---------------------------------------------------------------------------
# Phase-transition integer SOS obstruction check (r <= 36 and r <= 41)
# ---------------------------------------------------------------------------

def check_phase_obstruction(offset: int, r: int) -> bool:
    """Verify the pure-Nat pTable SOS obstruction ruling out n = 2r + 3."""
    n = 2 * r + 3
    k = n - offset
    p = ceil_sqrt(10000 * r)
    if p <= 0 or r * 10000 > p * p:
        return False
    if k * p <= 800 * r:
        return True
    return (2 * p >= 300) and (3 * k * p * p <= r * (2 * p + 300) ** 2)


def main() -> None:
    accepts = 0
    rejects = 0
    param_checks = 0

    # 1. Exact small-rank boundary witnesses (Formulation A: 8r+1; Formulation B: 8r+3)
    for r in range(1, 13):
        base = [[1 if i == j else 0 for j in range(r)] for i in range(r)] * 4
        A_mat = base + [[0] * r] * (4 * r + 1)  # n = 8r + 1 (at r=1: n=9)
        check(valid_gram(1, A_mat, offset=0), f"FormA 8r+1 failed at r={r}")
        accepts += 1
        check(not valid_gram(1, A_mat[:-1], offset=0), f"FormA 8r should fail at r={r}")
        rejects += 1
        check(audit_coord_slack(1, A_mat, max(2, r), offset=0) > 0, "FormA slack > 0")
        check(audit_coord_slack(1, A_mat[: 2 * r + 2], max(2, r), offset=0) <= 0, "FormA 2r+2 slack <= 0")

        A_cone = base + [[0] * r] * (4 * r + 3)  # n = 8r + 3 (at r=1: n=11)
        check(valid_gram(1, A_cone, offset=2), f"FormB 8r+3 failed at r={r}")
        accepts += 1
        check(not valid_gram(1, A_cone[:-1], offset=2), f"FormB 8r+2 should fail at r={r}")
        rejects += 1
        check(audit_coord_slack(1, A_cone, max(2, r), offset=2) > 0, "FormB slack > 0")
        check(audit_coord_slack(1, A_cone[: 2 * r + 2], max(2, r), offset=2) <= 0, "FormB 2r+2 slack <= 0")

    # 2. Phase-transition SOS obstruction certificates (all r <= 36 for FormA, r <= 41 for FormB)
    for r in range(1, 37):
        check(check_phase_obstruction(0, r), f"FormA obstruction failed at r={r}")
        param_checks += 1
    check(not check_phase_obstruction(0, 37), "FormA obstruction must stop at r=37")
    param_checks += 1

    for r in range(1, 42):
        check(check_phase_obstruction(2, r), f"FormB obstruction failed at r={r}")
        param_checks += 1
    check(not check_phase_obstruction(2, 42), "FormB obstruction must stop at r=42")
    param_checks += 1

    # 3. Unified K=10000 parameter certificates for FormA (r >= 37) and FormB (r >= 42)
    check(not certificate_matrix(36), "FormA cert must reject r=36")
    param_checks += 1
    for r in [*range(37, 4097), 10**6, 10**12, 10**50]:
        check(certificate_matrix(r), f"FormA cert failed at r={r}")
        param_checks += 1

    check(not certificate_cone(41), "FormB cert must reject r=41")
    param_checks += 1
    for r in [*range(42, 4097), 10**6, 10**12, 10**50]:
        check(certificate_cone(r), f"FormB cert failed at r={r}")
        param_checks += 1

    # 4. Exact-integer Bareiss-Sylvester full matrix checks & sharp negative controls
    # Sharp boundary separation: r = 36 fails both; r = 37..41 pass FormA and fail FormB; r >= 42 pass both
    D36, A36 = build_three_moment(36)
    check(not valid_gram(D36, A36, offset=0), "r=36 must fail FormA")
    rejects += 1
    check(not valid_gram(D36, A36, offset=2), "r=36 must fail FormB")
    rejects += 1

    for r in (37, 38, 39, 40, 41):
        D, A = build_three_moment(r)
        check(valid_gram(D, A, offset=0), f"FormA build failed at r={r}")
        check(audit_coord_slack(D, A, r, offset=0) > 0, f"FormA slack failed at r={r}")
        accepts += 1
        # Must FAIL FormB (phase transition separation!)
        check(not valid_gram(D, A, offset=2), f"r={r} must fail FormB")
        rejects += 1
        # Must FAIL when dropping 1 row (2r+2 rows)
        check(not valid_gram(D, A[:-1], offset=0), f"2r+2 must fail FormA at r={r}")
        check(audit_coord_slack(D, A[:-1], r, offset=0) <= 0, f"2r+2 slack <= 0 at r={r}")
        rejects += 1
        # Must FAIL when collapsing tail moments to rank 1
        check(not valid_gram(D, A[:-3] + [A[-3]] * 3, offset=0), f"rank-1 tail must fail FormA at r={r}")
        rejects += 1

    for r in (42, 43, 49, 64):
        D, A = build_three_moment(r)
        # Positive controls: passes BOTH FormA and FormB
        check(valid_gram(D, A, offset=0), f"FormA build failed at r={r}")
        check(audit_coord_slack(D, A, r, offset=0) > 0, f"FormA slack failed at r={r}")
        accepts += 1
        check(valid_gram(D, A, offset=2), f"FormB build failed at r={r}")
        check(audit_coord_slack(D, A, r, offset=2) > 0, f"FormB slack failed at r={r}")
        accepts += 1
        # Negative controls: 2r+2 rows rejected in both FormA and FormB
        check(not valid_gram(D, A[:-1], offset=0), f"2r+2 must fail FormA at r={r}")
        rejects += 1
        check(not valid_gram(D, A[:-1], offset=2), f"2r+2 must fail FormB at r={r}")
        check(audit_coord_slack(D, A[:-1], r, offset=2) <= 0, f"2r+2 cone slack <= 0 at r={r}")
        rejects += 1
        # Negative controls: rank-1 tail collapse rejected in both
        check(not valid_gram(D, A[:-3] + [A[-3]] * 3, offset=0), f"rank-1 tail must fail FormA at r={r}")
        rejects += 1
        check(not valid_gram(D, A[:-3] + [A[-3]] * 3, offset=2), f"rank-1 tail must fail FormB at r={r}")
        rejects += 1

    # Row-norm violation negative control
    D37, A37 = build_three_moment(37)
    A37_bad = [row[:] for row in A37]
    A37_bad[0][0] += 1
    check(not valid_gram(D37, A37_bad, offset=0), "row-norm violation must be rejected")
    rejects += 1

    # Negative entry control
    A37_neg = [row[:] for row in A37]
    A37_neg[0][1] = -1
    check(not valid_gram(D37, A37_neg, offset=0), "negative entry must be rejected")
    rejects += 1

    # Rational ratio check matching F(29999, 10000) sanity
    u37, D37, C37, _ = params_unified(37)
    check(F(29999, 10000) * (F(19999, 10000) * 37 + F(29, 10)) >= (2 * F(D37, C37) + 3) ** 2, "FormA Fraction check")
    u42, D42, C42, _ = params_unified(42)
    check(F(29999, 10000) * (F(19999, 10000) * 42 + 1) >= (2 * F(D42, C42) + 3) ** 2, "FormB Fraction check")
    param_checks += 2

    print(
        f"PASS: {accepts} matrix accepts, {rejects} matrix rejections, "
        f"{param_checks} exact parameter/obstruction checks"
    )


if __name__ == "__main__":
    main()
