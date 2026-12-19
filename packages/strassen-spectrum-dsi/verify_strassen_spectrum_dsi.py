#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""
SPDX-License-Identifier: MIT

Exact-arithmetic cross-check and Lean audit for the StrassenSpectrumDSI bundle.

  Part A: preordered semirings, finite-catalyst comparison soundness, asymptotic
          amortization soundness, and Strassen's rank-7 certificate for 2x2 matrix
          multiplication (coefficient tables identical to the Lean `strassenCert`).
  Part B: exact chi^2 data-processing inequality with closed-form drop, and the
          rational polymatroid fibring identity on an explicit Q^4 linear-rank model.
  Part C: three classes of classical doubly-stochastic Markov channels on Fin 4
          (depolarizing, block averaging, permutations) and their separation.
  Part D: finite supermartingale (Ville) hitting bound on betting trees, and
          periodicity of order-p recurrences, p in {2, 3, 4, 6}.
  R5:     nine must-fail controls, each built from a genuine domain object whose
          setup is checked before the real validator is required to refuse it.
  Lean:   comment/string-aware static audit, declaration coverage of
          VerifyAxioms.lean, SHA-256 binding to VERIFICATION_RECEIPT.md, and (live
          mode) `lake build` followed by `lake env lean VerifyAxioms.lean`.

Conventions
- Exact `int` / `fractions.Fraction` only; no floats. Inputs are type-checked.
- Every check is `require(ok_*(...), CODE, detail)` (or `require(not ok_*(...), ...)`),
  one gated predicate per call, so `test_strassen_spectrum_dsi_r5.py` can invert each
  gate in turn. `require` raises `VerificationError` and is unaffected by `python -O`.
- `--static-only` skips Lean and reports status STATIC_ONLY_UNVERIFIED (exit code 2);
  only a full live run reports PASS.
"""

from __future__ import annotations

import hashlib
import itertools
import json
import re
import subprocess
import sys
from fractions import Fraction
from pathlib import Path


class VerificationError(RuntimeError):
    """Fail-closed verification error carrying a named code."""

    def __init__(self, code: str, detail: str = "") -> None:
        super().__init__(f"[{code}] {detail}")
        self.code = code
        self.detail = detail


def require(cond: bool, code: str, detail: str = "") -> None:
    if cond is not True:
        raise VerificationError(code, detail)


def require_exact_int(x: object, code: str, name: str) -> int:
    if type(x) is not int:
        raise VerificationError(code, f"{name} must be an exact int, got {type(x).__name__}")
    return x


def require_fraction(x: object, code: str, name: str) -> Fraction:
    if type(x) is not Fraction:
        raise VerificationError(code, f"{name} must be a Fraction, got {type(x).__name__}")
    return x


def require_fraction_vec(v: object, code: str, name: str) -> list[Fraction]:
    if type(v) is not list:
        raise VerificationError(code, f"{name} must be a list, got {type(v).__name__}")
    for i, x in enumerate(v):
        require_fraction(x, code, f"{name}[{i}]")
    return v


def expect_must_fail(expected_code: str, fn) -> str:
    """Run an R5 probe; it must raise VerificationError with exactly `expected_code`."""
    try:
        fn()
    except VerificationError as exc:
        require(ok_eq(exc.code, expected_code), "R5_WRONG_CODE", f"expected {expected_code}, got {exc.code}")
        return exc.code
    raise VerificationError("R5_FAILED_TO_REJECT", f"probe passed; expected {expected_code}")


# =============================================================================
# Gated predicates (`ok_*`): pure, branch-free, return bool
# =============================================================================

def ok_true(flag: object) -> bool:
    return flag is True


def ok_eq(a: object, b: object) -> bool:
    return a == b


def ok_le(a: Fraction | int, b: Fraction | int) -> bool:
    return a <= b


def ok_lt(a: Fraction | int, b: Fraction | int) -> bool:
    return a < b


def ok_at_least(n: int, lo: int) -> bool:
    return n >= lo


def ok_unit_interval(x: Fraction) -> bool:
    return Fraction(0) <= x <= Fraction(1)


def ok_all_nonneg(v: list[Fraction]) -> bool:
    return all(x >= 0 for x in v)


def ok_all_pos(v: list[Fraction]) -> bool:
    return all(x > 0 for x in v)


def ok_same_len(u: list, v: list) -> bool:
    return len(u) == len(v)


def ok_vec_eq(u: list, v: list) -> bool:
    return len(u) == len(v) and all(a == b for a, b in zip(u, v))


def ok_sr_le(S: "SemiringModel", x: object, y: object) -> bool:
    return S.le(x, y) is True


def ok_spectral_point(S: "SemiringModel", phi, sample: list) -> bool:
    """phi is a monotone, nonnegative semiring homomorphism on the finite `sample`."""
    return (
        phi(S.zero) == 0
        and phi(S.one) == 1
        and all(phi(a) >= 0 for a in sample)
        and all(phi(S.add(a, b)) == phi(a) + phi(b) for a in sample for b in sample)
        and all(phi(S.mul(a, b)) == phi(a) * phi(b) for a in sample for b in sample)
        and all((not S.le(a, b)) or phi(a) <= phi(b) for a in sample for b in sample)
    )


def ok_matrix_nonneg(K: list[list[Fraction]]) -> bool:
    return all(x >= 0 for row in K for x in row)


def ok_col_sums_one(K: list[list[Fraction]]) -> bool:
    return all(sum((row[j] for row in K), Fraction(0)) == 1 for j in range(len(K[0])))


def ok_row_sums_one(K: list[list[Fraction]]) -> bool:
    return all(sum(row, Fraction(0)) == 1 for row in K)


def ok_rectangular(K: list[list[Fraction]]) -> bool:
    return len(K) > 0 and len(K[0]) > 0 and all(len(row) == len(K[0]) for row in K)


def ok_zero_rows_consistent(p: list[Fraction], q: list[Fraction]) -> bool:
    """Wherever the reference mass q_i is 0, the compared mass p_i must be 0 too."""
    return all(pi == 0 for pi, qi in zip(p, q) if qi == 0)


def ok_submodular(n: int, h: dict[int, Fraction]) -> bool:
    size = 1 << n
    return all(h[a | b] + h[a & b] <= h[a] + h[b] for a in range(size) for b in range(size))


def ok_monotone_set_fn(n: int, h: dict[int, Fraction]) -> bool:
    size = 1 << n
    return all(h[a] <= h[b] for a in range(size) for b in range(size) if (a & b) == a)


def ok_periodic(seq: list[Fraction], period: int) -> bool:
    return all(seq[k + period] == seq[k] for k in range(len(seq) - period))


def ok_no_match(pattern: re.Pattern, text: str) -> bool:
    return pattern.search(text) is None


def ok_subset(a: set, b: set) -> bool:
    return a <= b


def ok_no_duplicates(items: list) -> bool:
    return len(items) == len(set(items))


# =============================================================================
# Part A: preordered semirings and Strassen's rank certificate
# =============================================================================

class SemiringModel:
    """A finite-description preordered commutative semiring given by its operations."""

    __slots__ = ("name", "zero", "one", "add", "mul", "le")

    def __init__(self, name, zero, one, add, mul, le) -> None:
        self.name, self.zero, self.one = name, zero, one
        self.add, self.mul, self.le = add, mul, le

    def smul(self, n: int, x):
        acc = self.zero
        for _ in range(require_exact_int(n, "SEMIRING_SMUL_TYPE", "n")):
            acc = self.add(acc, x)
        return acc

    def pow(self, x, m: int):
        acc = self.one
        for _ in range(require_exact_int(m, "SEMIRING_POW_TYPE", "m")):
            acc = self.mul(acc, x)
        return acc


# N[Z/2Z]: pairs (a, b) = a + b*g with g^2 = 1, coefficientwise order.
Z2 = SemiringModel(
    "N[Z/2Z]", (0, 0), (1, 0),
    lambda x, y: (x[0] + y[0], x[1] + y[1]),
    lambda x, y: (x[0] * y[0] + x[1] * y[1], x[0] * y[1] + x[1] * y[0]),
    lambda x, y: x[0] <= y[0] and x[1] <= y[1],
)

# N x N with componentwise operations and order.
PROD2 = SemiringModel(
    "N x N", (0, 0), (1, 1),
    lambda x, y: (x[0] + y[0], x[1] + y[1]),
    lambda x, y: (x[0] * y[0], x[1] * y[1]),
    lambda x, y: x[0] <= y[0] and x[1] <= y[1],
)

# Truncated naturals N_{<=100}: the quotient of N identifying all values >= 100.
TRUNC100 = SemiringModel(
    "N_<=100", 0, 1,
    lambda x, y: min(x + y, 100),
    lambda x, y: min(x * y, 100),
    lambda x, y: x <= y,
)

# Coordinatewise profile semiring N^4 (the Lean `TensorProfile` model).
PROFILE4 = SemiringModel(
    "N^4", (0, 0, 0, 0), (1, 1, 1, 1),
    lambda x, y: tuple(a + b for a, b in zip(x, y)),
    lambda x, y: tuple(a * b for a, b in zip(x, y)),
    lambda x, y: all(a <= b for a, b in zip(x, y)),
)


def z2_aug(x: tuple[int, int]) -> Fraction:
    return Fraction(x[0] + x[1])


def prod2_first(x: tuple[int, int]) -> Fraction:
    return Fraction(x[0])


def check_catalytic_soundness(S: SemiringModel, phi, X, Y, C, sample: list) -> None:
    """Lean `catalytic_obstruction_sound`: X*C <= Y*C and phi(C) > 0 imply phi(X) <= phi(Y)."""
    require(ok_spectral_point(S, phi, sample), "STRASSEN_NOT_SPECTRAL_POINT", S.name)
    require(ok_sr_le(S, S.mul(X, C), S.mul(Y, C)), "STRASSEN_CAT_PREORDER_FALSE", "X*C <= Y*C fails")
    require(ok_lt(Fraction(0), phi(C)), "R5_STRASSEN_ZERO_CATALYST", f"phi(C) = {phi(C)} is not > 0")
    require(ok_le(phi(X), phi(Y)), "STRASSEN_SPECTRAL_VIOLATION", f"phi(X)={phi(X)} > phi(Y)={phi(Y)}")


def check_strassen_certificate(S: SemiringModel, X, Y, c, w, a, a_prime, b: int, q: int,
                               points: list, max_m: int) -> None:
    """Lean `strassen_catalyst_comparison_sound` on an explicit certificate."""
    require_exact_int(b, "STRASSEN_CERT_TYPE", "b")
    require_exact_int(q, "STRASSEN_CERT_TYPE", "q")
    require(ok_at_least(b, 0), "STRASSEN_CERT_RANGE", "b >= 0")
    require(ok_at_least(q, 0), "STRASSEN_CERT_RANGE", "q >= 0")
    u = S.add(a_prime, w)
    lhs = S.add(S.mul(c, S.smul(b, Y)), u)
    rhs = S.add(S.mul(c, S.smul(b + 1, X)), S.add(a, w))
    require(ok_eq(lhs, rhs), "STRASSEN_CERT_EQ_FAIL", f"{lhs} != {rhs}")
    require(ok_sr_le(S, a_prime, a), "STRASSEN_CERT_ORDER_FAIL", "a' <= a")
    require(ok_sr_le(S, S.one, S.mul(c, Y)), "STRASSEN_CERT_UNIT_FAIL", "1 <= c*Y")
    require(ok_sr_le(S, u, S.smul(q, S.mul(c, Y))), "R5_STRASSEN_UNBOUNDED_A_PRIME", "a' + w <= q*(c*Y)")
    big_c = S.smul(q * (b + 1), c)
    for m in range(max_m + 1):
        require(ok_sr_le(S, S.mul(big_c, S.pow(X, m)), S.mul(big_c, S.pow(Y, m))),
                "STRASSEN_CERT_POW_LIFT_FAIL", f"m={m}")
    for phi in points:
        require(ok_le((b + 1) * phi(X), b * phi(Y)), "STRASSEN_CERT_SPECTRAL_FAIL", "(b+1)phi(X) <= b phi(Y)")


def amortization_horizon(x: Fraction, y: Fraction, z: Fraction) -> int:
    """Explicit n with x^n > y^n * z when x > y >= 0 (Bernoulli + Archimedes, as in Lean)."""
    require(ok_lt(y, x), "AMORT_HORIZON_DOMAIN", "requires x > y")
    d = (x - y) / y if y > 0 else Fraction(1)
    n_star = d.denominator * (z.numerator // z.denominator + 1) + 1
    require(ok_le(1 + n_star * d, (1 + d) ** n_star), "BERNOULLI_FAIL", f"n={n_star}")
    require(ok_lt(z * y ** n_star, x ** n_star), "ARCHIMEDEAN_WITNESS_FAIL", f"n={n_star}")
    return n_star


def check_asymptotic_amortization(x: Fraction, y: Fraction, z: Fraction, horizon_check, n_max: int) -> None:
    """Lean `asymptotic_amortization_sound`: (forall n >= 1, x^n <= y^n z) implies x <= y.

    The hypothesis is checked on 1..n_max and at the explicit horizon n*; for x > y the
    horizon check must fail, which is the semantic content of the theorem.
    """
    for v, name in ((x, "x"), (y, "y"), (z, "z")):
        require_fraction(v, "AMORT_TYPE", name)
    require(ok_all_nonneg([x, y, z]), "STRASSEN_NEG_SPECTRAL", "spectral values must be >= 0")
    for n in range(1, n_max + 1):
        require(ok_true(horizon_check(n)), "STRASSEN_AMORT_HYP_FAIL", f"x^n <= y^n z fails at n={n}")
    probe = amortization_horizon(x, y, z) if x > y else n_max
    require(ok_true(horizon_check(probe)), "R5_STRASSEN_FINITE_HORIZON_ONLY", f"fails at horizon n*={probe}")
    require(ok_le(x, y), "STRASSEN_AMORT_CONCLUSION", f"x={x} > y={y}")


# Strassen's coefficient tables: identical to `strassenU`, `strassenV`, `strassenW` in Lean.
STRASSEN_U = [[1, 0, 0, 1], [0, 0, 1, 1], [1, 0, 0, 0], [0, 0, 0, 1], [1, 1, 0, 0], [-1, 0, 1, 0], [0, 1, 0, -1]]
STRASSEN_V = [[1, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, -1], [-1, 0, 1, 0], [0, 0, 0, 1], [1, 1, 0, 0], [0, 0, 1, 1]]
STRASSEN_W = [[1, 0, 0, 1, -1, 0, 1], [0, 0, 1, 0, 1, 0, 0], [0, 1, 0, 1, 0, 0, 0], [1, -1, 1, 0, 0, 1, 0]]

TEST_MATRICES = [
    ((1, 2, 3, 4), (5, 6, 7, 8)),
    ((-7, 11, 13, -17), (19, -23, 29, -31)),
    ((0, -1, 1, 0), (3, -5, 7, -11)),
    ((101, -203, 307, 409), (-503, 601, -709, 811)),
    ((1, 0, 0, 0), (0, 0, 0, 1)),
    ((0, 0, 0, 1), (1, 0, 0, 0)),
]


def lin4(c: list[int], A: tuple[int, ...]) -> int:
    return sum(ci * ai for ci, ai in zip(c, A))


def matmul22(A: tuple[int, ...], B: tuple[int, ...]) -> list[int]:
    return [A[0] * B[0] + A[1] * B[2], A[0] * B[1] + A[1] * B[3],
            A[2] * B[0] + A[3] * B[2], A[2] * B[1] + A[3] * B[3]]


def strassen_products(A: tuple[int, ...], B: tuple[int, ...]) -> list[int]:
    """m1..m7 exactly as in the Lean `strassen_mm222_exact_identity`."""
    a00, a01, a10, a11 = A
    b00, b01, b10, b11 = B
    return [(a00 + a11) * (b00 + b11), (a10 + a11) * b00, a00 * (b01 - b11), a11 * (b10 - b00),
            (a00 + a01) * b11, (a10 - a00) * (b00 + b01), (a01 - a11) * (b10 + b11)]


def check_rank_certificate(U: list[list[int]], V: list[list[int]], W: list[list[int]], mats: list) -> int:
    """A rank-r bilinear decomposition of 2x2 matrix multiplication; returns r."""
    r = len(U)
    require(ok_eq(len(V), r), "RANK_CERT_SHAPE", "len(V) != r")
    require(ok_eq(len(W), 4), "RANK_CERT_SHAPE", "W must have 4 rows")
    for t in range(r):
        require(ok_eq(len(U[t]), 4), "RANK_CERT_SHAPE", f"U[{t}]")
        require(ok_eq(len(V[t]), 4), "RANK_CERT_SHAPE", f"V[{t}]")
        for x in U[t] + V[t]:
            require_exact_int(x, "RANK_CERT_TYPE", "coefficient")
    for k in range(4):
        require(ok_eq(len(W[k]), r), "RANK_CERT_SHAPE", f"W[{k}]")
        for x in W[k]:
            require_exact_int(x, "RANK_CERT_TYPE", "coefficient")
    for A, B in mats:
        prods = [lin4(U[t], A) * lin4(V[t], B) for t in range(r)]
        target = matmul22(A, B)
        for k in range(4):
            value = sum(W[k][t] * prods[t] for t in range(r))
            require(ok_eq(value, target[k]), "RANK_CERT_INCORRECT", f"A={A} B={B} k={k}")
    return r


def profile_of_rank(r: int) -> tuple[int, int, int, int]:
    """Lean `profileOfCert`: flattening coordinates min(4, r) (a modelling input), rank r."""
    f = min(4, r)
    return (f, f, f, r)


def check_profile_bound(r: int, k_max: int) -> None:
    """Lean `profileOfCert_le_smul` and `rank_cert_spectral_bound` in the N^4 profile model."""
    prof = profile_of_rank(r)
    require(ok_sr_le(PROFILE4, prof, PROFILE4.smul(r, PROFILE4.one)), "PROFILE_NOT_BOUNDED", f"{prof}")
    for coord in range(4):
        def phi(x, coord=coord):
            return Fraction(x[coord])
        require(ok_spectral_point(PROFILE4, phi, [prof, PROFILE4.one, (0, 1, 2, 3)]), "PROFILE_POINT", f"{coord}")
        for k in range(k_max + 1):
            require(ok_le(phi(PROFILE4.pow(prof, k)), Fraction(r) ** k), "PROFILE_SPECTRAL_BOUND", f"k={k}")


def verify_part_a() -> dict[str, int]:
    checks = 0
    # 1. Strict catalytic separation in N[Z/2Z]: X=(0,2) is not <= Y=(3,0), yet X*C <= Y*C.
    X, Y, C = (0, 2), (3, 0), (1, 1)
    sample = [X, Y, C, Z2.one, Z2.zero, (2, 1)]
    require(not ok_sr_le(Z2, X, Y), "PARTA_DIRECT_LE", "X <= Y must fail")
    check_catalytic_soundness(Z2, z2_aug, X, Y, C, sample)
    checks += 1

    # 2. Polynomial model N[t] with evaluation points phi_r(p) = p(r), r >= 0.
    def poly_add(p, q):
        m = max(len(p), len(q))
        return tuple((p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(m))

    def poly_mul(p, q):
        out = [0] * (len(p) + len(q) - 1)
        for i, pi in enumerate(p):
            for j, qj in enumerate(q):
                out[i + j] += pi * qj
        return tuple(out)

    def poly_le(p, q):
        m = max(len(p), len(q))
        return all((p[i] if i < len(p) else 0) <= (q[i] if i < len(q) else 0) for i in range(m))

    poly = SemiringModel("N[t]", (0,), (1,), poly_add, poly_mul, poly_le)
    pX, pY, pC = (0, 2), (2, 0, 2), (1, 1)
    require(not ok_sr_le(poly, pX, pY), "PARTA_POLY_DIRECT_LE", "2t <= 2+2t^2 must fail coefficientwise")
    for r in (Fraction(0), Fraction(1, 5), Fraction(2, 3), Fraction(1), Fraction(7, 2)):
        def ev(p, r=r):
            return sum((Fraction(c) * r ** i for i, c in enumerate(p)), Fraction(0))
        check_catalytic_soundness(poly, ev, pX, pY, pC, [pX, pY, pC, (1,), (0, 1)])
        checks += 1

    # 3. Finite-catalyst comparison certificates in N[Z/2Z] (Lean witness + an a' < a instance).
    check_strassen_certificate(Z2, (0, 1), (2, 0), (1, 1), (1, 1), (0, 0), (0, 0), 1, 1, [z2_aug], 8)
    check_strassen_certificate(Z2, (0, 1), (3, 0), (1, 1), (0, 1), (2, 1), (1, 0), 1, 2, [z2_aug], 6)
    checks += 2

    # 4. Asymptotic amortization (Lean `z2_asymptotic_amortization_witness`): X=(0,1), Y=(1,0),
    #    Z=(1,1); X <= Y fails but X^n <= Y^n Z for all n >= 1, checked in the semiring.
    aX, aY, aZ = (0, 1), (1, 0), (1, 1)
    require(not ok_sr_le(Z2, aX, aY), "PARTA_AMORT_DIRECT_LE", "X <= Y must fail")
    for n in range(1, 13):
        require(ok_sr_le(Z2, Z2.pow(aX, n), Z2.mul(Z2.pow(aY, n), aZ)), "PARTA_AMORT_SEMIRING", f"n={n}")

    def z2_horizon(n: int) -> bool:
        return z2_aug(Z2.pow(aX, n)) <= z2_aug(Z2.mul(Z2.pow(aY, n), aZ))

    check_asymptotic_amortization(z2_aug(aX), z2_aug(aY), z2_aug(aZ), z2_horizon, 8)
    checks += 1

    # 5. Strassen's 7-product identity, the rank-7 certificate tables, and minimality of the
    #    certificate's support (dropping any one product breaks it on the test grid).
    for A, B in TEST_MATRICES:
        prods = strassen_products(A, B)
        for t in range(7):
            require(ok_eq(lin4(STRASSEN_U[t], A) * lin4(STRASSEN_V[t], B), prods[t]), "STRASSEN_PRODUCT_TABLE", f"t={t}")
        checks += 1
    r = check_rank_certificate(STRASSEN_U, STRASSEN_V, STRASSEN_W, TEST_MATRICES)
    require(ok_eq(r, 7), "STRASSEN_RANK", f"r={r}")
    for t in range(7):
        w_drop = [[0 if s == t else row[s] for s in range(7)] for row in STRASSEN_W]
        require(ok_eq(expect_must_fail(
            "RANK_CERT_INCORRECT",
            lambda w_drop=w_drop: check_rank_certificate(STRASSEN_U, STRASSEN_V, w_drop, TEST_MATRICES),
        ), "RANK_CERT_INCORRECT"), "STRASSEN_PRODUCT_REDUNDANT", f"product {t} is not needed")
    checks += 1

    # 6. Profile model: profileOfCert(r=7) = (4,4,4,7) <= 7*1 and phi(p^k) <= 7^k for all 4 points.
    require(ok_eq(profile_of_rank(r), (4, 4, 4, 7)), "PROFILE_VALUE", "mm222Profile")
    check_profile_bound(r, 5)
    checks += 1
    return {"part_a_checks": checks}


# =============================================================================
# Part B: exact chi^2 DPI and rational polymatroid fibring
# =============================================================================

def apply_channel(K: list[list[Fraction]], v: list[Fraction]) -> list[Fraction]:
    return [sum((row[j] * v[j] for j in range(len(v))), Fraction(0)) for row in K]


def validate_col_stochastic(K: list[list[Fraction]]) -> None:
    require(type(K) is list and ok_rectangular(K), "CHANNEL_SHAPE", "non-empty rectangular matrix required")
    for i, row in enumerate(K):
        require_fraction_vec(row, "CHANNEL_TYPE", f"K[{i}]")
    require(ok_matrix_nonneg(K), "R5_CHI2_NEGATIVE_ENTRY_UNIT_COLSUM", "negative entry")
    require(ok_col_sums_one(K), "R5_CHI2_NON_STOCHASTIC_COLSUM", "column sum != 1")


def chi2_div(p: list[Fraction], q: list[Fraction]) -> Fraction:
    """D(p || q) = sum (p_j - q_j)^2 / q_j; fails closed unless q > 0 coordinatewise."""
    require_fraction_vec(p, "CHI2_TYPE", "p")
    require_fraction_vec(q, "CHI2_TYPE", "q")
    require(ok_same_len(p, q), "CHI2_DIM", "length mismatch")
    require(ok_all_pos(q), "CHI2_NONPOS_Q", "reference q must be > 0")
    return sum(((pj - qj) * (pj - qj) / qj for pj, qj in zip(p, q)), Fraction(0))


def chi2_div_zero_rows(p: list[Fraction], q: list[Fraction]) -> Fraction:
    """Output-side divergence allowing zero-mass rows (q_i = 0 forces p_i = 0; term 0).

    This matches the Lean `chi2_dpi`: for column-stochastic K and q > 0, (Kq)_i = 0 forces
    K_ij = 0 for all j, hence (Kp)_i = 0. Rows with q_i = 0 but p_i != 0 fail closed.
    """
    require_fraction_vec(p, "CHI2_TYPE", "p")
    require_fraction_vec(q, "CHI2_TYPE", "q")
    require(ok_same_len(p, q), "CHI2_DIM", "length mismatch")
    require(ok_all_nonneg(q), "CHI2_NEG_Q", "reference q must be >= 0")
    require(ok_zero_rows_consistent(p, q), "CHI2_ZERO_MASS_ROW_INCONSISTENT", "q_i = 0 but p_i != 0")
    return sum(((pj - qj) * (pj - qj) / qj for pj, qj in zip(p, q) if qj > 0), Fraction(0))


def chi2_dpi_drop_exact(K: list[list[Fraction]], p: list[Fraction], q: list[Fraction]) -> Fraction:
    """Lean `chi2DPIDrop` (requires Kq > 0)."""
    Kq = apply_channel(K, q)
    require(ok_all_pos(Kq), "CHI2_DROP_NEEDS_POS_KQ", "exact drop identity requires Kq > 0")
    n = len(q)
    total = Fraction(0)
    for i, row in enumerate(K):
        s = Fraction(0)
        for j in range(n):
            for k in range(n):
                du = (p[j] - q[j]) / q[j] - (p[k] - q[k]) / q[k]
                s += row[j] * row[k] * q[j] * q[k] * du * du
        total += s / (2 * Kq[i])
    return total


def check_chi2_dpi(K: list[list[Fraction]], p: list[Fraction], q: list[Fraction]) -> Fraction:
    """Lean `chi2_dpi` (always) and `chi2_dpi_exact_drop` (when Kq > 0). Returns the drop."""
    validate_col_stochastic(K)
    require_fraction_vec(p, "CHI2_TYPE", "p")
    require_fraction_vec(q, "CHI2_TYPE", "q")
    require(ok_eq(len(p), len(K[0])), "CHI2_DIM", "p length != columns")
    require(ok_eq(len(q), len(K[0])), "CHI2_DIM", "q length != columns")
    require(ok_all_pos(q), "CHI2_Q_NOT_POS", "reference q must be > 0")
    Kp, Kq = apply_channel(K, p), apply_channel(K, q)
    d_in = chi2_div(p, q)
    d_out = chi2_div_zero_rows(Kp, Kq)
    require(ok_le(d_out, d_in), "CHI2_DPI_VIOLATED", f"D_out={d_out} > D_in={d_in}")
    drop = chi2_dpi_drop_exact(K, p, q) if all(v > 0 for v in Kq) else d_in - d_out
    require(ok_eq(d_in - d_out, drop), "CHI2_DROP_MISMATCH", f"{d_in - d_out} != {drop}")
    return drop


def rref_rank_q(vecs: list[tuple[int, ...]]) -> int:
    mat = [[Fraction(require_exact_int(x, "RREF_INT_TYPE", "entry")) for x in row] for row in vecs]
    rows = len(mat)
    cols = len(mat[0]) if rows else 0
    rank = 0
    for col in range(cols):
        piv = next((r for r in range(rank, rows) if mat[r][col] != 0), None)
        if piv is None:
            continue
        mat[rank], mat[piv] = mat[piv], mat[rank]
        inv_p = 1 / mat[rank][col]
        mat[rank] = [x * inv_p for x in mat[rank]]
        for r in range(rows):
            f = mat[r][col]
            mat[r] = mat[r] if r == rank else [mat[r][c] - f * mat[rank][c] for c in range(cols)]
        rank += 1
    return rank


def validate_polymatroid(n: int, h: dict[int, Fraction]) -> None:
    require_exact_int(n, "POLYMATROID_TYPE", "n")
    require(ok_eq(sorted(h), list(range(1 << n))), "POLYMATROID_DOMAIN", "h must be defined on all subsets")
    for mask in range(1 << n):
        require_fraction(h[mask], "POLYMATROID_TYPE", f"h[{mask}]")
    require(ok_eq(h[0], Fraction(0)), "POLYMATROID_EMPTY", f"h(empty)={h[0]}")
    require(ok_monotone_set_fn(n, h), "POLYMATROID_MONO", "not monotone")
    require(ok_submodular(n, h), "R5_POLYMATROID_NON_SUBMODULAR", "submodularity violated")


SUBSPACES_STRICT = [
    [(1, 0, 0, 0), (0, 0, 1, 0)],  # 0: X
    [(0, 1, 0, 0), (0, 0, 0, 1)],  # 1: Y
    [(1, 0, 0, 0)],                # 2: U
    [(0, 1, 0, 0)],                # 3: V
    [(1, 0, 0, 0), (0, 1, 0, 0)],  # 4: S
    [(1, 1, 0, 0)],                # 5: W
]
MX, MY, MU, MV, MS, MW = 1, 2, 4, 8, 16, 32


def linear_rank_polymatroid(subspaces: list[list[tuple[int, ...]]]) -> dict[int, Fraction]:
    h: dict[int, Fraction] = {}
    for mask in range(1 << len(subspaces)):
        vecs = [v for bit, sp in enumerate(subspaces) if (mask >> bit) & 1 for v in sp]
        h[mask] = Fraction(rref_rank_q(vecs))
    return h


def lean_closed_form_rank(mask: int) -> int:
    """Lean `concreteFibringRankNat`."""
    h0 = bool(mask & (MX | MU | MS))
    h1 = bool(mask & (MY | MV | MS))
    hw = bool(mask & MW)
    return min(2, int(h0) + int(h1) + int(hw)) + int(bool(mask & MX)) + int(bool(mask & MY))


def fibring_terms(h: dict[int, Fraction]) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    half = Fraction(1, 2)
    d_tot = h[MS] - half * h[MX] - half * h[MY]
    d_base = h[MW] - half * h[MU] - half * h[MV]
    d_fib = (h[MS | MU | MV] - h[MU | MV]) - half * (h[MX | MU] - h[MU]) - half * (h[MY | MV] - h[MV])
    i_drop = h[MS | MW] + h[MU | MV | MW] - h[MS | MU | MV | MW] - h[MW]
    return d_tot, d_base, d_fib, i_drop


def verify_part_b() -> dict[str, int]:
    checks = 0
    # 1. Weighted Cauchy-Schwarz sum-of-squares identity.
    cs_cases = [
        ([Fraction(1, 2), Fraction(3, 5)], [Fraction(-2, 3), Fraction(5, 7)]),
        ([Fraction(1, 3), Fraction(0), Fraction(2, 5), Fraction(7, 11)],
         [Fraction(3, 2), Fraction(-9), Fraction(1, 4), Fraction(-5, 6)]),
    ]
    for a, u in cs_cases:
        n = len(a)
        sa = sum(a, Fraction(0))
        s1 = sum((a[j] * u[j] for j in range(n)), Fraction(0))
        s2 = sum((a[j] * u[j] * u[j] for j in range(n)), Fraction(0))
        lhs = 2 * (sa * s2 - s1 * s1)
        rhs = sum((a[j] * a[k] * (u[j] - u[k]) ** 2 for j in range(n) for k in range(n)), Fraction(0))
        require(ok_eq(lhs, rhs), "PARTB_WCS_SOS", "sum-of-squares identity")
        require(ok_lt(Fraction(0), lhs), "PARTB_WCS_STRICT", "non-degenerate case must be > 0")
        checks += 1

    # 2. chi^2 DPI on rectangular, zero-mass-row, and 3x4 channels.
    channels = [
        ([[Fraction(1, 2), Fraction(1, 3), Fraction(1, 5)], [Fraction(1, 2), Fraction(2, 3), Fraction(4, 5)]],
         [Fraction(7, 10), Fraction(1, 5), Fraction(1, 10)], [Fraction(1, 4), Fraction(1, 2), Fraction(1, 4)]),
        ([[Fraction(1, 4), Fraction(1, 2)], [Fraction(3, 4), Fraction(1, 2)], [Fraction(0), Fraction(0)]],
         [Fraction(4, 5), Fraction(1, 5)], [Fraction(1, 3), Fraction(2, 3)]),
        ([[Fraction(3, 5), Fraction(1, 7), Fraction(1, 2), Fraction(0)],
          [Fraction(1, 5), Fraction(3, 7), Fraction(1, 4), Fraction(1, 3)],
          [Fraction(1, 5), Fraction(3, 7), Fraction(1, 4), Fraction(2, 3)]],
         [Fraction(1, 2), Fraction(1, 6), Fraction(1, 6), Fraction(1, 6)], [Fraction(1, 4)] * 4),
    ]
    drops = [check_chi2_dpi(K, p, q) for K, p, q in channels]
    require(ok_lt(Fraction(0), drops[0]), "PARTB_STRICT_DROP", "first channel must lose information")
    require(ok_lt(Fraction(0), drops[2]), "PARTB_STRICT_DROP", "third channel must lose information")
    checks += 3

    # 3. Q^4 linear-rank polymatroid: RREF ranks agree with the Lean closed form on all 64 subsets.
    h_strict = linear_rank_polymatroid(SUBSPACES_STRICT)
    for mask in range(64):
        require(ok_eq(h_strict[mask], Fraction(lean_closed_form_rank(mask))), "PARTB_POLY_RREF_PARITY", f"mask={mask}")
    validate_polymatroid(6, h_strict)
    require(ok_eq(h_strict[MX | MU], h_strict[MX]), "PARTB_DET_UX", "U determined by X")
    require(ok_eq(h_strict[MY | MV], h_strict[MY]), "PARTB_DET_VY", "V determined by Y")
    require(ok_eq(h_strict[MS | MW], h_strict[MS]), "PARTB_DET_WS", "W determined by S")
    require(ok_eq(h_strict[MU | MV | MW], h_strict[MU | MV]), "PARTB_DET_WUV", "W determined by U,V")
    d_tot, d_base, d_fib, i_drop = fibring_terms(h_strict)
    require(ok_eq(d_tot, d_base + d_fib + i_drop), "PARTB_FIBRING_EQ", "fibring identity")
    require(ok_eq(i_drop, Fraction(1)), "PARTB_FIBRING_DROP", f"I={i_drop}")
    require(ok_lt(d_base + d_fib, d_tot), "PARTB_FIBRING_STRICT", "strict drop")
    checks += 2

    # 4. Companion with S' = span(e0+e1, e2+e3): zero drop and exact splitting.
    subspaces_split = list(SUBSPACES_STRICT)
    subspaces_split[4] = [(1, 1, 0, 0), (0, 0, 1, 1)]
    h_split = linear_rank_polymatroid(subspaces_split)
    validate_polymatroid(6, h_split)
    d_tot_z, d_base_z, d_fib_z, i_zero = fibring_terms(h_split)
    require(ok_eq(i_zero, Fraction(0)), "PARTB_ZERO_DROP", f"I={i_zero}")
    require(ok_eq(d_tot_z, d_base_z + d_fib_z), "PARTB_ZERO_DROP_SPLIT", "exact split")
    checks += 1
    return {"part_b_checks": checks}


# =============================================================================
# Part C: three classes of classical doubly-stochastic channels
# =============================================================================

def mat_mul(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[sum((A[i][k] * B[k][j] for k in range(len(B))), Fraction(0)) for j in range(len(B[0]))]
            for i in range(len(A))]


def depol_matrix(n: int, gamma: Fraction) -> list[list[Fraction]]:
    """Lean `depolChannel n _ gamma` = (1 - gamma) I + (gamma / n) J."""
    require_exact_int(n, "DEPOL_TYPE", "n")
    require(ok_at_least(n, 1), "DEPOL_DIM", "n >= 1")
    require_fraction(gamma, "DEPOL_TYPE", "gamma")
    return [[(1 - gamma if i == j else Fraction(0)) + gamma / n for j in range(n)] for i in range(n)]


def perm_matrix(perm: list[int]) -> list[list[Fraction]]:
    n = len(perm)
    return [[Fraction(1) if i == perm[j] else Fraction(0) for j in range(n)] for i in range(n)]


def validate_depolarizing(n: int, gamma: Fraction) -> None:
    """Lean `depolarizing_chi2_contraction` / `depolarizing_unique_fixed_point` on a probe state."""
    K = depol_matrix(n, gamma)
    require(ok_unit_interval(gamma), "DEPOL_GAMMA_RANGE", f"gamma={gamma} outside [0, 1]")
    validate_col_stochastic(K)
    require(ok_row_sums_one(K), "PARTC_DEPOL_ROW", "row sums != 1")
    u = [Fraction(1, n)] * n
    p = [Fraction(1)] + [Fraction(0)] * (n - 1)
    Kp = apply_channel(K, p)
    d0, d1 = chi2_div(p, u), chi2_div(Kp, u)
    require(ok_lt(Fraction(0), d0), "PARTC_DEPOL_PROBE", "probe must differ from uniform")
    require(ok_eq(d1, (1 - gamma) ** 2 * d0), "PARTC_DEPOL_EXACT", "(1-gamma)^2 law")
    require(ok_vec_eq(apply_channel(K, u), u), "PARTC_DEPOL_FP_U", "uniform not fixed")
    require(ok_lt(d1, d0), "R5_CHANNEL_NO_STRICT_CONTRACTION", f"no strict chi^2 contraction at gamma={gamma}")
    require(not ok_vec_eq(Kp, p), "PARTC_DEPOL_NONUNIQUE_FP", "second fixed point")


def verify_part_c() -> dict[str, int]:
    checks = 0
    for n in (2, 3, 4):
        for gamma in (Fraction(1, 4), Fraction(1, 2), Fraction(3, 4), Fraction(1)):
            validate_depolarizing(n, gamma)
            checks += 1
    k_dec4 = depol_matrix(4, Fraction(1, 2))
    require(not ok_eq(mat_mul(k_dec4, k_dec4), k_dec4), "PARTC_DEC4_IDEM", "K_dec4 must not be idempotent")
    checks += 1

    # Class 2: block averaging.
    h, z = Fraction(1, 2), Fraction(0)
    B = [[h, h, z, z], [h, h, z, z], [z, z, h, h], [z, z, h, h]]
    validate_col_stochastic(B)
    require(ok_row_sums_one(B), "PARTC_BLK_ROW", "row sums != 1")
    require(ok_eq(mat_mul(B, B), B), "PARTC_BLK_IDEM", "B must be idempotent")
    u4 = [Fraction(1, 4)] * 4
    v0 = [Fraction(3, 4), Fraction(1, 4), z, z]
    v1 = [z, z, Fraction(1, 5), Fraction(4, 5)]
    Bv0, Bv1 = apply_channel(B, v0), apply_channel(B, v1)
    require(ok_vec_eq(Bv0[2:], [z, z]), "PARTC_BLK_SUPP0", "block 0 leaked")
    require(ok_vec_eq(Bv1[:2], [z, z]), "PARTC_BLK_SUPP1", "block 1 leaked")
    require(ok_eq(sum((x * y for x, y in zip(Bv0, Bv1)), Fraction(0)), z), "PARTC_BLK_ORTH", "not orthogonal")
    q_ref = [Fraction(1, 8), Fraction(3, 8), Fraction(1, 5), Fraction(3, 10)]
    for a in (Fraction(0), Fraction(1, 3), Fraction(1, 2), Fraction(1)):
        pa = [a / 2, a / 2, (1 - a) / 2, (1 - a) / 2]
        require(ok_vec_eq(apply_channel(B, pa), pa), "PARTC_BLK_FP", f"fixed-family state a={a}")
    p_wit = [Fraction(1, 2), z, Fraction(1, 4), Fraction(1, 4)]
    require(not ok_vec_eq(apply_channel(B, p_wit), p_wit), "PARTC_BLK_WIT_FIXED", "witness must move")
    require(ok_lt(chi2_div(apply_channel(B, p_wit), u4), chi2_div(p_wit, u4)), "PARTC_BLK_INTRA", "no contraction")
    require(ok_lt(chi2_div(apply_channel(B, p_wit), apply_channel(B, q_ref)), chi2_div(p_wit, q_ref)),
            "PARTC_BLK_NOT_ISOMETRY", "B must not preserve chi^2 against q_ref")
    C_copy = [[Fraction(1), z], [z, z], [z, z], [z, Fraction(1)]]
    validate_col_stochastic(C_copy)
    p2, q2 = [Fraction(3, 7), Fraction(4, 7)], [Fraction(2, 5), Fraction(3, 5)]
    require(ok_eq(chi2_div_zero_rows(apply_channel(C_copy, p2), apply_channel(C_copy, q2)), chi2_div(p2, q2)),
            "PARTC_COPY_ISO", "embedding must preserve chi^2")
    checks += 4

    # Class 3: permutations (all of S_4), the 4-cycle, and the block swap.
    p4 = [Fraction(7, 20), Fraction(3, 20), Fraction(9, 20), Fraction(1, 20)]
    d_ref = chi2_div(p4, q_ref)
    for perm in itertools.permutations(range(4)):
        P = perm_matrix(list(perm))
        validate_col_stochastic(P)
        require(ok_eq(chi2_div(apply_channel(P, p4), apply_channel(P, q_ref)), d_ref), "PARTC_PERM_ISO", f"{perm}")
    I4 = perm_matrix([0, 1, 2, 3])
    K_cyc = perm_matrix([2, 3, 1, 0])
    K_cyc2 = mat_mul(K_cyc, K_cyc)
    require(not ok_eq(K_cyc2, K_cyc), "PARTC_CYC_IDEM", "4-cycle must not be idempotent")
    require(not ok_eq(K_cyc2, I4), "PARTC_CYC_ORDER", "4-cycle must not be an involution")
    require(ok_eq(mat_mul(K_cyc2, K_cyc2), I4), "PARTC_CYC_ORDER4", "4-cycle^4 != I")
    require(ok_eq(apply_channel(K_cyc, [Fraction(1), z, z, z]), [z, z, Fraction(1), z]), "PARTC_CYC_BLOCK", "0 -> 2")
    K_swap = perm_matrix([2, 3, 0, 1])
    ps = apply_channel(K_swap, p4)
    require(not ok_vec_eq(ps, p4), "PARTC_SWAP_MOVES", "swap must move the probe")
    require(ok_eq(ps[0] + ps[2], p4[0] + p4[2]), "PARTC_SWAP_MARGINAL0", "marginal c=0")
    require(ok_eq(ps[1] + ps[3], p4[1] + p4[3]), "PARTC_SWAP_MARGINAL1", "marginal c=1")
    require(not ok_eq(chi2_div(apply_channel(k_dec4, p_wit), u4), chi2_div(p_wit, u4)), "PARTC_SEP_DEC", "K_dec4")
    checks += 3
    return {"part_c_checks": checks}


# =============================================================================
# Part D: finite supermartingale hitting bound and periodic recurrences
# =============================================================================

def bet_root(tree: dict) -> Fraction:
    return require_fraction(tree["wealth"], "BETTREE_WEALTH_TYPE", "wealth")


def validate_supermartingale(tree: dict, z: Fraction) -> None:
    """Lean `IsRatSupermartingale`: nonnegative wealth, unit weights, E[child] <= parent, root <= z."""
    w = bet_root(tree)
    require_fraction(z, "BETTREE_Z_TYPE", "z")
    require(ok_le(Fraction(0), w), "BETTREE_NEG_WEALTH", f"{w}")
    require(ok_le(w, z), "BETTREE_ROOT_EXCEEDS_Z", f"{w} > {z}")
    children = tree.get("children", [])
    weights = [require_fraction(p, "BETTREE_P_TYPE", "weight") for p, _ in children]
    require(ok_all_nonneg(weights), "BETTREE_NEG_WEIGHT", "negative weight")
    expected = sum((p * bet_root(c) for p, c in children), Fraction(0))
    if children:
        require(ok_eq(sum(weights, Fraction(0)), Fraction(1)), "BETTREE_WEIGHT_SUM", "weights != 1")
        require(ok_le(expected, w), "R5_BETTREE_SUBMARTINGALE_VIOLATION", f"E[child]={expected} > {w}")
    for _, child in children:
        validate_supermartingale(child, bet_root(child))


def hit_prob(tree: dict, T: Fraction) -> Fraction:
    w = bet_root(tree)
    children = tree.get("children", [])
    return Fraction(1) if w >= T else sum((p * hit_prob(c, T) for p, c in children), Fraction(0))


def stopped_expect(tree: dict, T: Fraction) -> Fraction:
    w = bet_root(tree)
    children = tree.get("children", [])
    stop = w >= T or not children
    return w if stop else sum((p * stopped_expect(c, T) for p, c in children), Fraction(0))


def check_ville_bound(tree: dict, z: Fraction, T: Fraction) -> Fraction:
    """Lean `rat_bet_tree_finite_hitting_bound` with its two lemmas; returns hitProb."""
    validate_supermartingale(tree, z)
    require_fraction(T, "BETTREE_T_TYPE", "T")
    require(ok_lt(Fraction(0), T), "BETTREE_T_POS", "T > 0")
    hp, se = hit_prob(tree, T), stopped_expect(tree, T)
    require(ok_le(T * hp, se), "BETTREE_MARKOV", f"T*hit={T * hp} > stopped={se}")
    require(ok_le(se, bet_root(tree)), "BETTREE_OPTIONAL_STOPPING", f"stopped={se}")
    require(ok_le(hp, z / T), "BETTREE_VILLE", f"hit={hp} > z/T={z / T}")
    return hp


def hankel3_det(seq: list[Fraction], k: int) -> Fraction:
    a, b, c, d, e = seq[k:k + 5]
    return a * (c * e - d * d) - b * (b * e - c * d) + c * (b * d - c * c)


def validate_period3(seq: list[Fraction]) -> None:
    """Lean `period3_chebyshev_periodic_and_hankel` on a finite prefix."""
    require_fraction_vec(seq, "DSI_TYPE", "seq")
    require(ok_at_least(len(seq), 6), "DSI_LEN", "length >= 6")
    residuals = [seq[k + 2] + seq[k + 1] + seq[k] for k in range(len(seq) - 2)]
    require(ok_vec_eq(residuals, [Fraction(0)] * len(residuals)),
            "R5_DSI_NONPERIODIC_SURROGATE", "period-3 recurrence residual nonzero")
    require(ok_periodic(seq, 3), "DSI_PER3_FAIL", "period does not divide 3")
    for k in range(len(seq) - 4):
        require(ok_eq(hankel3_det(seq, k), Fraction(0)), "DSI_HANKEL3_NONZERO", f"k={k}")


def recurrence(coeffs: list[int], init: list[Fraction], length: int) -> list[Fraction]:
    """x_{k+d} = -(c_{d-1} x_{k+d-1} + ... + c_0 x_k) for monic order-d recurrences."""
    seq = list(init)
    d = len(coeffs)
    while len(seq) < length:
        seq.append(-sum((coeffs[i] * seq[len(seq) - d + i] for i in range(d)), Fraction(0)))
    return seq


def verify_part_d() -> dict[str, int]:
    checks = 0
    one = Fraction(1)
    tree20 = {"wealth": one, "children": [(Fraction(1, 20), {"wealth": Fraction(20)}),
                                          (Fraction(19, 20), {"wealth": Fraction(0)})]}
    hp20 = check_ville_bound(tree20, one, Fraction(20))
    require(ok_eq(hp20, Fraction(1, 20)), "PARTD_T20_TIGHT", "Lean witness is tight")
    checks += 1

    tree_deep = {"wealth": one, "children": [
        (Fraction(1, 2), {"wealth": Fraction(3, 2), "children": [
            (Fraction(1, 2), {"wealth": Fraction(3)}), (Fraction(1, 2), {"wealth": Fraction(0)})]}),
        (Fraction(1, 2), {"wealth": Fraction(1, 2), "children": [
            (Fraction(1, 5), {"wealth": Fraction(5, 2)}), (Fraction(4, 5), {"wealth": Fraction(0)})]}),
    ]}
    for T in (Fraction(1), Fraction(3, 2), Fraction(2), Fraction(5, 2), Fraction(3), Fraction(10)):
        check_ville_bound(tree_deep, one, T)
        checks += 1

    # Period 3 (second order, roots e^{+-2 pi i/3}), with a nonzero Hankel-free check.
    for a0, a1 in ((Fraction(2), Fraction(-1)), (Fraction(3, 7), Fraction(-5, 11))):
        validate_period3(recurrence([1, 1], [a0, a1], 12))
        checks += 1
    # Period 2: FIRST-order x_{k+1} + x_k = 0 (as in Lean `period2_chebyshev_periodic`).
    seq2 = recurrence([1], [Fraction(5, 3)], 9)
    require(ok_periodic(seq2, 2), "PARTD_PER2", "period 2")
    # The second-order p = 2 Chebyshev recurrence x_{k+2} + 2x_{k+1} + x_k = 0 is NOT periodic.
    seq2b = recurrence([1, 2], [Fraction(1), Fraction(0)], 9)
    require(not ok_periodic(seq2b, 2), "PARTD_PER2_REPEATED_ROOT", "repeated root -1 is secular, not periodic")
    # Period 4: x_{k+2} + x_k = 0; period 6: x_{k+2} - x_{k+1} + x_k = 0.
    seq4 = recurrence([1, 0], [Fraction(2, 5), Fraction(-7, 3)], 12)
    require(ok_periodic(seq4, 4), "PARTD_PER4", "period 4")
    require(not ok_periodic(seq4, 2), "PARTD_PER4_MINIMAL", "period 4 sequence is not 2-periodic")
    seq6 = recurrence([1, -1], [Fraction(4, 9), Fraction(1, 3)], 14)
    require(ok_periodic(seq6, 6), "PARTD_PER6", "period 6")
    require(not ok_periodic(seq6, 3), "PARTD_PER6_MINIMAL", "period 6 sequence is not 3-periodic")
    checks += 3
    return {"part_d_checks": checks}


# =============================================================================
# R5 must-fail controls (each builds a genuine object and checks its setup first)
# =============================================================================

def verify_r5_must_fail_controls() -> list[str]:
    rejected: list[str] = []

    # R5-1: N x N with phi = first coordinate. X=(2,0), Y=(1,0), C=(0,1): X*C = Y*C = (0,0),
    # phi(X)=2 > phi(Y)=1, phi(C)=0. Dropping phi(C) > 0 would make the theorem false.
    X1, Y1, C1 = (2, 0), (1, 0), (0, 1)
    sample1 = [X1, Y1, C1, PROD2.one, PROD2.zero, (3, 5)]
    require(ok_spectral_point(PROD2, prod2_first, sample1), "R5_SETUP_1_POINT", "phi is a spectral point")
    require(ok_sr_le(PROD2, PROD2.mul(X1, C1), PROD2.mul(Y1, C1)), "R5_SETUP_1_CAT", "X*C <= Y*C")
    require(ok_lt(prod2_first(Y1), prod2_first(X1)), "R5_SETUP_1_VIOLATION", "phi(X) > phi(Y)")
    require(ok_eq(prod2_first(C1), Fraction(0)), "R5_SETUP_1_ZERO", "phi(C) = 0")
    rejected.append(expect_must_fail("R5_STRASSEN_ZERO_CATALYST", lambda: check_catalytic_soundness(
        PROD2, prod2_first, X1, Y1, C1, sample1)))

    # R5-2: N_{<=100}, X=10, Y=1, c=1, w=0, a=a'=100, b=q=1. The certificate equality and
    # w <= q*(c*Y) hold, yet C*X = 20 > 2 = C*Y; only a' + w <= q*(c*Y) is violated.
    S2 = TRUNC100
    lhs2 = S2.add(S2.mul(1, S2.smul(1, 1)), S2.add(100, 0))
    rhs2 = S2.add(S2.mul(1, S2.smul(2, 10)), S2.add(100, 0))
    big_c2 = S2.smul(2, 1)
    require(ok_eq(lhs2, rhs2), "R5_SETUP_2_EQ", "certificate equality holds")
    require(ok_sr_le(S2, 0, S2.smul(1, S2.mul(1, 1))), "R5_SETUP_2_W", "w <= q*(c*Y) holds")
    require(not ok_sr_le(S2, S2.mul(big_c2, 10), S2.mul(big_c2, 1)), "R5_SETUP_2_CONCLUSION", "C*X <= C*Y fails")
    require(ok_eq((S2.mul(big_c2, 10), S2.mul(big_c2, 1)), (20, 2)), "R5_SETUP_2_VALUES", "20 > 2")
    rejected.append(expect_must_fail("R5_STRASSEN_UNBOUNDED_A_PRIME", lambda: check_strassen_certificate(
        S2, 10, 1, 1, 0, 100, 100, 1, 1, [], 1)))

    # R5-3: 3^n <= 2^n * 4 holds for n <= 3 only; the explicit horizon n* = 11 refutes it.
    def horizon3(n: int) -> bool:
        return Fraction(3) ** n <= Fraction(2) ** n * 4
    rejected.append(expect_must_fail("R5_STRASSEN_FINITE_HORIZON_ONLY", lambda: check_asymptotic_amortization(
        Fraction(3), Fraction(2), Fraction(4), horizon3, 3)))

    # R5-4: K = 2I (column sums 2) inflates chi^2.
    K_inflate = [[Fraction(2), Fraction(0)], [Fraction(0), Fraction(2)]]
    p_2, q_2 = [Fraction(3, 4), Fraction(1, 4)], [Fraction(1, 2), Fraction(1, 2)]
    require(ok_lt(chi2_div(p_2, q_2), chi2_div(apply_channel(K_inflate, p_2), apply_channel(K_inflate, q_2))),
            "R5_SETUP_4", "K = 2I genuinely violates the DPI")
    rejected.append(expect_must_fail("R5_CHI2_NON_STOCHASTIC_COLSUM", lambda: check_chi2_dpi(K_inflate, p_2, q_2)))

    # R5-5: unit column sums with a negative entry inflate chi^2 by 4x.
    K_signed = [[Fraction(3, 2), Fraction(-1, 2)], [Fraction(-1, 2), Fraction(3, 2)]]
    require(ok_col_sums_one(K_signed), "R5_SETUP_5_COLSUM", "unit column sums")
    require(ok_lt(chi2_div(p_2, q_2), chi2_div(apply_channel(K_signed, p_2), apply_channel(K_signed, q_2))),
            "R5_SETUP_5", "signed matrix genuinely violates the DPI")
    rejected.append(expect_must_fail("R5_CHI2_NEGATIVE_ENTRY_UNIT_COLSUM", lambda: check_chi2_dpi(K_signed, p_2, q_2)))

    # R5-6: h(A) = |A|^2 is monotone but supermodular: I_h({0}:{1}|empty) = 1 + 1 - 4 = -2.
    h_super = {mask: Fraction(bin(mask).count("1") ** 2) for mask in range(8)}
    require(ok_monotone_set_fn(3, h_super), "R5_SETUP_6_MONO", "monotone")
    require(ok_lt(h_super[1] + h_super[2] - h_super[3] - h_super[0], Fraction(0)), "R5_SETUP_6", "I_h < 0")
    rejected.append(expect_must_fail("R5_POLYMATROID_NON_SUBMODULAR", lambda: validate_polymatroid(3, h_super)))

    # R5-7: gamma = 0 depolarizing channel is the identity: doubly stochastic, u fixed, but no
    # contraction and the probe e0 != u is a second fixed point.
    K0 = depol_matrix(4, Fraction(0))
    u4 = [Fraction(1, 4)] * 4
    e0 = [Fraction(1), Fraction(0), Fraction(0), Fraction(0)]
    require(ok_matrix_nonneg(K0) and ok_col_sums_one(K0), "R5_SETUP_7_COL", "column stochastic")
    require(ok_row_sums_one(K0), "R5_SETUP_7_ROW", "row stochastic")
    require(ok_vec_eq(apply_channel(K0, u4), u4), "R5_SETUP_7_FP_U", "u fixed")
    require(ok_eq(chi2_div(apply_channel(K0, e0), u4), chi2_div(e0, u4)), "R5_SETUP_7_NO_CONTRACTION", "D unchanged")
    require(ok_vec_eq(apply_channel(K0, e0), e0), "R5_SETUP_7_SECOND_FP", "e0 fixed")
    require(not ok_vec_eq(e0, u4), "R5_SETUP_7_DISTINCT", "e0 != u")
    rejected.append(expect_must_fail("R5_CHANNEL_NO_STRICT_CONTRACTION", lambda: validate_depolarizing(4, Fraction(0))))

    # R5-8: drift E[W_1] = 2 > 1 gives hitProb = 2/20 > 1/20.
    bad_tree = {"wealth": Fraction(1), "children": [(Fraction(2, 20), {"wealth": Fraction(20)}),
                                                     (Fraction(18, 20), {"wealth": Fraction(0)})]}
    require(ok_lt(Fraction(1, 20), hit_prob(bad_tree, Fraction(20))), "R5_SETUP_8", "hitProb beats 1/20")
    rejected.append(expect_must_fail("R5_BETTREE_SUBMARTINGALE_VIOLATION", lambda: check_ville_bound(
        bad_tree, Fraction(1), Fraction(20))))

    # R5-9: non-periodic sequence with nonzero Hankel determinant.
    surrogate = [Fraction(v) for v in (1, 0, 0, 1, 2, -1, 3)]
    require(not ok_eq(hankel3_det(surrogate, 0), Fraction(0)), "R5_SETUP_9", "Hankel det != 0")
    rejected.append(expect_must_fail("R5_DSI_NONPERIODIC_SURROGATE", lambda: validate_period3(surrogate)))
    return rejected


# =============================================================================
# Lean static audit, coverage, hygiene and SHA-256 binding
# =============================================================================

TOOLCHAIN = "leanprover/lean4:v4.36.0"
LIB_NAME = "StrassenSpectrumDSI"
RECEIPT_NAME = "VERIFICATION_RECEIPT.md"
EXPECTED_MODULES = ("RatQ", "StrassenSpectrum", "Chi2DPIPolymatroid", "ThreeRegimeChannels", "RatBetTreeDSI")
ALLOWED_AXIOMS = frozenset({"propext", "Quot.sound"})
_CHAR_LIT_RE = re.compile(r"'(?:\\.|[^\\'\n])'")

BANNED_LEAN_PATTERNS = tuple((label, re.compile(rx, re.MULTILINE)) for label, rx in (
    ("sorry", r"\bsor" + r"ry\b"),
    ("admit", r"\badm" + r"it\b"),
    ("axiom", r"\bax" + r"iom\b"),
    ("native_decide", r"\bnative_" + r"decide\b"),
    ("unsafe", r"\bun" + r"safe\b"),
    ("implemented_by", r"\bimplemented_" + r"by\b"),
    ("extern", r"\bext" + r"ern\b"),
    ("opaque", r"\bopa" + r"que\b"),
    ("partial", r"\bpart" + r"ial\b"),
    ("macro", r"\bmac" + r"ro\b"),
    ("elab", r"\bel" + r"ab\b"),
    ("Classical", r"\bClass" + r"ical\."),
    ("ofReduceBool", r"\bofReduce" + r"Bool\b"),
    ("trustCompiler", r"\btrust" + r"Compiler\b"),
    ("by_cases", r"\bby_" + r"cases\b"),
    ("by_contra", r"\bby_" + r"contra\b"),
    ("Int.le_total", r"\bInt\.le_" + r"total\b"),
    ("import Mathlib", r"^\s*import\s+Math" + r"lib\b"),
    ("import Lean", r"^\s*import\s+Le" + r"an\b"),
))

LEAK_PATTERNS = tuple(re.compile(rx) for rx in (
    "/ho" + r"me/", "/Us" + r"ers/", "/ro" + r"ot/", r"\$HO" + "ME", "~" + r"/",
))

SPDX = "SPDX-License-Identifier: MIT"
SPDX_REQUIRED_SUFFIXES = (".lean", ".py", ".toml", ".md")
ALLOWED_SUFFIXES = (".lean", ".py", ".toml", ".md", ".json")
ALLOWED_PLAIN_NAMES = ("LICENSE", "lean-toolchain")
SKIP_DIRS = (".lake", "__pycache__", ".git")

_DECL_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*"
    r"(?P<mods>(?:(?:private|protected|noncomputable|nonrec)\s+)*)"
    r"(?P<kind>theorem|lemma|def|abbrev|instance)\b[ \t]*(?P<name>[A-Za-z_][A-Za-z0-9_'.]*)?"
)
_NAMESPACE_RE = re.compile(r"^namespace\s+([A-Za-z_][A-Za-z0-9_.]*)\s*$")
_SECTION_RE = re.compile(r"^section\b")
_END_RE = re.compile(r"^end(?:\s+([A-Za-z_][A-Za-z0-9_.]*))?\s*$")
_PRINT_AXIOMS_RE = re.compile(r"^#print axioms\s+(\S+)\s*$", re.MULTILINE)
_AXIOM_DEP_RE = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$")
_AXIOM_NONE_RE = re.compile(r"^'([^']+)' does not depend on any axioms$")
_MANIFEST_ROW_RE = re.compile(r"^\| `([^`]+)` \| `([0-9a-f]{64})` \|$", re.MULTILINE)


_LEAN_CODE_SPECIAL = re.compile(r"/-|--|\"|'")
_LEAN_COMMENT_SPECIAL = re.compile(r"/-|-/")
_LEAN_STRING_SPECIAL = re.compile(r'\\.|"', re.DOTALL)
_NOT_NEWLINE = re.compile(r"[^\n]")


def blank_out(segment: str) -> str:
    return _NOT_NEWLINE.sub(" ", segment)


def strip_lean_comments_and_strings(text: str) -> str:
    """Blank out nested block comments (incl. doc comments), line comments, string literals and
    char literals, preserving newlines so declaration lines survive. Fails closed on
    unterminated comments or strings."""
    out: list[str] = []
    i, n, depth = 0, len(text), 0
    while i < n:
        if depth > 0:
            m = _LEAN_COMMENT_SPECIAL.search(text, i)
            j = m.end() if m else n
            out.append(blank_out(text[i:j]))
            depth += (1 if m.group() == "/-" else -1) if m else 0
            i = j
            continue
        m = _LEAN_CODE_SPECIAL.search(text, i)
        j = m.start() if m else n
        out.append(text[i:j])
        i = j
        tok = m.group() if m else ""
        if tok == "/-":
            depth, i = 1, i + 2
            out.append("  ")
        elif tok == "--":
            k = text.find("\n", i)
            k = n if k < 0 else k
            out.append(blank_out(text[i:k]))
            i = k
        elif tok == '"':
            k, closed = i + 1, False
            while not closed:
                m_s = _LEAN_STRING_SPECIAL.search(text, k)
                require(ok_true(m_s is not None), "LEAN_UNTERMINATED_STRING", "string literal not closed")
                k, closed = m_s.end(), m_s.group() == '"'
            out.append(blank_out(text[i:k]))
            i = k
        elif tok == "'":
            prev = text[i - 1] if i > 0 else " "
            m_c = None if (prev.isalnum() or prev in "_'.") else _CHAR_LIT_RE.match(text, i)
            k = m_c.end() if m_c else i + 1
            out.append(blank_out(text[i:k]) if m_c else "'")
            i = k
    require(ok_eq(depth, 0), "LEAN_UNTERMINATED_COMMENT", "block comment not closed")
    return "".join(out)


def scan_banned_lean(code: str, label: str) -> None:
    for name, pattern in BANNED_LEAN_PATTERNS:
        require(ok_no_match(pattern, code), "LEAN_BANNED_TOKEN", f"{name!r} in {label}")


def parse_lean_decls(code: str) -> list[tuple[str, str, bool]]:
    """Top-level declarations as (kind, fully-qualified name, is_private)."""
    stack: list[str | None] = []
    decls: list[tuple[str, str, bool]] = []
    for line in code.splitlines():
        m_ns, m_sec, m_end = _NAMESPACE_RE.match(line), _SECTION_RE.match(line), _END_RE.match(line)
        m_decl = _DECL_RE.match(line)
        if m_ns:
            stack.append(m_ns.group(1))
        elif m_sec:
            stack.append(None)
        elif m_end:
            require(ok_at_least(len(stack), 1), "LEAN_UNBALANCED_END", line)
            top = stack.pop()
            require(ok_eq(m_end.group(1), top), "LEAN_UNBALANCED_END", f"{line!r} closes {top!r}")
        elif m_decl:
            name = m_decl.group("name") or ""
            require(ok_at_least(len(name), 1), "LEAN_ANONYMOUS_DECL", f"anonymous {m_decl.group('kind')}: {line!r}")
            prefix = [s for s in stack if s is not None]
            decls.append((m_decl.group("kind"), ".".join(prefix + [name]), "private" in m_decl.group("mods").split()))
    require(ok_eq(stack, []), "LEAN_UNBALANCED_END", f"unclosed scopes {stack}")
    return decls


def render_verify_axioms(module_decls: list[tuple[str, list[tuple[str, str, bool]]]]) -> str:
    """Canonical VerifyAxioms.lean text for the given per-module declarations."""
    total = sum(1 for _, decls in module_decls for _, _, private in decls if not private)
    lines = [
        "/-",
        SPDX,
        "",
        f"Axiom audit for the {LIB_NAME} library: one `#print axioms` line for EVERY",
        f"non-private `theorem`, `def`, `abbrev` and named `instance` ({total} declarations).",
        "Every line must report a subset of `[propext, Quot.sound]`.",
        "",
        "Coverage of the remaining declarations is transitive: `#print axioms` reports every",
        "axiom used by the declaration and by all constants it depends on, so `private`",
        "lemmas, `where`-auxiliary lemmas, structure projections and derived instances are",
        "audited through the public declarations that use them.",
        "-/",
        "",
        f"import {LIB_NAME}",
    ]
    for module, decls in module_decls:
        public = [name for _, name, private in decls if not private]
        lines += ["", f"-- {LIB_NAME}.{module} ({len(public)} declarations)"]
        lines += [f"#print axioms {name}" for name in public]
    return "\n".join(lines) + "\n"


def expected_axiom_targets(verify_text: str) -> list[str]:
    return _PRINT_AXIOMS_RE.findall(verify_text)


def read_text_strict(path: Path, label: str) -> str:
    raw = path.read_bytes()
    require(ok_eq(raw.count(b"\r"), 0), "HYGIENE_CRLF", label)
    try:
        return raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise VerificationError("HYGIENE_NOT_UTF8", label) from exc


def bundle_files(root: Path) -> list[str]:
    """Shipped files (relative POSIX paths), excluding build/cache dirs and the receipt."""
    found: list[str] = []
    for path in sorted(root.rglob("*")):
        rel = path.relative_to(root)
        skipped = any(part in SKIP_DIRS for part in rel.parts)
        keep = not skipped and (path.is_symlink() or path.is_file()) and rel.as_posix() != RECEIPT_NAME
        found += [rel.as_posix()] if keep else []
    return found


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def compute_manifest(root: Path) -> dict[str, str]:
    return {rel: sha256_file(root / rel) for rel in bundle_files(root)}


def render_manifest_table(manifest: dict[str, str]) -> str:
    rows = ["| File | SHA-256 |", "| :--- | :--- |"]
    rows += [f"| `{rel}` | `{digest}` |" for rel, digest in sorted(manifest.items())]
    return "\n".join(rows) + "\n"


def parse_receipt_manifest(text: str) -> dict[str, str]:
    rows = _MANIFEST_ROW_RE.findall(text)
    require(ok_no_duplicates([rel for rel, _ in rows]), "RECEIPT_DUPLICATE_ROW", "duplicate manifest rows")
    return dict(rows)


def check_receipt_manifest(root: Path) -> int:
    """Every shipped file's live SHA-256 must equal the receipt's pinned digest, and vice versa."""
    receipt = root / RECEIPT_NAME
    require(ok_true(receipt.is_file()), "RECEIPT_MISSING", RECEIPT_NAME)
    pinned = parse_receipt_manifest(read_text_strict(receipt, RECEIPT_NAME))
    live = compute_manifest(root)
    require(ok_eq(sorted(pinned), sorted(live)), "RECEIPT_FILE_SET", f"pinned={sorted(pinned)} live={sorted(live)}")
    for rel, digest in sorted(live.items()):
        require(ok_eq(pinned[rel], digest), "RECEIPT_HASH_MISMATCH", rel)
    return len(live)


def json_pairs_no_duplicates(pairs: list[tuple[str, object]]) -> dict[str, object]:
    require(ok_no_duplicates([k for k, _ in pairs]), "HYGIENE_JSON_DUPLICATE_KEY", "duplicate JSON key")
    return dict(pairs)


def verify_bundle_hygiene(root: Path) -> dict[str, object]:
    """Static checks: toolchain, manifest, file set, encoding, leaks, SPDX, Lean audit, coverage."""
    toolchain = read_text_strict(root / "lean-toolchain", "lean-toolchain").strip()
    require(ok_eq(toolchain, TOOLCHAIN), "HYGIENE_TOOLCHAIN", toolchain)

    manifest = json.loads(read_text_strict(root / "lake-manifest.json", "lake-manifest.json"),
                          object_pairs_hook=json_pairs_no_duplicates)
    require(ok_eq(manifest.get("packages"), []), "HYGIENE_PURE_INIT_MANIFEST", "packages must be []")
    require(ok_eq(manifest.get("name"), LIB_NAME), "HYGIENE_MANIFEST_NAME", str(manifest.get("name")))

    files = bundle_files(root)
    has_receipt = (root / RECEIPT_NAME).is_file()
    scanned = files + ([RECEIPT_NAME] if has_receipt else [])
    for rel in scanned:
        path = root / rel
        require(not ok_true(path.is_symlink()), "HYGIENE_SYMLINK", rel)
        allowed = rel.endswith(ALLOWED_SUFFIXES) or rel in ALLOWED_PLAIN_NAMES
        require(ok_true(allowed), "HYGIENE_UNEXPECTED_FILE", rel)
        text = read_text_strict(path, rel)
        for pattern in LEAK_PATTERNS:
            require(ok_no_match(pattern, text), "HYGIENE_LEAK", f"{rel}: /{pattern.pattern}/")
        needs_spdx = rel.endswith(SPDX_REQUIRED_SUFFIXES)
        require(ok_true(SPDX in "\n".join(text.splitlines()[:4]) or not needs_spdx), "HYGIENE_SPDX", rel)

    module_decls: list[tuple[str, list[tuple[str, str, bool]]]] = []
    lean_files = [rel for rel in files if rel.endswith(".lean")]
    expected_lean = sorted([f"{LIB_NAME}.lean", "VerifyAxioms.lean"] + [f"{LIB_NAME}/{m}.lean" for m in EXPECTED_MODULES])
    require(ok_eq(sorted(lean_files), expected_lean), "HYGIENE_LEAN_FILE_SET", f"{lean_files}")
    for rel in lean_files:
        code = strip_lean_comments_and_strings(read_text_strict(root / rel, rel))
        scan_banned_lean(code, rel)
    for module in EXPECTED_MODULES:
        rel = f"{LIB_NAME}/{module}.lean"
        module_decls.append((module, parse_lean_decls(strip_lean_comments_and_strings(read_text_strict(root / rel, rel)))))

    exported = [name for _, decls in module_decls for _, name, private in decls if not private]
    audited = expected_axiom_targets(read_text_strict(root / "VerifyAxioms.lean", "VerifyAxioms.lean"))
    require(ok_no_duplicates(exported), "LEAN_DUPLICATE_DECL", "duplicate exported names")
    require(ok_no_duplicates(audited), "LEAN_VERIFY_AXIOMS_DUPLICATE", "duplicate #print axioms targets")
    require(ok_eq(set(audited), set(exported)), "LEAN_VERIFY_AXIOMS_COVERAGE",
            f"missing={sorted(set(exported) - set(audited))} extra={sorted(set(audited) - set(exported))}")
    kinds = [kind for _, decls in module_decls for kind, _, private in decls if not private]
    return {
        "files_scanned": len(scanned),
        "lean_files": len(lean_files),
        "exported_declarations": len(exported),
        "exported_theorems": kinds.count("theorem"),
        "private_declarations": sum(1 for _, decls in module_decls for _, _, private in decls if private),
        "audited_declarations": len(audited),
        "audited_names": audited,
    }


def check_lake_build(returncode: int, output: str) -> None:
    require(ok_eq(returncode, 0), "LEAN_BUILD_RC", output[-2000:])
    require(ok_no_match(re.compile(r"warning|error", re.IGNORECASE), output), "LEAN_BUILD_DIAGNOSTICS", output[-2000:])


def axiom_records(output: str) -> list[str]:
    """Join Lean's wrapped `#print axioms` output into one record per declaration."""
    records: list[str] = []
    for raw in output.splitlines():
        line = raw.strip()
        continuation = bool(line) and not line.startswith("'")
        require(ok_true(bool(records) or not continuation), "AXIOM_UNPARSED_LINE", line)
        records = records[:-1] + [records[-1] + " " + line] if continuation else records + ([line] if line else [])
    return records


def parse_axiom_output(output: str) -> dict[str, frozenset[str]]:
    found: dict[str, frozenset[str]] = {}
    for record in axiom_records(output):
        m_dep, m_none = _AXIOM_DEP_RE.match(record), _AXIOM_NONE_RE.match(record)
        require(ok_true(bool(m_dep or m_none)), "AXIOM_UNPARSED_LINE", record)
        name = (m_dep or m_none).group(1)
        require(ok_true(name not in found), "AXIOM_DUPLICATE_LINE", record)
        found[name] = frozenset(a.strip() for a in m_dep.group(2).split(",") if a.strip()) if m_dep else frozenset()
    return found


def check_axiom_audit(returncode: int, output: str, expected: list[str]) -> dict[str, int]:
    require(ok_eq(returncode, 0), "LIVE_LEAN_RC", output[-2000:])
    found = parse_axiom_output(output)
    require(ok_eq(sorted(found), sorted(expected)), "AXIOM_SET_MISMATCH", f"parsed={len(found)} expected={len(expected)}")
    for name, axioms in sorted(found.items()):
        require(ok_subset(set(axioms), set(ALLOWED_AXIOMS)), "FORBIDDEN_AXIOM", f"{name}: {sorted(axioms)}")
    histogram: dict[str, int] = {}
    for axioms in found.values():
        key = "[" + ", ".join(sorted(axioms, key=["propext", "Quot.sound"].index)) + "]"
        histogram[key] = histogram.get(key, 0) + 1
    return histogram


def run_command(cmd: list[str], cwd: Path, timeout: int) -> tuple[int, str]:
    proc = subprocess.run(cmd, cwd=str(cwd), capture_output=True, text=True, timeout=timeout, check=False)
    return proc.returncode, proc.stdout + proc.stderr


def run_live_lean(root: Path, expected: list[str], runner=run_command) -> dict[str, object]:
    """`lake build` (0 warnings) and then `lake env lean VerifyAxioms.lean` on fresh oleans."""
    rc_build, out_build = runner(["lake", "build"], root, 1800)
    check_lake_build(rc_build, out_build)
    rc_ax, out_ax = runner(["lake", "env", "lean", "VerifyAxioms.lean"], root, 1800)
    histogram = check_axiom_audit(rc_ax, out_ax, expected)
    return {"lake_build": "ok, 0 warnings", "axiom_lines_verified": len(expected), "axiom_histogram": histogram}


def build_summary(root: Path, run_live: bool, runner=run_command) -> dict[str, object]:
    hygiene = verify_bundle_hygiene(root)
    audited = hygiene.pop("audited_names")
    summary: dict[str, object] = {
        "exact_arithmetic_only": True,
        "part_a": verify_part_a(),
        "part_b": verify_part_b(),
        "part_c": verify_part_c(),
        "part_d": verify_part_d(),
        "r5_must_fail_codes": verify_r5_must_fail_controls(),
        "bundle_hygiene": hygiene,
        "receipt_sha256_files_verified": check_receipt_manifest(root),
        "sha256": compute_manifest(root),
    }
    summary["r5_must_fail_count"] = len(summary["r5_must_fail_codes"])
    summary["lean_live"] = run_live_lean(root, audited, runner) if run_live else "SKIPPED"
    summary["status"] = "PASS" if run_live else "STATIC_ONLY_UNVERIFIED"
    return summary


def main(argv: list[str]) -> int:
    run_live = "--static-only" not in argv
    summary = build_summary(Path(__file__).resolve().parent, run_live)
    print(json.dumps(summary, indent=2, sort_keys=True))
    return 0 if summary["status"] == "PASS" else 2


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
