#!/usr/bin/env python3
"""Independent zero-shared-code exact Python verifier for UlasStern18 (k=18).

Verifies from first principles using only exact `int` and `fractions.Fraction`:
  1. Stern polynomial recurrence B_0(t)=0, B_1(t)=1, B_{2m}(t)=t*B_m(t),
     B_{2m+1}(t)=B_m(t)+B_{m+1}(t).
  2. Exact binary bit-run decomposition of p_{k,n} = 2^(2n+k) - 3*2^(n+k-1) + 2^k - 3
     and 2x2 triangular transfer matrix identity for k >= 2, n >= 2.
  3. Exact quadratic formula B_{p_{18,n}}(t) = c0(t) + c1(t)*t^(n-1) + c2(t)*t^(2*(n-1))
     at tA = -4/5 and tB = -2/3.
  4. Unconditional non-monotonicity B_{p_{18,n}}(-4/5) > B_{p_{18,n}}(-2/3) for all n >= 4
     (finite exact cases n=4..11 + exact rational tail dominance for all n >= 12),
     plus sharp threshold failure at n = 3.
  5. Six domain-valid R5 adversarial negative controls (all must fail closed).

Zero bare `assert` statements; deterministic bit-exact output across
`python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
"""

from __future__ import annotations

from fractions import Fraction
import json
import sys
from typing import Callable


class VerificationError(RuntimeError):
    """Raised on any failed mathematical or adversarial invariant."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


# Exact rational evaluation points
T_A = Fraction(-4, 5)
T_B = Fraction(-2, 3)

# Exact quadratic coefficients for k = 18
C0_A = Fraction(-214643574029, 4119873046875)
C1_A = Fraction(672407245904, 20599365234375)
C2_A = Fraction(91092484928, 823974609375)

C0_B = Fraction(-60632411, 1076168025)
C1_B = Fraction(275866016, 3228504075)
C2_B = Fraction(61012288, 358722675)


def stern_b_recursive(m: int, t: Fraction, *, sign_odd: int = 1) -> Fraction:
    """Direct memoized evaluation of Stern's polynomial B_m(t) from the recurrence."""
    memo: dict[int, Fraction] = {0: Fraction(0), 1: Fraction(1)}

    def eval_m(x: int) -> Fraction:
        if x in memo:
            return memo[x]
        if x % 2 == 0:
            val = t * eval_m(x // 2)
        else:
            half = x // 2
            val = eval_m(half) + sign_odd * eval_m(half + 1)
        memo[x] = val
        return val

    return eval_m(m)


def ulas_index(k: int, n: int) -> int:
    """Exact Ulas index p_{k,n} = 2^(2n+k) - 3*2^(n+k-1) + 2^k - 3."""
    require(k >= 2 and n >= 2, f"invalid domain k={k}, n={n}")
    return (1 << (2 * n + k)) - 3 * (1 << (n + k - 1)) + (1 << k) - 3


def ulas_binary_runs(k: int, n: int) -> str:
    """Expected binary expansion 1^(n-1) 0 1 0^(n-1) 1^(k-2) 0 1."""
    return ("1" * (n - 1)) + "01" + ("0" * (n - 1)) + ("1" * (k - 2)) + "01"


def mat_vec(mat: tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]],
            vec: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (
        mat[0][0] * vec[0] + mat[0][1] * vec[1],
        mat[1][0] * vec[0] + mat[1][1] * vec[1],
    )


def m0_pow(t: Fraction, r: int) -> tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]]:
    tr = t ** r
    sr = sum((t ** j for j in range(r)), Fraction(0))
    return ((tr, Fraction(0)), (sr, Fraction(1)))


def m1_pow(t: Fraction, r: int) -> tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]]:
    tr = t ** r
    sr = sum((t ** j for j in range(r)), Fraction(0))
    return ((Fraction(1), sr), (Fraction(0), tr))


def stern_b_bitrun_matrix(k: int, n: int, t: Fraction) -> Fraction:
    """Closed-form 7-stage bit-run transfer-matrix evaluation of B_{p_{k,n}}(t)."""
    v = (Fraction(0), Fraction(1))
    for mat in (
        m1_pow(t, n - 1),
        m0_pow(t, 1),
        m1_pow(t, 1),
        m0_pow(t, n - 1),
        m1_pow(t, k - 2),
        m0_pow(t, 1),
        m1_pow(t, 1),
    ):
        v = mat_vec(mat, v)
    return v[0]


def quad_eval(c0: Fraction, c1: Fraction, c2: Fraction, t: Fraction, n: int) -> Fraction:
    x = t ** (n - 1)
    return c0 + c1 * x + c2 * x * x


def check_tail_dominance(
    n_start: int,
    c0_a: Fraction = C0_A,
    c1_a: Fraction = C1_A,
    c2_a: Fraction = C2_A,
    c0_b: Fraction = C0_B,
    c1_b: Fraction = C1_B,
    c2_b: Fraction = C2_B,
) -> tuple[Fraction, Fraction]:
    """Exact triangle-inequality dominance certificate for all n >= n_start.

    Since c2_a > 0 and tA^(2*(n-1)) >= 0, we have:
      B_A(n) - B_B(n) >= (c0_a - c0_b) - (|c1_a|*(4/5)^(n-1) + |c1_b|*(2/3)^(n-1) + |c2_b|*(4/9)^(n-1)).
    Because (4/5)^r, (2/3)^r, (4/9)^r are strictly decreasing in r, strict positivity
    at n = n_start certifies B_A(n) > B_B(n) for ALL n >= n_start unconditionally.
    """
    require(c2_a > 0, "c2_a must be positive")
    r = n_start - 1
    limit_gap = c0_a - c0_b
    tail_bound = (
        abs(c1_a) * (Fraction(4, 5) ** r)
        + abs(c1_b) * (Fraction(2, 3) ** r)
        + abs(c2_b) * (Fraction(4, 9) ** r)
    )
    require(limit_gap > tail_bound, f"tail dominance fails at n_start={n_start}: gap={limit_gap} <= bound={tail_bound}")
    return limit_gap, tail_bound


def check_all_positive_invariants() -> dict[str, object]:
    require(T_A < T_B, "T_A < T_B failed")

    # 1. Binary bit-run decomposition across (k, n)
    bitrun_checked = 0
    for k in (2, 4, 6, 10, 18):
        for n in range(2, 13):
            idx = ulas_index(k, n)
            expected_bits = ulas_binary_runs(k, n)
            require(bin(idx)[2:] == expected_bits, f"bit-run mismatch at k={k}, n={n}")
            bitrun_checked += 1

    # 2. Direct recurrence vs 7-stage bit-run transfer matrix across multiple (k, n, t)
    matrix_checked = 0
    for k in (4, 8, 18):
        for n in range(2, 10):
            idx = ulas_index(k, n)
            for t in (T_A, T_B, Fraction(1, 2), Fraction(-1, 3)):
                v_rec = stern_b_recursive(idx, t)
                v_mat = stern_b_bitrun_matrix(k, n, t)
                require(v_rec == v_mat, f"matrix mismatch at k={k}, n={n}, t={t}")
                matrix_checked += 1

    # 3. Exact quadratic formula for k = 18 at tA = -4/5 and tB = -2/3 for n = 2..16
    finite_diffs: dict[str, str] = {}
    for n in range(2, 17):
        idx = ulas_index(18, n)
        va_rec = stern_b_recursive(idx, T_A)
        vb_rec = stern_b_recursive(idx, T_B)
        va_quad = quad_eval(C0_A, C1_A, C2_A, T_A, n)
        vb_quad = quad_eval(C0_B, C1_B, C2_B, T_B, n)
        require(va_rec == va_quad, f"quad A mismatch at n={n}")
        require(vb_rec == vb_quad, f"quad B mismatch at n={n}")
        diff = va_quad - vb_quad
        if n == 3:
            require(diff < 0, f"expected sharp threshold failure at n=3, got diff={diff}")
        else:
            require(diff > 0, f"expected strict non-monotonicity at n={n}, got diff={diff}")
        if n <= 12:
            finite_diffs[str(n)] = f"{diff.numerator}/{diff.denominator}"

    # 4. Exact tail-dominance certificate for all n >= 12
    limit_gap, tail_bound_12 = check_tail_dominance(12)
    margin_12 = limit_gap - tail_bound_12
    require(margin_12 > 0, "margin at n=12 must be positive")

    return {
        "bitrun_checked": bitrun_checked,
        "matrix_checked": matrix_checked,
        "quadratic_exact_n_range": [2, 16],
        "n3_sharp_threshold_verified": True,
        "tail_dominance_n_start": 12,
        "limit_gap_exact": f"{limit_gap.numerator}/{limit_gap.denominator}",
        "tail_bound_n12_exact": f"{tail_bound_12.numerator}/{tail_bound_12.denominator}",
        "margin_n12_exact": f"{margin_12.numerator}/{margin_12.denominator}",
        "finite_diffs_n2_to_n12": finite_diffs,
    }


def expect_fail_closed(name: str, fn: Callable[[], None]) -> dict[str, object]:
    try:
        fn()
    except VerificationError as exc:
        return {"control": name, "caught": True, "reason": str(exc)}
    raise VerificationError(f"R5 adversarial control {name!r} was NOT caught (false pass)!")


def run_r5_controls() -> list[dict[str, object]]:
    controls: list[dict[str, object]] = []

    # Control 1: Claim non-monotonicity at sharp threshold n=3 (must fail closed)
    def ctrl_n3_false_nonmonotone() -> None:
        idx = ulas_index(18, 3)
        va = stern_b_recursive(idx, T_A)
        vb = stern_b_recursive(idx, T_B)
        require(va > vb, "n=3 has B(-4/5) < B(-2/3)")

    controls.append(expect_fail_closed("R5_1_n3_sharp_threshold_mutation", ctrl_n3_false_nonmonotone))

    # Control 2: Perturb evaluation point tB = -2/3 -> tB' = 0 (where B_{p_{18,4}}(-4/5) < 0 < B_{p_{18,4}}(0))
    def ctrl_perturbed_eval_point() -> None:
        idx = ulas_index(18, 4)
        va = stern_b_recursive(idx, T_A)
        vb_bad = stern_b_recursive(idx, Fraction(0, 1))
        require(va > vb_bad, "perturbed tB=0 fails non-monotonicity inequality at n=4")

    controls.append(expect_fail_closed("R5_2_perturbed_tB_point", ctrl_perturbed_eval_point))

    # Control 3: Mutated Stern recurrence sign B_{2m+1} = B_m - B_{m+1}
    def ctrl_mutated_recurrence_sign() -> None:
        idx = ulas_index(18, 4)
        va_bad = stern_b_recursive(idx, T_A, sign_odd=-1)
        va_quad = quad_eval(C0_A, C1_A, C2_A, T_A, 4)
        require(va_bad == va_quad, "mutated recurrence diverges from quadratic formula")

    controls.append(expect_fail_closed("R5_3_mutated_stern_recurrence_sign", ctrl_mutated_recurrence_sign))

    # Control 4: Wrong parameter k=16 claimed to match k=18 quadratic closed form
    def ctrl_wrong_k_parameter() -> None:
        idx_k16 = ulas_index(16, 4)
        va_k16 = stern_b_recursive(idx_k16, T_A)
        va_k18 = quad_eval(C0_A, C1_A, C2_A, T_A, 4)
        require(va_k16 == va_k18, "k=16 index diverges from k=18 closed form")

    controls.append(expect_fail_closed("R5_4_wrong_k16_index_substitution", ctrl_wrong_k_parameter))

    # Control 5: Perturbed quadratic constant c0_A (+1 in numerator)
    def ctrl_mutated_c0_coeff() -> None:
        c0_bad = Fraction(C0_A.numerator + 1, C0_A.denominator)
        va_rec = stern_b_recursive(ulas_index(18, 5), T_A)
        va_bad = quad_eval(c0_bad, C1_A, C2_A, T_A, 5)
        require(va_rec == va_bad, "mutated c0_A fails exact equality at n=5")

    controls.append(expect_fail_closed("R5_5_mutated_c0_numerator", ctrl_mutated_c0_coeff))

    # Control 6: Premature tail-dominance claim at n_start = 11 (triangle bound exceeds limit gap)
    def ctrl_premature_tail_n11() -> None:
        check_tail_dominance(11)

    controls.append(expect_fail_closed("R5_6_premature_tail_bound_n11", ctrl_premature_tail_n11))

    return controls


def main() -> int:
    pos = check_all_positive_invariants()
    r5 = run_r5_controls()
    report = {
        "target": "UlasStern18",
        "status": "PASS",
        "exact_arithmetic": "int_and_fractions_only",
        "positive_checks": pos,
        "r5_controls_caught": len(r5),
        "r5_controls_total": len(r5),
        "r5_details": r5,
    }
    sys.stdout.write(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
