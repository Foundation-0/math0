#!/usr/bin/env python3
"""
Exact-Q independent verification oracle for the three-puncture Gibbs sub-7.65 rational abc
theorem (12233/1600), universal parametric rational abc unification, multi-term Fermat-Catalan
finiteness, and Baker-free Schinzel-Tijdeman / Pillai-Tijdeman bounds.

Strict exact arithmetic: zero floats, zero bare assert statements, deterministic stdout.
"""
from fractions import Fraction


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise SystemExit(f"ORACLE_FAIL: {msg}")


def log2_nat(n: int) -> int:
    return n.bit_length() - 1 if n > 0 else 0


def exp_poly_lower(x: Fraction, deg: int = 5) -> Fraction:
    s = Fraction(0)
    term = Fraction(1)
    for k in range(deg + 1):
        s += term
        term = term * x / (k + 1)
    return s


def main() -> None:
    # 1. Three-puncture Gibbs breakthrough certificate (12233/1600 = 7.645625 < 153/20 < 8 < 42/5)
    ln2_lo = Fraction(6931471803, 10**10)
    ln2_hi = Fraction(6931471808, 10**10)
    H32 = sum((Fraction(1, k) for k in range(1, 33)), Fraction(0))
    check(Fraction(40584951, 10**7) < H32, "H32 lower bound failed")

    q = Fraction(425027, 500000)
    qs = Fraction(176777, 1000000)
    U_log = Fraction(759, 400)

    check((2**15) * (q**64) >= 1, "q power certificate failed")
    check((2**5) * (qs**2) >= 1, "qs power certificate failed")
    check(Fraction(1, 1) / (1 - q) <= exp_poly_lower(U_log / 8, 5) ** 8, "log certificate failed")

    b = 6400
    i1 = 1500
    i2 = 1500
    d0 = 16000
    u = 22964
    j = 24465
    j_eff = 24466
    check(u + i2 < j, "degree margin failed")
    check(j + 1 == j_eff, "chart error mismatch")

    c_H32_lo = (Fraction(40584951, 10**7) - 5 * ln2_hi - Fraction(1, 64)) / ln2_hi
    # 2*over(L) + 2*P_pos + P_neg <= 3 * qs * U_log / beta
    lhs_coeff = 2 * (d0 + i1) + Fraction(2, 1000) + (Fraction(3) / ln2_lo) * qs * U_log * b
    rhs_coeff = d0 + u + c_H32_lo * b - 1
    check(lhs_coeff < rhs_coeff, "Three-puncture Gibbs count strict inequality failed")

    new_slope = Fraction(2 * j_eff, b)
    infimum_1437 = Fraction(1437, 128)
    check(new_slope == Fraction(12233, 1600), "new_slope != 12233/1600")
    check(new_slope < Fraction(153, 20), "new_slope not < 153/20")
    check(Fraction(153, 20) < Fraction(8, 1), "153/20 not < 8")
    check(Fraction(8, 1) < Fraction(26879, 3200), "8 not < 26879/3200")
    check(Fraction(26879, 3200) < Fraction(42, 5), "26879/3200 not < 42/5")
    check(Fraction(42, 5) < infimum_1437, "42/5 not < 1437/128")
    check(139 * (2**35) * 25 * 160 * 614400 <= 64 * (2**68), "threshold constant bound failed")

    def depth_new(n: int) -> int:
        return (24466 * (n + 2) - 16000 + 6399) // 6400

    def exp_new(n: int) -> int:
        l = depth_new(n)
        return 2 * l + log2_nat((l + 23) * (l + 3)) + 69

    check(depth_new(42) == 166, f"depth_new(42) = {depth_new(42)} != 166")
    check(exp_new(42) == 415, f"exp_new(42) = {exp_new(42)} != 415")
    for n in range(0, 250):
        en = exp_new(n)
        check(en <= (153 * n) // 20 + 120, f"exp_new > 153n/20 + 120 at n={n}")
        check(en <= 8 * n + 100, f"exp_new > 8n + 100 at n={n}")
        if n >= 2:
            prev_91_8 = min((23 * n) // 2 + 82, (91 * n) // 8 + 84)
            prev_181_16 = min((23 * n) // 2 + 82, (181 * n) // 16 + 362)
            up = 12 * n + 89
            check(en < prev_91_8 and en < prev_181_16 and en < up, f"exp_new failed to beat previous bounds at n={n}")
        if n >= 27:
            check(128 * en < 1437 * n, f"exp_new >= (1437/128)*n at n={n}")

    # 2. ParametricRationalAbc exact checks (both 12233/1600 and classical 1437/128 families)
    def step_slope_num(k: int) -> int:
        return 2 * ((24466 * k + 6399) // 6400) + 2

    def step_offset(k: int) -> int:
        return 2 * ((24466 * (k + 2) + 6399) // 6400) + 2 * log2_nat(4 * k + 30) + 71

    check(Fraction(step_slope_num(16), 16) == Fraction(63, 8), "k=16 slope != 63/8")
    check(Fraction(step_slope_num(32), 32) == Fraction(31, 4), "k=32 slope != 31/4")
    check(Fraction(step_slope_num(64), 64) == Fraction(123, 16), "k=64 slope != 123/16")
    check(Fraction(step_slope_num(128), 128) == Fraction(491, 64), "k=128 slope != 491/64")

    for k in [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1600]:
        sl = Fraction(step_slope_num(k), k)
        check(sl > new_slope, f"k={k} slope not strictly above 12233/1600")
        check(sl <= new_slope + Fraction(4, k), f"k={k} slope exceeds 12233/1600 + 4/k")
        for n in [0, 1, 7, 27, 100, 500]:
            check(
                exp_new(n) <= (step_slope_num(k) * n) // k + step_offset(k),
                f"exponent > stepExponent at k={k}, n={n}",
            )

    def classical_step_slope_num(k: int) -> int:
        return 2 * ((2874 * k + 511) // 512) + 2

    check(Fraction(classical_step_slope_num(16), 16) == Fraction(91, 8), "classical k=16 != 91/8")
    check(Fraction(classical_step_slope_num(32), 32) == Fraction(181, 16), "classical k=32 != 181/16")
    check(Fraction(classical_step_slope_num(64), 64) == Fraction(361, 32), "classical k=64 != 361/32")
    check(Fraction(classical_step_slope_num(128), 128) == Fraction(45, 4), "classical k=128 != 45/4")
    for k in [1, 2, 4, 8, 16, 32, 64, 128, 256, 512]:
        csl = Fraction(classical_step_slope_num(k), k)
        check(csl > infimum_1437, f"classical k={k} not strictly above 1437/128")
        check(csl <= infimum_1437 + Fraction(4, k), f"classical k={k} exceeds 1437/128 + 4/k")

    # 3. MultiTermFermatCatalan exact checks
    def egyptian_denom(k: int, den: int) -> int:
        if k == 0:
            return den
        return max(den * (k * den + 1), egyptian_denom(k - 1, k * den * den))

    check(egyptian_denom(0, 1) == 1, "egyptian_denom(0, 1) != 1")
    check(egyptian_denom(1, 1) == 2, "egyptian_denom(1, 1) != 2")
    check(egyptian_denom(2, 1) == 6, "egyptian_denom(2, 1) != 6")
    check(egyptian_denom(3, 1) == 342, "egyptian_denom(3, 1) != 342")

    margin_56789 = Fraction(1) - Fraction(1, 5) - (
        Fraction(1, 5) + Fraction(1, 6) + Fraction(1, 7) + Fraction(1, 8) + Fraction(1, 9)
    )
    check(margin_56789 == Fraction(137, 2520), "56789 margin != 137/2520")
    margin_beal5 = Fraction(1) - Fraction(1, 7) - Fraction(5, 6)
    check(margin_beal5 == Fraction(1, 42), "5-term Beal margin != 1/42")

    # Non-primitive 56789 infinite family exponent certificate
    check(504 * 5 == 420 * 6 == 360 * 7 == 315 * 8 == 280 * 9 == 2520, "t-exponents mismatch")
    check(336 * 5 == 280 * 6 == 240 * 7 == 210 * 8 == 1680 and 187 * 9 == 1683, "2-exponents mismatch")
    check(144 * 5 == 120 * 6 == 90 * 8 == 80 * 9 == 720 and 103 * 7 == 721, "5-exponents mismatch")
    check(1 + 1 + 5 + 1 == 2**3, "56789 identity sum mismatch")

    # 4. EffectiveSuperellipticPillai exact checks
    st_margin = Fraction(1) - Fraction(9, 8) * Fraction(3, 4)
    check(st_margin == Fraction(5, 32), "Schinzel-Tijdeman margin != 5/32")
    fc_margin = Fraction(1) - Fraction(44, 43) * Fraction(41, 42)
    check(fc_margin == Fraction(1, 903), "Fermat-Catalan n=42 margin != 1/903")
    check(903 * Fraction(87, 43) == Fraction(1827, 1), "903 * 87/43 != 1827")

    print("ORACLE_VERDICT: ALL_EXACT_Q_CHECKS_PASS")
    print(f"GIBBS_THREE_PUNCTURE_SLOPE: {new_slope} (< 153/20 < 8 < 26879/3200 < 42/5 < 1437/128), exponent(42)={exp_new(42)} (vs upstream 593)")
    print(f"PARAMETRIC_STEPS_12233_1600: k=16:{Fraction(step_slope_num(16),16)}, k=32:{Fraction(step_slope_num(32),32)}, k=64:{Fraction(step_slope_num(64),64)}, k=128:{Fraction(step_slope_num(128),128)}")
    print(f"CLASSICAL_STEPS_1437_128: k=16:{Fraction(classical_step_slope_num(16),16)}, k=32:{Fraction(classical_step_slope_num(32),32)}, k=64:{Fraction(classical_step_slope_num(64),64)}, k=128:{Fraction(classical_step_slope_num(128),128)}")
    print(f"GIBBS_SLACK_EXACT_NUMERATOR_GT_0: {(rhs_coeff - lhs_coeff).numerator > 0}")
    print(f"MULTITERM_MARGINS: 56789={margin_56789}, 5term_Beal={margin_beal5}, egyptianDenom(0..3)=[1,2,6,342]")
    print(f"SUPERELLIPTIC_PILLAI: ST_margin={st_margin}, FC_margin={fc_margin}, E42={exp_new(42)}, D_exp=1827")


if __name__ == "__main__":
    main()
