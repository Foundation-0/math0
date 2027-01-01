#!/usr/bin/env python3
"""Exact Fraction cross-check of the three-wall dilation lattice.

Stdlib only. Prints one stable receipt.
"""

from __future__ import annotations

from fractions import Fraction
import sys


def dil_exp(dim: int, alpha: Fraction) -> Fraction:
    return 1 - Fraction(dim) / (4 * alpha)


def energy(dim: int, alpha: Fraction) -> Fraction:
    return Fraction(dim + 2) / (2 * alpha) - 2


def velocity(alpha: Fraction) -> Fraction:
    return 2 * alpha - 1


def lambda_ess(weight: Fraction) -> Fraction:
    return 1 + Fraction(4, 5) * weight


def radial_sigma(weight: Fraction) -> Fraction:
    return 2 * weight + Fraction(3, 2)


def sign_of(value: Fraction) -> int:
    if value < 0:
        return -1
    if value > 0:
        return 1
    return 0


FAILURES: list[str] = []
CHECKS = 0


def check(cond: bool, msg: str) -> None:
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILURES.append(msg)


def cross_couple(n: int, zone, force, weight, center: int) -> int:
    total = 0
    for i in range(n):
        if zone(i) and force(i):
            total += weight(i) - center
    return total


def singular_shell(weight: int, index: int) -> int:
    radius_sq = (index + 1) * (index + 1)
    return -(weight * weight) * radius_sq


def main() -> int:
    ns = Fraction(1, 1)
    lions = Fraction(5, 4)
    half = Fraction(1, 2)
    five_eighths = Fraction(5, 8)
    three_quarters = Fraction(3, 4)

    check(dil_exp(3, ns) == Fraction(1, 4), "ns dil")
    check(dil_exp(3, ns) > 0, "ns supercritical")
    check(energy(3, ns) == Fraction(1, 2), "ns energy")
    check(velocity(ns) == 1, "ns velocity")
    check(half < three_quarters < ns < Fraction(5, 4), "ns sits between walls")
    check(velocity(ns) > 0 and dil_exp(3, ns) > 0 and energy(3, ns) > 0, "ns three walls")

    check(dil_exp(3, lions) == Fraction(2, 5), "lions dil")
    check(energy(3, lions) == 0, "lions energy vanishes")
    check(not (energy(3, lions) > 0), "lions edge misses a wall")

    check(dil_exp(2, half) == 0, "critical sqg dil")
    check(velocity(half) == 0, "critical sqg velocity")
    check(not (dil_exp(2, half) > 0 and velocity(half) > 0), "critical sqg not three walls")

    check(dil_exp(2, ns) == Fraction(1, 2), "2d alpha-one dil")
    check(dil_exp(2, ns) > 0, "2d alpha-one supercritical")

    check(dil_exp(4, ns) == 0, "4d ns critical")
    check(velocity(ns) > 0 and energy(4, ns) > 0 and dil_exp(4, ns) == 0, "4d misses h1")

    check(dil_exp(3, half) == Fraction(-1, 2), "hypo half")
    check(dil_exp(3, half) < 0, "hypo subcritical")
    check(half < three_quarters, "half below 3/4")

    samples = [
        Fraction(1, 5),
        Fraction(1, 2),
        Fraction(3, 4),
        Fraction(4, 5),
        Fraction(1, 1),
        Fraction(5, 4),
        Fraction(5, 8),
        Fraction(7, 3),
        Fraction(9, 2),
    ]
    for alpha in samples:
        got = dil_exp(3, alpha) < 0
        expect = alpha < three_quarters
        check(got == expect, f"hypo trichotomy {alpha}")

    for dim in (1, 2, 3, 4, 5):
        for alpha in samples:
            value = dil_exp(dim, alpha)
            check((value < 0) == (4 * alpha < dim), f"neg {dim} {alpha}")
            check((value == 0) == (4 * alpha == dim), f"zero {dim} {alpha}")
            check((value > 0) == (4 * alpha > dim), f"pos {dim} {alpha}")
            check(sign_of(value) == sign_of(4 * alpha - dim), f"sign {dim} {alpha}")
            check(2 * value + energy(dim, alpha) == 1 / alpha, f"balance {dim} {alpha}")
            check((velocity(alpha) > 0) == (alpha > half), f"velocity {alpha}")
            check((energy(dim, alpha) > 0) == (alpha < Fraction(dim + 2, 4)), f"energy {dim} {alpha}")

    for dim in (2, 3, 4):
        check(dil_exp(dim, ns) > dil_exp(dim + 1, ns), f"antitone dim {dim}")
    check(dil_exp(3, ns) < dil_exp(3, lions), "monotone alpha ns to lions")
    check(dil_exp(2, half) < dil_exp(2, five_eighths), "monotone alpha sqg to mod")

    check(velocity(five_eighths) == Fraction(1, 4), "mod velocity")
    check(dil_exp(2, five_eighths) == Fraction(1, 5), "mod dil")
    check(energy(2, five_eighths) == Fraction(6, 5), "mod energy")
    q_diss = 1 / (2 * five_eighths)
    check(q_diss == Fraction(4, 5), "mod q")
    check(1 - q_diss == Fraction(1, 5), "mod amplitude")
    check(
        velocity(five_eighths) > 0 and dil_exp(2, five_eighths) > 0 and energy(2, five_eighths) > 0,
        "mod three walls",
    )
    check(dil_exp(3, five_eighths) == Fraction(-1, 5), "mod in 3d")
    check(dil_exp(3, five_eighths) < 0, "mod 3d subcritical")
    check((-2) * Fraction(-1, 4) == Fraction(1, 2), "scalar square power")
    check(Fraction(-1, 5) + Fraction(4, 5) == Fraction(3, 5), "gradient exponent")

    threshold = Fraction(-5, 4)
    check(lambda_ess(threshold) == 0, "lambda at threshold")
    check(lambda_ess(Fraction(-3, 2)) == Fraction(-1, 5), "lambda at -3/2")
    check(lambda_ess(Fraction(-1, 1)) == Fraction(1, 5), "lambda at -1")
    check(lambda_ess(0) == 1, "lambda unweighted")
    check(radial_sigma(0) == Fraction(3, 2), "radial unweighted")
    check(not (radial_sigma(0) < -1), "unweighted scalar outside")
    weights = [
        Fraction(-3, 1),
        Fraction(-2, 1),
        Fraction(-3, 2),
        Fraction(-5, 4),
        Fraction(-6, 5),
        Fraction(-1, 1),
        Fraction(-1, 2),
        Fraction(0, 1),
        Fraction(1, 4),
        Fraction(2, 1),
    ]
    for weight in weights:
        check((lambda_ess(weight) < 0) == (weight < threshold), f"lambda sign {weight}")
        check((radial_sigma(weight) < -1) == (weight < threshold), f"radial sign {weight}")
        check((lambda_ess(weight) < 0) == (radial_sigma(weight) < -1), f"lambda radial {weight}")
        check(
            sign_of(lambda_ess(weight))
            == sign_of(Fraction(5 * weight.denominator + 4 * weight.numerator, 1)),
            f"lambda num {weight}",
        )

    def zone_only0(i: int) -> bool:
        return i == 0

    def force_away(i: int) -> bool:
        return i == 1

    def force_01(i: int) -> bool:
        return i == 0 or i == 1

    def weight_at0(i: int) -> int:
        if i == 0:
            return 3
        return 8

    def always(flag: bool):
        return lambda _i: flag

    def constant(value: int):
        return lambda _i: value

    check(cross_couple(4, zone_only0, force_away, weight_at0, 1) == 0, "disjoint couple")
    check(cross_couple(1, always(True), always(True), constant(1), 0) == 1, "overlap witness")
    check(cross_couple(2, zone_only0, force_01, weight_at0, 1) == 2, "two site witness")
    check(cross_couple(3, always(True), always(True), constant(7), 7) == 0, "constant overlap")
    overlapped = False
    for i in range(4):
        if zone_only0(i) and force_away(i):
            overlapped = True
    check(not overlapped, "disjoint excludes overlap")

    for weight in (-4, -1, 1, 2, 5):
        for index in range(0, 7):
            shell = singular_shell(weight, index)
            check(shell < 0, f"singular {weight} {index}")
            smooth_den = (index + 1) * (index + 1) + 1
            check(shell * smooth_den < shell, f"singular below smooth {weight} {index}")
        bound = -1000 * weight * weight
        witness = abs(bound) + 2
        check(singular_shell(weight, witness) < bound, f"unbounded {weight}")

    for weight in (-3, 0, 4):
        for amplitude in (-2, 0, 5):
            for radius_sq in (0, 1, 6):
                gap = (weight * weight) * (amplitude * amplitude) * radius_sq
                check(gap >= 0, f"gap {weight} {amplitude} {radius_sq}")
                check((1 + radius_sq) * (-(weight * weight * amplitude * amplitude))
                      + (weight * weight * amplitude * amplitude) * radius_sq
                      == -(weight * weight * amplitude * amplitude),
                      f"smooth identity {weight} {amplitude} {radius_sq}")

    shells_g = (1, -2, 3)
    shells_r = (0, 2, 5)
    gap_sum = 0
    bound_sum = 0
    sq_sum = 0
    ww = 3 * 3
    for g_val, r_val in zip(shells_g, shells_r):
        gap_sum += ww * (g_val * g_val) * r_val
        bound_sum += -ww * (g_val * g_val)
        sq_sum += g_val * g_val
    check(gap_sum >= 0, "gap sum")
    check(bound_sum == -ww * sq_sum, "negative weight factors")

    check(19 ** 4 < 32 * (8 ** 4), "fourth lower")
    check(32 * (5 ** 4) < 12 ** 4, "fourth upper")
    check(Fraction(12, 5) - Fraction(19, 8) == Fraction(1, 40), "root bound gap")
    check(19 ** 4 == 130321, "19^4")
    check(32 * (8 ** 4) == 131072, "32*8^4")
    check(32 * (5 ** 4) == 20000, "32*5^4")
    check(12 ** 4 == 20736, "12^4")

    lines = [
        "THREE_WALL_PDE_R4",
        f"family_ns3d_dil={dil_exp(3, ns)}",
        f"family_lions_dil={dil_exp(3, lions)}",
        f"family_lions_energy={energy(3, lions)}",
        f"family_sqg_critical_dil={dil_exp(2, half)}",
        f"family_sqg_alpha1_dil={dil_exp(2, ns)}",
        f"family_ns4d_dil={dil_exp(4, ns)}",
        f"family_hypo_dil={dil_exp(3, half)}",
        f"family_modsqg_dil={dil_exp(2, five_eighths)}",
        f"family_modsqg_velocity={velocity(five_eighths)}",
        f"family_modsqg_energy={energy(2, five_eighths)}",
        f"family_modsqg_3d_dil={dil_exp(3, five_eighths)}",
        f"lambda_threshold={lambda_ess(threshold)}",
        f"lambda_neg3_2={lambda_ess(Fraction(-3, 2))}",
        f"lambda_neg1={lambda_ess(-1)}",
        "overlap_witness=1",
        "two_site_witness=2",
        "disjoint_witness=0",
        "beat_19_4=130321",
        "beat_32_8_4=131072",
        "beat_32_5_4=20000",
        "beat_12_4=20736",
        "bound_gap=1/40",
        f"checks={CHECKS}",
        f"failures={len(FAILURES)}",
        "STATUS=PASS" if not FAILURES else "STATUS=FAIL",
    ]
    sys.stdout.write("\n".join(lines) + "\n")
    if FAILURES:
        sys.stdout.write("\n".join(FAILURES) + "\n")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
