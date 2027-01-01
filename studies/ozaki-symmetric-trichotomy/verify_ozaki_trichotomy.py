"""Exact integer checks for the Ozaki symmetric trichotomy.

Stdlib only. Exact int and Fraction checks. Three-mode stdout is the receipt.
"""

from __future__ import annotations

import math
import sys
from fractions import Fraction


def fail(msg: str) -> None:
    sys.stderr.write(msg + "\n")
    raise SystemExit(1)


def need(cond: bool, msg: str) -> None:
    if not cond:
        fail(msg)


def dot(xs: list[int], ys: list[int]) -> int:
    total = 0
    for a, b in zip(xs, ys):
        total += a * b
    return total


def round_nearest_even(z: int) -> int:
    sign = 1 if z >= 0 else -1
    n = abs(z)
    limit = 1 << 53
    if n <= limit:
        return sign * n
    k = n.bit_length() - 1
    unit = 1 << (k - 52)
    q, r = divmod(n, unit)
    half = unit // 2
    if r < half:
        rounded = q * unit
    elif r > half:
        rounded = (q + 1) * unit
    elif q % 2 == 0:
        rounded = q * unit
    else:
        rounded = (q + 1) * unit
    return sign * rounded


def fp64_dot(xs: list[int], ys: list[int]) -> int:
    acc = 0
    for a, b in zip(xs, ys):
        acc = round_nearest_even(acc + a * b)
    return acc


def egcd(a: int, b: int) -> tuple[int, int, int]:
    if b == 0:
        return a, 1, 0
    g, s, t = egcd(b, a % b)
    return g, t, s - (a // b) * t


def crt_pair(a1: int, m1: int, a2: int, m2: int) -> tuple[int, int]:
    g, s, _t = egcd(m1, m2)
    need(g == 1, "moduli not coprime")
    diff = a2 - a1
    need(diff % g == 0, "residues disagree")
    k = (diff // g * s) % m2
    return a1 + m1 * k, m1 * m2


def center(value: int, modulus: int) -> int:
    half = modulus // 2
    r = value % modulus
    if r > half:
        r -= modulus
    return r


def main() -> None:
    n = 152642
    beta = 17
    slices = 6
    one = n * (2**beta - 1) ** 2
    concat = 2 * one
    sum_first = n * (2 ** (beta + 1) - 2) ** 2
    pow52 = 2**52
    pow53 = 2**53
    exact_max = pow53 - 1
    lines: list[str] = []

    def emit(key: str, value: object) -> None:
        lines.append(f"{key} {value}")

    need(one < n * 2 ** (2 * beta), "one slice not under the loose envelope")
    need(sum_first == 4 * one, "sum-first is not four one-slice dots")
    need(2**17 <= n < 2**18, "stage front not in (2^17, 2^18]")
    need(n.bit_length() == 18, "ceil log2 of the stage front")
    need(one == 2622329577952322, "one-slice value")
    need(one < pow52 < pow53, "one slice misses the 2^52 headroom")
    need(pow52 - one == 1881270049418174, "headroom")
    need(concat == 5244659155904644, "concat value")
    need(concat < pow53, "concat does not fit under 2^53")
    need(pow53 - concat == 3762540098836348, "concat slack")
    need(sum_first == 10489318311809288, "sum-first value")
    need(sum_first - pow53 == 1482119057068296, "excess over 2^53")
    need(sum_first - exact_max == 1482119057068297, "excess over 2^53-1")
    need((sum_first - exact_max) - (sum_first - pow53) == 1, "excesses differ by 1")
    paired_unit = (2**18 - 2) ** 2
    need(131074 * paired_unit <= exact_max < 131075 * paired_unit, "paired n max")
    need(slices * (slices + 1) // 2 == 21, "triangle")
    need(slices * slices == 36, "square")
    need(36 * 7 == 21 * 12, "savings 12/7")
    need(Fraction(36, 21) == Fraction(12, 7), "savings fraction")
    for s in range(2, 40):
        need(s * (s + 1) // 2 < s * s, f"triangle not strict at {s}")
        need((s * (s + 1) // 2) * (2 * s) == s * s * (s + 1), f"ratio at {s}")

    loose = n * 2 ** (2 * beta)
    need(loose < pow52, "loose envelope not under 2^52")
    need(2 * loose < pow53, "doubled loose envelope not under 2^53")
    need(n <= 2 ** (52 - 2 * beta), "stage n is past the doubled-loose threshold")
    need(not (pow53 < 2 * n * 2 ** (2 * beta)), "doubled loose should still fit")

    tree = 70568
    need(tree.bit_length() == 17, "tree ceil log2")
    need((53 - tree.bit_length()) // 2 == 18, "tree beta")
    tree_one = tree * (2**18 - 1) ** 2
    tree_pair = tree * (2**19 - 2) ** 2
    need(tree_one <= exact_max < tree_pair, "tree one fits and pair overflows")
    tree_unit = (2**19 - 2) ** 2
    need(32768 * tree_unit <= exact_max < 32769 * tree_unit, "tree paired n max")
    need(n * (2**17 - 2) ** 2 <= exact_max, "16-bit sum-first does not fit")

    need(6 * 17 == 102 < 106 <= 7 * 17, "102 and 106 bit covers")
    need(7 * 7 == 49 and 7 * 8 // 2 == 28, "106-bit square and triangle")
    need(6 * 16 < 102 <= 7 * 16 and 7 * 16 == 112, "16-bit cover of 102")
    need(2 * n == 305284, "concat inner length")
    need((2 * n).bit_length() == 19, "ceil log2 of 2n")
    need((53 - (2 * n).bit_length()) // 2 == 17, "beta stays 17 at inner length 2n")
    need(6 + 2 * 15 == 36, "concat width-K equivalent")

    a = 2**52 + 1
    b = 2**52
    c = 2**52
    det = a * c - b * b
    det_flip = a * (c - 1) - b * b
    need(det == 2**52 and det > 0 and a > 0, "witness not positive definite")
    need(det_flip == -1 and a > 0, "one-ULP witness not indefinite")
    need((c - (c - 1)) == 1 == 2 ** (52 - 52), "perturbation is one ULP")
    need(Fraction(a, 1) * Fraction(c, 1) - Fraction(b, 1) ** 2 == Fraction(det), "rational det")

    large = 2**27
    eight_x = [large, large, 1, 1, 1, large, large, 1]
    eight_y = [large, large, -1, -1, -1, -large, -large, 1]
    six_x = [large, large, 1, large, large, 1]
    six_y = [large, large, 3, -large, -large, -1]
    eight_exact = dot(eight_x, eight_y)
    six_exact = dot(six_x, six_y)
    eight_fp = fp64_dot(eight_x, eight_y)
    six_fp = fp64_dot(six_x, six_y)
    need(eight_exact == -2 and eight_fp == 1, "eight-term sign flip")
    need(six_exact == 2 and six_fp == -1, "six-term sign flip")
    need(round_nearest_even(2**55 - 1) == 2**55, "round 2^55-1")
    need(round_nearest_even(2**55 + 3) == 2**55, "round 2^55+3")

    g5, s5, t5 = egcd(5, 7)
    need(g5 == 1 and 5 * s5 + 7 * t5 == 1, "bezout 5,7")
    modulus = 5 * 7 * 11
    residues = [42 % p for p in (5, 7, 11)]
    acc, mod = residues[0], 5
    for residue, prime in zip(residues[1:], (7, 11)):
        acc, mod = crt_pair(acc, mod, residue, prime)
    recovered = center(acc, mod)
    need(mod == modulus and recovered == 42, "CRT reconstruction of 42")
    need(abs(recovered) * 2 < modulus, "centered representative")

    prod = (2**53 - 1) ** 2 * 2**4090
    summed = 2**24 * prod
    aligned = 2 * 2**24 * (2**53 - 1) ** 2
    need(1024 + 1074 == 2098, "single Kulisch exponent")
    need(2098 + 2098 + ((1 << 24).bit_length() - 1) == 4220, "unaligned width")
    need(2**4219 <= summed < 2**4220 < 2**4221, "unaligned sum window")
    need(prod < 2**4196, "one product under 2^4196")
    need(aligned == 2**131 - 2**79 + 2**25 < 2**131, "aligned window")

    need((2**85 + 1) * (2**85 + 3) == 2**170 + 2**87 + 3, "sparse limb")
    signed = (-3 + 5 * 2**17) * (7 - 2**17)
    need(signed == -85894365205, "signed concat")
    toy = dot([1000, -300, 50, -7, 19], [-80, 400, -2, 19, 6])
    need(toy == -200119, "toy dot")
    ratio = Fraction(concat, pow53)
    need(ratio == Fraction(1311164788976161, 2251799813685248), "reduced concat ratio")
    need(math.gcd(1311164788976161, 2251799813685248) == 1, "ratio in lowest terms")

    emit("stage_n", n)
    emit("beta", beta)
    emit("one_slice", one)
    emit("concat", concat)
    emit("sum_first", sum_first)
    emit("excess_over_2_53", sum_first - pow53)
    emit("excess_over_2_53_minus_1", sum_first - exact_max)
    emit("paired_n_max", exact_max // paired_unit)
    emit("triangle", 21)
    emit("square", 36)
    emit("savings", "12/7")
    emit("tree_beta", 18)
    emit("eight_exact", eight_exact)
    emit("eight_fp64", eight_fp)
    emit("six_exact", six_exact)
    emit("six_fp64", six_fp)
    emit("witness_det", det)
    emit("witness_det_flip", det_flip)
    emit("kulisch_sum_bits", summed.bit_length())
    emit("aligned_bits_bound", 131)
    emit("crt_modulus", modulus)
    emit("crt_recovered", recovered)
    lines.append("ALL_OZAKI_TRICHOTOMY_CHECKS_PASS")
    sys.stdout.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
