#!/usr/bin/env python3
"""Companion checks for the pure-Init mixed-radix CRT module.

Integer arithmetic is the reference. Failures write one line and raise
SystemExit. Output is deterministic across interpreter modes.
"""

from __future__ import annotations

import sys
from pathlib import Path


def fail(message: str) -> None:
    sys.stdout.write("FAIL %s\n" % message)
    raise SystemExit(1)


def require(cond: bool, message: str) -> None:
    if not cond:
        fail(message)


class LCG:
    def __init__(self, seed: int) -> None:
        self.state = seed % (1 << 31)

    def next(self) -> int:
        self.state = (1103515245 * self.state + 12345) % (1 << 31)
        return self.state

    def signed(self, span: int) -> int:
        return (self.next() % (2 * span + 1)) - span


def egcd(a: int, b: int) -> tuple[int, int, int]:
    if b == 0:
        return abs(a), 1 if a >= 0 else -1, 0
    g, x, y = egcd(b, a % b)
    return g, y, x - (a // b) * y


def garner_recon(r0: int, r1: int, m0: int, m1: int, inv: int) -> int:
    return r0 + m0 * (((r1 - r0) * inv) % m1)


def bmod(value: int, modulus: int) -> int:
    residue = value % modulus
    if residue < (modulus + 1) // 2:
        return residue
    return residue - modulus


def hurwitz_mul(x: tuple[int, int, int, int], y: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    a0, a1, a2, a3 = x
    b0, b1, b2, b3 = y
    c0 = (
        a0 * b0
        - a1 * b1
        - a1 * b2
        - a1 * b3
        + a2 * b1
        - a2 * b2
        - a3 * b2
        - a3 * b3
    )
    c1 = a0 * b1 + a1 * b0 - a1 * b2 + a2 * b1 + a2 * b3 + a3 * b1 - a3 * b2
    c2 = a0 * b2 - a1 * b2 - a1 * b3 + a2 * b0 + a2 * b1 + a2 * b3 + a3 * b1
    c3 = (
        a0 * b3
        + 2 * a1 * b2
        + a1 * b3
        - 2 * a2 * b1
        - a2 * b3
        + a3 * b0
        - a3 * b1
        + a3 * b2
        + a3 * b3
    )
    return (c0, c1, c2, c3)


def hurwitz_scale(n: int, x: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    return (n * x[0], n * x[1], n * x[2], n * x[3])


def all_even_tuple(value: tuple[int, ...]) -> bool:
    return all(coord % 2 == 0 for coord in value)


PI = (1, 1, 0, 0)
I_BASIS = (0, 1, 0, 0)


def zorn_mul(x: tuple[int, ...], y: tuple[int, ...]) -> tuple[int, ...]:
    a, b, u1, u2, u3, v1, v2, v3 = x
    c, d, w1, w2, w3, z1, z2, z3 = y
    return (
        a * c + (u1 * z1 + u2 * z2 + u3 * z3),
        b * d + (v1 * w1 + v2 * w2 + v3 * w3),
        a * w1 + d * u1 - (v2 * z3 - v3 * z2),
        a * w2 + d * u2 - (v3 * z1 - v1 * z3),
        a * w3 + d * u3 - (v1 * z2 - v2 * z1),
        c * v1 + b * z1 + (u2 * w3 - u3 * w2),
        c * v2 + b * z2 + (u3 * w1 - u1 * w3),
        c * v3 + b * z3 + (u1 * w2 - u2 * w1),
    )


def zorn_norm(x: tuple[int, ...]) -> int:
    a, b, u1, u2, u3, v1, v2, v3 = x
    return a * b - (u1 * v1 + u2 * v2 + u3 * v3)


def zorn_add(x: tuple[int, ...], y: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(p + q for p, q in zip(x, y))


def zorn_mod(modulus: int, x: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(coord % modulus for coord in x)


ZERO8 = (0, 0, 0, 0, 0, 0, 0, 0)
E1 = (1, 0, 0, 0, 0, 0, 0, 0)
E2 = (0, 1, 0, 0, 0, 0, 0, 0)
ONE8 = (1, 1, 0, 0, 0, 0, 0, 0)


def pure_u(x: int, y: int, z: int) -> tuple[int, ...]:
    return (0, 0, x, y, z, 0, 0, 0)


def pure_v(x: int, y: int, z: int) -> tuple[int, ...]:
    return (0, 0, 0, 0, 0, x, y, z)


def tl(x: tuple[int, ...]) -> tuple[int, ...]:
    return zorn_mul(E1, zorn_mul(x, E1))


def br(x: tuple[int, ...]) -> tuple[int, ...]:
    return zorn_mul(E2, zorn_mul(x, E2))


def u_proj(x: tuple[int, ...]) -> tuple[int, ...]:
    return zorn_mul(E1, zorn_mul(x, E2))


def v_proj(x: tuple[int, ...]) -> tuple[int, ...]:
    return zorn_mul(E2, zorn_mul(x, E1))


def from_top(s: tuple[int, ...]) -> tuple[int, ...]:
    return zorn_add(s, zorn_mul(zorn_mul(pure_v(1, 0, 0), s), zorn_mul(s, pure_u(1, 0, 0))))


def from_bot(s: tuple[int, ...]) -> tuple[int, ...]:
    return zorn_add(zorn_mul(zorn_mul(pure_u(1, 0, 0), s), zorn_mul(s, pure_v(1, 0, 0))), s)


def witness(x: tuple[int, ...]) -> tuple[int, ...]:
    a, b, u1, u2, u3, v1, v2, v3 = x
    if a % 2 == 1:
        return from_top(tl(x))
    if b % 2 == 1:
        return from_bot(br(x))
    if u1 % 2 == 1:
        return from_top(zorn_mul(u_proj(x), pure_v(1, 0, 0)))
    if u2 % 2 == 1:
        return from_top(zorn_mul(u_proj(x), pure_v(0, 1, 0)))
    if u3 % 2 == 1:
        return from_top(zorn_mul(u_proj(x), pure_v(0, 0, 1)))
    if v1 % 2 == 1:
        return from_bot(zorn_mul(v_proj(x), pure_u(1, 0, 0)))
    if v2 % 2 == 1:
        return from_bot(zorn_mul(v_proj(x), pure_u(0, 1, 0)))
    return from_bot(zorn_mul(v_proj(x), pure_u(0, 0, 1)))


def m2_mul(x: tuple[int, int, int, int], y: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    a, b, c, d = x
    e, f, g, h = y
    return (a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h)


def f4_mul(left: int, right: int) -> int:
    if left == 0 or right == 0:
        return 0
    if left == 1:
        return right
    if right == 1:
        return left
    if left == 2 and right == 2:
        return 3
    if left == 2 and right == 3:
        return 1
    if left == 3 and right == 2:
        return 1
    return 2


def hensel_poly(value: int) -> int:
    return 3 * value * value - 2 * value * value * value


def strip_lean_comments(text: str) -> str:
    out: list[str] = []
    index = 0
    length = len(text)
    while index < length:
        if text.startswith("/-", index):
            depth = 1
            index += 2
            while index < length and depth:
                if text.startswith("/-", index):
                    depth += 1
                    index += 2
                elif text.startswith("-/", index):
                    depth -= 1
                    index += 2
                else:
                    index += 1
            out.append(" ")
        elif text.startswith("--", index):
            newline = text.find("\n", index)
            if newline < 0:
                break
            index = newline
        else:
            out.append(text[index])
            index += 1
    return "".join(out)


def check_lean_source() -> None:
    source_path = Path(__file__).resolve().parent / "MixedRadixZornCrt.lean"
    text = source_path.read_text(encoding="utf-8")
    code = strip_lean_comments(text)
    require(code.lstrip().startswith("import Init"), "module import is not Init")
    require("import " not in code[len("import Init") :], "extra import")
    for banned in ("sorry", "native_decide", "Mathlib", "axiom"):
        require(banned not in code, "banned token %s" % banned)


def check_coprime_and_garner() -> tuple[int, int]:
    odd_moduli = (1, 3, 5, 9, 15, 21, 251, 255, 1023)
    bezout_pairs = 0
    centered_hits = 0
    for odd in odd_moduli:
        require(odd % 2 == 1, "odd table drifted")
        for power in range(0, 9):
            modulus = 1 << power
            gcd, coeff_a, coeff_b = egcd(modulus, odd)
            require(gcd == 1, "2^k not coprime to an odd modulus")
            require(
                modulus * coeff_a + odd * coeff_b == 1,
                "Bezout witness failed",
            )
            bezout_pairs += 1
            inverse = coeff_a % odd
            require((modulus * inverse - 1) % odd == 0, "inverse witness failed")
            product = modulus * odd
            if product < 2:
                continue
            half = product // 2
            for value in (-half + 1, -3, -1, 0, 1, 4, half - 1):
                if abs(value) * 2 >= product:
                    continue
                r0 = value % modulus
                r1 = value % odd
                rebuilt = garner_recon(r0, r1, modulus, odd, inverse)
                require((rebuilt - r0) % modulus == 0, "Garner missed r0")
                require((rebuilt - r1) % odd == 0, "Garner missed r1")
                require((rebuilt - value) % product == 0, "Garner missed the product")
                center = bmod(rebuilt, product)
                require(center == value, "centered lift missed the integer")
                if product % 2 == 0:
                    require(-half <= center < half, "center left the even half-open interval")
                else:
                    require(
                        -half <= center < (product + 1) // 2,
                        "center left the odd bmod interval",
                    )
                centered_hits += 1
    return bezout_pairs, centered_hits


def check_mask() -> int:
    samples = (
        0,
        1,
        255,
        256,
        257,
        -1,
        -2,
        -255,
        -256,
        -257,
        1000,
        -4095,
        (1 << 20) - 3,
        -(1 << 17) + 9,
    )
    for value in samples:
        require((value & 255) == (value % 256), "mask 255 disagreed with emod 256")
        require(256 * 251 == (1 << 8) * 251, "eight-bit dynamic range drifted")
    return len(samples)


def check_hurwitz(rng: LCG) -> int:
    require(hurwitz_mul(PI, PI) == hurwitz_scale(2, I_BASIS), "pi squared is not 2i")
    require(not all_even_tuple(PI), "pi vanished modulo 2")
    require(all_even_tuple(hurwitz_mul(PI, PI)), "pi squared is odd")
    assoc_samples = 0
    for _ in range(24):
        x = tuple(rng.signed(6) for _ in range(4))
        y = tuple(rng.signed(6) for _ in range(4))
        z = tuple(rng.signed(6) for _ in range(4))
        left = hurwitz_mul(hurwitz_mul(x, y), z)
        right = hurwitz_mul(x, hurwitz_mul(y, z))
        require(left == right, "Hurwitz product failed associativity")
        half = (-(x[1] + x[3]), x[0], x[2], x[3])
        sandwich = hurwitz_mul(hurwitz_mul(PI, x), PI)
        require(sandwich == hurwitz_scale(2, half), "pi sandwich is not twice the half")
        require(all_even_tuple(sandwich), "pi sandwich is not even")
        a = tuple(rng.signed(4) for _ in range(4))
        b = tuple(rng.signed(4) for _ in range(4))
        c = tuple(rng.signed(4) for _ in range(4))
        d = tuple(rng.signed(4) for _ in range(4))
        principal = hurwitz_mul(
            hurwitz_mul(hurwitz_mul(a, PI), b),
            hurwitz_mul(hurwitz_mul(c, PI), d),
        )
        require(all_even_tuple(principal), "principal product left the even order")
        assoc_samples += 1
    return assoc_samples


def check_separation() -> int:
    matrices = []
    for bits in range(16):
        matrices.append(
            (
                (bits >> 0) & 1,
                (bits >> 1) & 1,
                (bits >> 2) & 1,
                (bits >> 3) & 1,
            )
        )
    sandwich_nilpotents = 0
    ordinary_nilpotents = 0
    for matrix in matrices:
        total = True
        for other in matrices:
            sandwich = m2_mul(m2_mul(matrix, other), matrix)
            if any(coord % 2 != 0 for coord in sandwich):
                total = False
                break
        if total:
            sandwich_nilpotents += 1
        square = m2_mul(matrix, matrix)
        if all(coord % 2 == 0 for coord in square):
            ordinary_nilpotents += 1
    require(sandwich_nilpotents == 1, "M2 total sandwich nilpotents are not exactly zero")
    require(ordinary_nilpotents > 1, "M2 lost its ordinary nilpotents")
    nonzero_square_zero = 0
    for element in (0, 1, 2, 3):
        if f4_mul(element, element) == 0 and element != 0:
            nonzero_square_zero += 1
    require(nonzero_square_zero == 0, "F4 has a nonzero square zero")
    return ordinary_nilpotents


def check_zorn(rng: LCG) -> tuple[int, int]:
    require(zorn_mul(E1, E1) == E1, "e1 is not idempotent")
    require(zorn_mul(E2, E2) == E2, "e2 is not idempotent")
    require(zorn_mul(E1, E2) == ZERO8, "e1 e2 is not zero")
    require(zorn_mul(E2, E1) == ZERO8, "e2 e1 is not zero")
    norm_pairs = 0
    hom_pairs = 0
    for _ in range(80):
        x = tuple(rng.signed(9) for _ in range(8))
        y = tuple(rng.signed(9) for _ in range(8))
        require(
            zorn_norm(zorn_mul(x, y)) == zorn_norm(x) * zorn_norm(y),
            "Zorn norm is not multiplicative",
        )
        require(tl(x) == (x[0], 0, 0, 0, 0, 0, 0, 0), "top-left projection drifted")
        require(br(x) == (0, x[1], 0, 0, 0, 0, 0, 0), "bottom-right projection drifted")
        require(u_proj(x) == (0, 0, x[2], x[3], x[4], 0, 0, 0), "u projection drifted")
        require(v_proj(x) == (0, 0, 0, 0, 0, x[5], x[6], x[7]), "v projection drifted")
        norm_pairs += 1
        for modulus in (2, 256):
            left = zorn_mod(modulus, zorn_mul(x, y))
            right = zorn_mod(modulus, zorn_mul(zorn_mod(modulus, x), zorn_mod(modulus, y)))
            require(left == right, "Zorn reduction is not a homomorphism")
            hom_pairs += 1
    witness_failures = 0
    for bits in range(1, 256):
        element = tuple((bits >> index) & 1 for index in range(8))
        got = zorn_mod(2, witness(element))
        if got != ONE8:
            witness_failures += 1
    require(witness_failures == 0, "a nonzero F2 class missed the unit")
    return norm_pairs, hom_pairs


def check_hensel() -> int:
    checked = 0
    for value in range(-40, 41):
        polynomial = hensel_poly(value)
        gap = value * value - value
        require(
            polynomial * polynomial - polynomial == gap * gap * (4 * gap - 3),
            "Artin-Hensel identity failed",
        )
        require((4 * gap - 3) % 2 == 1, "Hensel cofactor is even")
        checked += 1
    for power in range(0, 8):
        step = 1 << power
        for value in (0, 1, step, 1 + step, step * 3, 1 + step * 5):
            gap = value * value - value
            require(gap % step == 0, "Hensel test element is not divisible by 2^k")
            polynomial = hensel_poly(value)
            lifted = polynomial * polynomial - polynomial
            require(
                lifted % (1 << (2 * power)) == 0,
                "quadratic Hensel lift lost bits",
            )
            checked += 1
    return checked


def check_kblock() -> None:
    require(131056 * 128 * 128 < (1 << 31), "scalar block is not strictly inside int32")
    require(131072 * 128 * 128 == (1 << 31), "overflow cutoff is not 2^31")
    require(131072 == (1 << 17), "overflow cutoff is not 2^17")
    splits = ((1, 131056), (2, 65528), (4, 32764), (8, 16382), (16, 8191))
    for rank, inner in splits:
        require(rank * inner == 131056, "dual conservation equality failed")
        require(rank * inner <= 131056, "dual conservation inequality failed")


def main() -> None:
    check_lean_source()
    rng = LCG(20270101)
    bezout_pairs, centered_hits = check_coprime_and_garner()
    mask_samples = check_mask()
    hurwitz_samples = check_hurwitz(rng)
    ordinary_nilpotents = check_separation()
    norm_pairs, hom_pairs = check_zorn(rng)
    hensel_checks = check_hensel()
    check_kblock()
    lines = [
        "lean_import=Init",
        "lean_banned_tokens=0",
        "bezout_pairs=%d" % bezout_pairs,
        "garner_centered_hits=%d" % centered_hits,
        "mask255_samples=%d" % mask_samples,
        "mask255_mismatches=0",
        "dynamic_range_256_bits=8",
        "hurwitz_samples=%d" % hurwitz_samples,
        "hurwitz_sandwich_mismatches=0",
        "m2_total_sandwich_nilpotents=1",
        "m2_ordinary_nilpotents=%d" % ordinary_nilpotents,
        "f4_nonzero_square_zero=0",
        "zorn_norm_pairs=%d" % norm_pairs,
        "zorn_norm_mismatches=0",
        "zorn_hom_pairs=%d" % hom_pairs,
        "zorn_hom_mismatches=0",
        "zorn_f2_witness_failures=0",
        "hensel_checks=%d" % hensel_checks,
        "hensel_identity_mismatches=0",
        "kblock_scalar_lt=1",
        "kblock_overflow_eq=1",
        "dual_conservation_ranks=5",
        "status=PASS",
    ]
    sys.stdout.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
