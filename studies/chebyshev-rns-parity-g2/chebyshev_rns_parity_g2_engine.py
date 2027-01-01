#!/usr/bin/env python3
"""Deterministic exact-arithmetic verifier for studies/chebyshev-rns-parity-g2/.

Pure Python stdlib (int, fractions.Fraction, hashlib). Zero bare asserts.
Byte-identical stdout across python3 -I -B, -I -O -B, and -I -B -W error.
"""

from __future__ import annotations

import hashlib
import math
import sys
from fractions import Fraction


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError("VERIFICATION_FAILED: " + msg)


def sieve_primes(limit: int) -> list[int]:
    mark = [True] * (limit + 1)
    mark[0] = False
    mark[1] = False
    p = 2
    while p * p <= limit:
        if mark[p]:
            for q in range(p * p, limit + 1, p):
                mark[q] = False
        p += 1
    return [i for i in range(2, limit + 1) if mark[i]]


def verify_chebyshev_rns() -> dict[str, object]:
    odd_primes = [p for p in sieve_primes(251) if p > 2]
    require(len(odd_primes) == 53, "odd primes count")
    prime_pool = [256] + odd_primes
    cheb_odd = []
    for p in odd_primes:
        pk = p
        while pk * p <= 251:
            pk *= p
        cheb_odd.append(pk)
    cheb_pool = [256] + cheb_odd
    require(len(prime_pool) == 54 and len(cheb_pool) == 54, "pool length 54")

    m_odd = math.prod(odd_primes)
    m_prime = math.prod(prime_pool)
    m_cheb = math.prod(cheb_pool)
    require((1 << 333) <= m_odd < (1 << 334), "odd bracket")
    require((1 << 341) <= m_prime < (1 << 342), "prime256 bracket")
    require((1 << 362) <= m_cheb < (1 << 363), "chebyshev bracket")
    require(m_cheb == 2027025 * m_prime, "exact lift factor 2027025")
    require((1 << 20) * m_prime < m_cheb < (1 << 21) * m_prime, "gain 20..21 bits")

    # Pairwise coprime, gcd(8, m) = 1, balanced <= 125, and equals lcm(1..256)
    for i in range(len(cheb_pool)):
        for j in range(i + 1, len(cheb_pool)):
            require(math.gcd(cheb_pool[i], cheb_pool[j]) == 1, "pairwise coprime")
    for m in cheb_odd:
        require(math.gcd(8, m) == 1, "coprime to 8")
        require(m // 2 <= 125, "balanced signed int8")

    lcm_256 = 1
    for k in range(1, 257):
        lcm_256 = math.lcm(lcm_256, k)
        require(m_cheb % k == 0, "divides M_cheb")
    require(lcm_256 == m_cheb, "M_cheb == lcm(1..256)")

    # Exact s32 limits
    kmax_u8_w4 = ((1 << 31) - 1) // (4 * 255 * 255)
    block_i16_cl06 = ((1 << 31) - 1) // (8 * 16374 * 16374)
    require(kmax_u8_w4 == 8256, "kmax_u8_w4 == 8256")
    require(block_i16_cl06 == 1, "block_i16_cl06 == 1")
    require(16374 * 16374 > (1 << 24), "16374^2 exceeds 2^24")

    return {
        "odd_count": len(odd_primes),
        "cheb_count": len(cheb_pool),
        "odd_floor_bits": m_odd.bit_length() - 1,
        "prime256_floor_bits": m_prime.bit_length() - 1,
        "cheb_floor_bits": m_cheb.bit_length() - 1,
        "exact_lift_factor": 2027025,
        "kmax_u8_w4": kmax_u8_w4,
        "block_i16_cl06": block_i16_cl06,
    }


def det_exact(mat: list[list[int]]) -> int:
    n = len(mat)
    a = [[Fraction(v) for v in row] for row in mat]
    sign = 1
    for k in range(n):
        piv = None
        for i in range(k, n):
            if a[i][k] != 0:
                piv = i
                break
        if piv is None:
            return 0
        if piv != k:
            a[k], a[piv] = a[piv], a[k]
            sign = -sign
        for i in range(k + 1, n):
            fac = a[i][k] / a[k][k]
            if fac != 0:
                for j in range(k, n):
                    a[i][j] -= fac * a[k][j]
    res = Fraction(sign)
    for k in range(n):
        res *= a[k][k]
    require(res.denominator == 1, "integer det")
    return res.numerator


def verify_parity_and_swizzle() -> dict[str, object]:
    c_d4 = [
        [2, -1, 0, 0],
        [-1, 2, -1, -1],
        [0, -1, 2, 0],
        [0, -1, 0, 2],
    ]
    c_e8 = [
        [2, -1, 0, 0, 0, 0, 0, 0],
        [-1, 2, -1, 0, 0, 0, 0, 0],
        [0, -1, 2, -1, 0, 0, 0, 0],
        [0, 0, -1, 2, -1, 0, 0, 0],
        [0, 0, 0, -1, 2, -1, 0, -1],
        [0, 0, 0, 0, -1, 2, -1, 0],
        [0, 0, 0, 0, 0, -1, 2, 0],
        [0, 0, 0, 0, -1, 0, 0, 2],
    ]
    det_d4 = det_exact(c_d4)
    det_e8 = det_exact(c_e8)
    require(det_d4 == 4 and det_e8 == 1, "Cartan dets")

    # D4 F2 kernel cardinality
    d4_ker = 0
    for mask in range(16):
        x = [(mask >> i) & 1 for i in range(4)]
        ok = all(sum(c_d4[r][c] * x[c] for c in range(4)) % 2 == 0 for r in range(4))
        if ok:
            d4_ker += 1
    require(d4_ker == 4, "D4 F2 kernel card 4")

    # E8 F2 kernel cardinality
    e8_ker = 0
    for mask in range(256):
        x = [(mask >> i) & 1 for i in range(8)]
        ok = all(sum(c_e8[r][c] * x[c] for c in range(8)) % 2 == 0 for r in range(8))
        if ok:
            e8_ker += 1
    require(e8_ker == 1, "E8 F2 kernel trivial")

    # al-Kishnawi SRAM swizzle bank conflict counts (row, col, diag, anti-diag)
    def max_ways(n: int, fn) -> tuple[int, int, int, int]:
        def peak(groups):
            best = 0
            for grp in groups:
                counts: dict[int, int] = {}
                for b in grp:
                    counts[b] = counts.get(b, 0) + 1
                best = max(best, max(counts.values()))
            return best

        rows = [[fn(r, c) for c in range(n)] for r in range(n)]
        cols = [[fn(r, c) for r in range(n)] for c in range(n)]
        diags = [[fn(r, (r + k) % n) for r in range(n)] for k in range(n)]
        anti = [[fn(r, (k - r) % n) for r in range(n)] for k in range(n)]
        return (peak(rows), peak(cols), peak(diags), peak(anti))

    xor32 = max_ways(32, lambda r, c: (c ^ r) % 32)
    kish32 = max_ways(32, lambda r, c: (c + 3 * r) % 32)
    kish31 = max_ways(31, lambda r, c: (c + 2 * r) % 31)
    require(xor32 == (1, 1, 32, 32), "XOR 32-way diag crash")
    require(kish32 == (1, 1, 4, 2), "al-Kishnawi N=32 (1,1,4,2)")
    require(kish31 == (1, 1, 1, 1), "al-Kishnawi N=31 (1,1,1,1)")

    # Verify universal even-bank lower bound across all odd slopes on N=32
    for a in range(1, 32, 2):
        g1 = math.gcd(a - 1, 32)
        g2 = math.gcd(a + 1, 32)
        require(g1 * g2 >= 8 and max(g1, g2) >= 4, "even bank bound")

    # Verify a=2 conflict-free on all 4 axes for all N<=40 coprime to 6
    for n in range(5, 40):
        if math.gcd(n, 6) == 1:
            require(max_ways(n, lambda r, c, m=n: (c + 2 * r) % m) == (1, 1, 1, 1), f"N={n}")

    return {
        "det_d4": det_d4,
        "det_e8": det_e8,
        "d4_f2_ker": d4_ker,
        "e8_f2_ker": e8_ker,
        "xor32": list(xor32),
        "kish32_a3": list(kish32),
        "kish31_a2": list(kish31),
    }


def verify_g2_and_s4m03() -> dict[str, object]:
    triples = [(1, 2, 4), (2, 3, 5), (3, 4, 6), (4, 5, 7), (5, 6, 1), (6, 7, 2), (7, 1, 3)]
    tab: dict[tuple[int, int], tuple[int, int]] = {}
    for i in range(8):
        tab[(0, i)] = (1, i)
        tab[(i, 0)] = (1, i)
    for i in range(1, 8):
        tab[(i, i)] = (-1, 0)
    for a, b, c in triples:
        for x, y, z in ((a, b, c), (b, c, a), (c, a, b)):
            tab[(x, y)] = (1, z)
            tab[(y, x)] = (-1, z)

    def oct_mul(u: tuple[int, ...], v: tuple[int, ...]) -> tuple[int, ...]:
        out = [0] * 8
        for i in range(8):
            if u[i] == 0:
                continue
            for j in range(8):
                if v[j] == 0:
                    continue
                s, k = tab[(i, j)]
                out[k] += s * u[i] * v[j]
        return tuple(out)

    def g2_rot5(x: tuple[int, ...]) -> tuple[int, ...]:
        return (
            5 * x[0],
            5 * x[1],
            5 * x[2],
            3 * x[3] - 4 * x[7],
            5 * x[4],
            3 * x[5] + 4 * x[6],
            -4 * x[5] + 3 * x[6],
            4 * x[3] + 3 * x[7],
        )

    def phi3(u: tuple[int, ...], v: tuple[int, ...], w: tuple[int, ...]) -> int:
        return -oct_mul(oct_mul(u, v), w)[0]

    basis = [tuple(1 if i == k else 0 for k in range(8)) for i in range(8)]
    # Exhaustive 64-pair homomorphism check
    for i in range(8):
        for j in range(8):
            lhs = oct_mul(g2_rot5(basis[i]), g2_rot5(basis[j]))
            rhs = tuple(5 * c for c in g2_rot5(oct_mul(basis[i], basis[j])))
            require(lhs == rhs, "g2Rot5 hom")

    # Infinite order mod-5 check through 25 iterations
    cur = basis[3]
    for step in range(1, 26):
        cur = g2_rot5(cur)
        require(cur[3] % 5 == 3 and cur[7] % 5 == 4, "mod5 invariant")
        require(cur[7] != 0, "nonzero e7")

    # Chiral phi3 separation
    e1, e2, e4 = basis[1], basis[2], basis[4]
    ne4 = tuple(-c for c in e4)
    p_pos = phi3(e1, e2, e4)
    p_neg = phi3(e1, e2, ne4)
    require(p_pos == 1 and p_neg == -1, "phi3 chiral separation")

    return {
        "g2_rot5_basis_pairs_ok": 64,
        "g2_rot5_mod5_steps_verified": 25,
        "phi3_pos": p_pos,
        "phi3_neg": p_neg,
        "dim_s7_mod_g2": 7 - (14 - 8),
        "dim_s7_mod_spin6": 7 - (15 - 8),
    }


def main() -> int:
    rns = verify_chebyshev_rns()
    par = verify_parity_and_swizzle()
    g2 = verify_g2_and_s4m03()

    lines = [
        "STATUS=CHEBYSHEV_RNS_PARITY_G2_PASS",
        f"RNS_ODD_COUNT={rns['odd_count']} RNS_CHEB_COUNT={rns['cheb_count']}",
        f"RNS_FLOOR_BITS odd={rns['odd_floor_bits']} prime256={rns['prime256_floor_bits']} chebyshev={rns['cheb_floor_bits']} lift_factor={rns['exact_lift_factor']}",
        f"S32_LIMITS kmax_u8_w4={rns['kmax_u8_w4']} block_i16_cl06={rns['block_i16_cl06']}",
        f"CARTAN det_d4={par['det_d4']} det_e8={par['det_e8']} d4_f2_ker={par['d4_f2_ker']} e8_f2_ker={par['e8_f2_ker']}",
        f"SWIZZLE xor32={par['xor32']} kish32_a3={par['kish32_a3']} kish31_a2={par['kish31_a2']}",
        f"G2_S4M03 hom_pairs={g2['g2_rot5_basis_pairs_ok']} mod5_steps={g2['g2_rot5_mod5_steps_verified']} phi3=({g2['phi3_pos']},{g2['phi3_neg']}) dims=({g2['dim_s7_mod_g2']},{g2['dim_s7_mod_spin6']})",
    ]
    body = "\n".join(lines) + "\n"
    digest = hashlib.sha256(body.encode("utf-8")).hexdigest()[:16]
    sys.stdout.write(body + f"RECEIPT_BODY_SHA256={digest}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
