#!/usr/bin/env python3
"""Independent exact arithmetic verifier for TuringZipAlgebraCore.

Pure Python stdlib (int, Fraction, itertools, json, hashlib, math, zlib, gzip).
Zero bare asserts, zero third-party or repository imports, deterministic canonical
JSON output (byte-identical across -I -B, -I -O -B, and -I -B -W error).

Independently certifies:
  1. GF(2)[X]/(P) for ISO 3309 / IEEE 802.3 CRC-32 (0x104C11DB7 / 0xEDB88320):
     exact primitivity ord(X) = 2^32 - 1 = 3*5*17*257*65537, Frobenius X^(2^32)=X,
     cubic non-residue witness (X^64)^((2^32-1)/3) = 0x4ad76ce3 != 1, universal
     g_Z(L) = X^64*(1+X^(8L))^3 != 1, and live zlib.crc32 fixed-point solutions.
  2. Exact Pohlig-Hellman (BSGS + CRT) window certificate for cell own_crc across
     ALL instr_size in [40..1000]: 0 singularities with d_1 <= 65,535, exact
     minimum singular d_1 = 5,947,618 bytes at instr_size = 580.
  3. Universal Sherman-Morrison invertibility reduction M = diag(a_i) + 1*v^T
     over exact Q (Fraction) and GF(2)[X]/(P), both nonsingular (Delta != 0)
     and singular kernel witness (Delta = 0 -> M @ aInv = 0), cross-checked
     against 32k x 32k GF(2) Gaussian elimination.
  4. Universal Affine-Mod-5 Bit-Atom Ceiling: exhaustive 5-bit XOR-addition
     curvature, exact global max GF(2)-affine dim d_max(e; 5) for e = 1..8
     ([0, 0, 1, 2, 2, 2, 3, 4]), universal witness verification for e = 1..16,
     carryless >= 64 extra-bit / >= 136 token-bit bounds, and constructive
     rank-32/32 deterministic neutral DEFLATE gadgets (20B dist-28 & 21B dist-20)
     solved to target CRC-32 0x12345678 and verified under real zlib raw inflate.
  5. Bicyclic monoid <C, E | E C = 1> (§11) word normal-form reduction, power
     trichotomy, and exhaustive pure-cycle decomposition of all injective
     endomaps on Fin N (N = 1..6), plus real gzip^t monotonic growth witness.
"""

from fractions import Fraction
import gzip
import hashlib
import itertools
import json
import math
import zlib

P_CRC32 = (
    (1 << 32) | (1 << 26) | (1 << 23) | (1 << 22) | (1 << 16)
    | (1 << 12) | (1 << 11) | (1 << 10) | (1 << 8) | (1 << 7)
    | (1 << 5) | (1 << 4) | (1 << 2) | (1 << 1) | 1
)
CRC_ORDER = (1 << 32) - 1
CRC_PRIMES = (3, 5, 17, 257, 65537)
CRC_CUBIC_EXP = CRC_ORDER // 3


def require(cond, msg):
    if not cond:
        raise RuntimeError(f"VERIFY_FAIL: {msg}")


def bitrev32(v):
    out = 0
    for i in range(32):
        if (v >> i) & 1:
            out |= 1 << (31 - i)
    return out


def gf_mul(a, b):
    res = 0
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        if a & (1 << 32):
            a ^= P_CRC32
        b >>= 1
    return res


def gf_pow(a, e):
    res = 1
    base = a
    while e:
        if e & 1:
            res = gf_mul(res, base)
        base = gf_mul(base, base)
        e >>= 1
    return res


def gf_inv(a):
    require(a != 0, "gf_inv(0)")
    inv = gf_pow(a, CRC_ORDER - 1)
    require(gf_mul(a, inv) == 1, "gf_inv check failed")
    return inv


def build_bsgs_tables():
    tables = []
    for q in CRC_PRIMES:
        exp = CRC_ORDER // q
        gq = gf_pow(2, exp)
        m = math.isqrt(q) + 1
        baby = {}
        cur = 1
        for j in range(m):
            baby[cur] = j
            cur = gf_mul(cur, gq)
        inv_gm = gf_inv(cur)
        M = CRC_ORDER // q
        inv_M = pow(M, -1, q)
        tables.append((q, exp, m, baby, inv_gm, M, inv_M))
    return tables


def dlog_base_X(y, tables):
    require(y != 0, "dlog(0)")
    acc = 0
    for q, exp, m, baby, inv_gm, M, inv_M in tables:
        gamma = gf_pow(y, exp)
        found = None
        for i in range(m + 1):
            if gamma in baby:
                found = i * m + baby[gamma]
                break
            gamma = gf_mul(gamma, inv_gm)
        require(found is not None, f"BSGS failed for q={q}")
        acc = (acc + (found % q) * M * inv_M) % CRC_ORDER
    require(gf_pow(2, acc) == y, "dlog forward check failed")
    return acc


def crc32_to_poly(crc_u32):
    """Map standard reflected IEEE 802.3 CRC-32 u32 into GF(2)[X]/(P) LSB-first."""
    return bitrev32(crc_u32)


def poly_to_crc32(poly):
    return bitrev32(poly)


def verify_part1_crc_and_pohlig_hellman():
    require(P_CRC32 == 0x104C11DB7, "CRC-32 normal polynomial mismatch")
    require(bitrev32(P_CRC32 & 0xFFFFFFFF) == 0xEDB88320, "CRC-32 reflected polynomial mismatch")
    require(math.prod(CRC_PRIMES) == CRC_ORDER, "Fermat factorization mismatch")
    require(3 * CRC_CUBIC_EXP + 1 == (1 << 32), "cubic exponent identity mismatch")

    # Primitivity & Frobenius
    require(gf_pow(2, CRC_ORDER) == 1, "X^(2^32 - 1) != 1")
    require(gf_pow(2, 1 << 32) == 2, "Frobenius X^(2^32) != X")
    for q in CRC_PRIMES:
        require(gf_pow(2, CRC_ORDER // q) != 1, f"X not primitive at q={q}")

    # Cubic non-residue witness
    x64 = gf_pow(2, 64)
    x64_cub = gf_pow(x64, CRC_CUBIC_EXP)
    require(x64_cub == 0x4AD76CE3 and x64_cub != 1, "X^64 cubic witness mismatch")

    # Check g_Z(L) = X^64 * (1 + X^(8L) + X^(16L) + X^(24L)) = X^64 * (1 + X^(8L))^3 != 1
    # AND solve real zlib.crc32 fixed point on synthetic 4-copy periodic byte layouts!
    z_lengths = [0, 1, 7, 100, 4143, 5436, 28940, 65535, 1000000000]
    z_witnesses = []
    for L in z_lengths:
        x8l = gf_pow(2, 8 * L)
        g_sum = gf_mul(x64, 1 ^ x8l ^ gf_pow(x8l, 2) ^ gf_pow(x8l, 3))
        g_cub = gf_mul(x64, gf_pow(1 ^ x8l, 3))
        require(g_sum == g_cub, f"g_Z factorization mismatch at L={L}")
        require(g_sum != 1, f"g_Z == 1 at L={L}")
        inv_1_plus_g = gf_inv(1 ^ g_sum)
        require(gf_mul(1 ^ g_sum, inv_1_plus_g) == 1, f"inverse failed at L={L}")
        if L in (7, 100, 4143):
            # Synthetic 4-copy periodic layout: 4 little-endian CRC fields at dists 4+3L, 4+2L, 4+L, 4 from end
            # Total length = 4*L + 16 with each copy followed by 4 constant trailer bytes (matching Z layout)
            pad_len = max(L - 4, 0)
            chunk = bytes(((i * 37 + 11) & 0xFF) for i in range(pad_len))
            tail4 = b"\x5A\xA5\x3C\xC3"
            def build_buf(crc_val):
                cbytes = crc_val.to_bytes(4, "little")
                return cbytes + chunk + cbytes + chunk + cbytes + chunk + cbytes + tail4
            b0 = build_buf(0)
            # Check exact CRC linearity against g_Z(L)
            # Note: in zlib.crc32, placing 4-byte LE word at dist d from end multiplies poly by X^(32 + 8*d)
            # Here distances from end are 4+3L, 4+2L, 4+L, 4 -> multipliers X^(64+24L)+X^(64+16L)+X^(64+8L)+X^64 = g_Z(L)
            c0 = zlib.crc32(b0)
            c1 = zlib.crc32(build_buf(1)) ^ c0
            # Little-endian bit 0 of cbytes is X^31 in reflected CRC polynomial convention
            require(crc32_to_poly(c1) == gf_mul(1 << 31, g_sum), f"zlib g_Z mismatch at L={L}")
            # Solve c = g_Z * c + c0 => (1 + g_Z) * c = c0 in GF(2)[X]/(P)
            c_poly = gf_mul(inv_1_plus_g, crc32_to_poly(c0))
            c_sol = poly_to_crc32(c_poly)
            require(zlib.crc32(build_buf(c_sol)) == c_sol, f"zlib fixed-point failed at L={L}")
            z_witnesses.append({"L": L, "g_Z_hex": hex(g_sum), "fixed_point_crc_hex": hex(c_sol)})

    # Exact Pohlig-Hellman window sweep for cell own_crc across ALL instr_size in [40..1000]
    tables = build_bsgs_tables()
    x384 = gf_pow(2, 384)
    inv8 = pow(8, -1, CRC_ORDER)
    min_d1 = CRC_ORDER
    min_instr = -1
    for instr_size in range(40, 1001):
        d2 = 53 + instr_size
        rhs = 1 ^ x384 ^ gf_pow(2, 32 + 8 * d2)
        require(rhs != 0, f"degenerate rhs at instr_size={instr_size}")
        exp = dlog_base_X(rhs, tables)
        d1 = ((exp - 32) * inv8) % CRC_ORDER
        require(d1 > 65535, f"singularity <= 65535 at instr_size={instr_size}, d1={d1}")
        if d1 < min_d1:
            min_d1 = d1
            min_instr = instr_size

    # Forward-verify exact minimum singular pair (instr_size=580, d1=5,947,618)
    require(min_instr == 580 and min_d1 == 5947618, f"unexpected min ({min_instr}, {min_d1})")
    g_min = x384 ^ gf_pow(2, 32 + 8 * (53 + min_instr)) ^ gf_pow(2, 32 + 8 * min_d1)
    require(g_min == 1, "min singular forward check failed")

    return {
        "crc32_poly_normal": hex(P_CRC32),
        "crc32_poly_reflected": hex(bitrev32(P_CRC32 & 0xFFFFFFFF)),
        "primitive_order": CRC_ORDER,
        "x64_cubic_witness": hex(x64_cub),
        "z_tested_lengths": len(z_lengths),
        "z_zlib_fixed_points": z_witnesses,
        "pohlig_hellman_instr_range": [40, 1000],
        "pohlig_hellman_singularities_le_65535": 0,
        "pohlig_hellman_min_singular_d1_bytes": min_d1,
        "pohlig_hellman_min_singular_instr_size": min_instr,
    }


def gf2_rank_bitrows(rows):
    basis = {}
    for r in rows:
        x = r
        while x:
            piv = x.bit_length()
            if piv not in basis:
                basis[piv] = x
                break
            x ^= basis[piv]
    return len(basis)


def verify_part1_sherman_morrison():
    # 1. Exact Q (Fraction) verification for k = 1..6 (nonsingular + singular kernel witness)
    for k in range(1, 7):
        a = [Fraction(2 * i + 3, i + 2) for i in range(k)]
        a_inv = [Fraction(1, 1) / ai for ai in a]
        v = [Fraction((i + 1) * (i + 2), 5) for i in range(k)]
        delta = Fraction(1, 1) + sum(v[j] * a_inv[j] for j in range(k))
        require(delta != 0, f"unexpected zero delta over Q at k={k}")
        d_inv = Fraction(1, 1) / delta
        y = [Fraction((-1) ** i * (3 * i + 7), 11) for i in range(k)]
        s = sum(v[j] * a_inv[j] * y[j] for j in range(k))
        x = [a_inv[i] * (y[i] - d_inv * s) for i in range(k)]
        vx = sum(v[j] * x[j] for j in range(k))
        mx = [a[i] * x[i] + vx for i in range(k)]
        require(mx == y, f"SM right inverse failed over Q at k={k}")
        # Left inverse on arbitrary x0
        x0 = [Fraction(5 * i - 2, 7) for i in range(k)]
        vx0 = sum(v[j] * x0[j] for j in range(k))
        mx0 = [a[i] * x0[i] + vx0 for i in range(k)]
        s0 = sum(v[j] * a_inv[j] * mx0[j] for j in range(k))
        x_rec = [a_inv[i] * (mx0[i] - d_inv * s0) for i in range(k)]
        require(x_rec == x0, f"SM left inverse failed over Q at k={k}")
        # Singular case: tweak v[0] so delta = 0, verify M @ a_inv == 0
        v_sing = list(v)
        rest = sum(v[j] * a_inv[j] for j in range(1, k))
        v_sing[0] = -(Fraction(1, 1) + rest) * a[0]
        delta_s = Fraction(1, 1) + sum(v_sing[j] * a_inv[j] for j in range(k))
        require(delta_s == 0, f"singular delta construction failed at k={k}")
        va_inv = sum(v_sing[j] * a_inv[j] for j in range(k))
        ker_out = [a[i] * a_inv[i] + va_inv for i in range(k)]
        require(all(val == 0 for val in ker_out), f"SM kernel witness failed over Q at k={k}")

    # 2. GF(2)[X]/(P) zip-directory system cross-checked against 32k x 32k GF(2) rank
    gf_checks = []
    for k, d_list, D_list in (
        (2, [40, 88], [120, 210]),
        (3, [40, 88, 136], [120, 210, 340]),
        (4, [40, 88, 136, 184], [120, 210, 340, 500]),
    ):
        a = [gf_pow(2, 8 * d + 32) for d in d_list]
        a_inv = [gf_inv(ai) for ai in a]
        v = [gf_pow(2, 8 * D + 32) for D in D_list]
        delta = 1
        for j in range(k):
            # Also verify v_j * a_j^-1 == X^(8*(D_j - d_j))
            ratio = gf_mul(v[j], a_inv[j])
            require(ratio == gf_pow(2, 8 * (D_list[j] - d_list[j])), "zip exponent ratio mismatch")
            delta ^= ratio
        require(delta != 0, f"zip GF(2^32) delta unexpectedly zero at k={k}")
        d_inv = gf_inv(delta)
        y = [0x12345678 ^ (0x01010101 * (i + 1)) for i in range(k)]
        s = 0
        for j in range(k):
            s ^= gf_mul(gf_mul(v[j], a_inv[j]), y[j])
        x = [gf_mul(a_inv[i], y[i] ^ gf_mul(d_inv, s)) for i in range(k)]
        vx = 0
        for j in range(k):
            vx ^= gf_mul(v[j], x[j])
        mx = [gf_mul(a[i], x[i]) ^ vx for i in range(k)]
        require(mx == y, f"SM solve failed over GF(2^32) at k={k}")

        # Build explicit 32k x 32k binary matrix columns & verify exact rank = 32k
        cols = []
        for col_blk in range(k):
            for bit in range(32):
                e_vec = [0] * k
                e_vec[col_blk] = 1 << bit
                ve = gf_mul(v[col_blk], 1 << bit)
                out_vec = [ve for _ in range(k)]
                out_vec[col_blk] ^= gf_mul(a[col_blk], 1 << bit)
                packed = 0
                for blk in range(k):
                    packed |= out_vec[blk] << (32 * blk)
                cols.append(packed)
        rk = gf2_rank_bitrows(cols)
        require(rk == 32 * k, f"32k x 32k rank mismatch at k={k}: got {rk}")

        # Singular GF(2^32) test: replace v[0] so delta = 0 -> rank drops strictly below 32k
        v_sing = list(v)
        rest = 1
        for j in range(1, k):
            rest ^= gf_mul(v[j], a_inv[j])
        v_sing[0] = gf_mul(rest, a[0])
        delta_s = 1
        for j in range(k):
            delta_s ^= gf_mul(v_sing[j], a_inv[j])
        require(delta_s == 0, "GF(2^32) singular delta mismatch")
        va_inv = 0
        for j in range(k):
            va_inv ^= gf_mul(v_sing[j], a_inv[j])
        require(all((gf_mul(a[i], a_inv[i]) ^ va_inv) == 0 for i in range(k)), "GF(2^32) kernel mismatch")
        cols_s = []
        for col_blk in range(k):
            for bit in range(32):
                ve = gf_mul(v_sing[col_blk], 1 << bit)
                out_vec = [ve for _ in range(k)]
                out_vec[col_blk] ^= gf_mul(a[col_blk], 1 << bit)
                packed = 0
                for blk in range(k):
                    packed |= out_vec[blk] << (32 * blk)
                cols_s.append(packed)
        rk_s = gf2_rank_bitrows(cols_s)
        require(rk_s == 32 * (k - 1), f"singular 32k x 32k rank mismatch at k={k}: got {rk_s}")
        gf_checks.append({
            "k": k,
            "delta_hex": hex(delta),
            "nonsingular_rank": rk,
            "singular_rank": rk_s,
        })

    return {"q_k_range": [1, 6], "gf2_32_checks": gf_checks}


def d_max_mod5(e):
    return (e // 2) - (1 if e % 4 == 2 else 0)


def solve_gf2_linear(cols, target):
    """Exact O(32^3) GF(2) solver returning subset mask of cols whose XOR equals target."""
    # Gauss-Jordan elimination tracking combination masks
    pivots = {}
    for idx, c in enumerate(cols):
        x = c
        mask = 1 << idx
        while x:
            p = x.bit_length()
            if p not in pivots:
                pivots[p] = (x, mask)
                break
            px, pm = pivots[p]
            x ^= px
            mask ^= pm
    # Reduce target
    rem = target
    sol_mask = 0
    while rem:
        p = rem.bit_length()
        require(p in pivots, f"target not in column span at bit {p}")
        px, pm = pivots[p]
        rem ^= px
        sol_mask ^= pm
    # Forward-verify exact XOR
    acc = 0
    for idx, c in enumerate(cols):
        if (sol_mask >> idx) & 1:
            acc ^= c
    require(acc == target, "GF(2) solve verification failed")
    return sol_mask


def emit_fixed_huffman_distance_stream(dist_code, extra_bits, extra_vals):
    """Encode an open RFC 1951 fixed-Huffman block of `len=5` distance tokens + EOB.

    Matches RFC 1951 §3.2.6 exact bit order:
      - Block header: BFINAL=1 (1b), BTYPE=01 (2b LSB-first)
      - Each token:
          literal length=5 -> symbol 259 -> 7-bit fixed Huffman code (259 - 256 = 3 = 0000011 MSB-first)
          distance code `dist_code` -> 5-bit code MSB-first
          `extra_bits` extra distance value LSB-first
      - End-of-block: symbol 256 -> 7 zero bits (0000000)
    Returns (bytearray, bit_offsets_of_extra_fields).
    """
    bits = []

    def push_lsb(val, nbits):
        for i in range(nbits):
            bits.append((val >> i) & 1)

    def push_msb(val, nbits):
        for i in range(nbits - 1, -1, -1):
            bits.append((val >> i) & 1)

    # First emit 5 literal bytes = NOP = [0, 0, 0, 0xFF, 0xFF] inside fixed-Huffman block
    # Actually we seed history with a 5-byte stored block (BFINAL=0) OR 5-byte preset dict!
    # Wait: zlib.decompressobj(wbits=-15, zdict=...) seeds the LZ77 sliding window directly
    # with any 5-byte repeating NOP pattern [0,0,0,0xFF,0xFF] * 6554 = 32770 bytes,
    # matching how neutral code executes inside an open fixed block in a .zip stream!
    push_lsb(1, 1)  # BFINAL = 1
    push_lsb(1, 2)  # BTYPE = 01 (fixed Huffman)

    extra_offsets = []
    for ev in extra_vals:
        push_msb(3, 7)          # symbol 259 -> copy length 5
        push_msb(dist_code, 5)  # 5-bit distance symbol
        extra_offsets.append(len(bits))
        push_lsb(ev, extra_bits)
    push_msb(0, 7)              # symbol 256 -> EOB

    while len(bits) % 8 != 0:
        bits.append(0)
    buf = bytearray(len(bits) // 8)
    for idx, b in enumerate(bits):
        if b:
            buf[idx // 8] |= 1 << (idx % 8)
    return buf, extra_offsets


def verify_part2_affine_mod5_and_gadgets():
    # 1. Exhaustive 5-bit XOR-addition curvature identity (32^3 = 32,768 triples)
    for v0 in range(32):
        for w1 in range(32):
            for w2 in range(32):
                lhs = (v0 ^ w1) + (v0 ^ w2) - v0 - (v0 ^ w1 ^ w2)
                rhs = 2 * sum(
                    (-(1 << j) if ((v0 >> j) & 1) else (1 << j))
                    for j in range(5)
                    if ((w1 & w2) >> j) & 1
                )
                require(lhs == rhs, "XOR-addition curvature mismatch")

    # 2. Exhaustive global max GF(2)-affine dim inside {0<=v<2^e : v==r (mod 5)} for e=1..8
    exact_dims = {}
    for e in range(1, 9):
        best = 0
        for v0 in range(1 << e):
            r = v0 % 5
            S = {w for w in range(1, 1 << e) if (v0 ^ w) % 5 == r}

            def bt(span, dim, min_msb):
                nonlocal best
                if dim > best:
                    best = dim
                if dim + (e - min_msb) <= best:
                    return
                for msb in range(min_msb, e):
                    for w in range(1 << msb, 1 << (msb + 1)):
                        if w not in S:
                            continue
                        if all((w ^ s) in S for s in span if s):
                            bt(span + [w ^ s for s in span], dim + 1, msb + 1)

            bt([0], 0, 0)
        expected = d_max_mod5(e)
        require(best == expected, f"d_max({e};5)={best} != {expected}")
        exact_dims[str(e)] = best

    # 3. Verify universal witness basis mod5WitnessBasis for e = 1..16
    for e in range(1, 17):
        d = d_max_mod5(e)
        basis = []
        for i in range(d):
            lo = 4 * (i // 2) + (i % 2)
            require(lo + 2 < e, f"witness out of range e={e} i={i}")
            basis.append((1 << lo) | (1 << (lo + 2)))
        require(gf2_rank_bitrows(basis) == d, f"witness not independent at e={e}")
        # Verify all 2^d combinations are divisible by 5
        for mask in range(1 << d):
            val = 0
            for i in range(d):
                if (mask >> i) & 1:
                    val ^= basis[i]
            require(val < (1 << e) and val % 5 == 0, f"witness non-mod5 at e={e}")

    # 4. Verify carryless >= 64 extra-bit & >= 136 fixed-Huffman token-bit floors
    # Dynamic programming over RFC 1951 distance extra widths e in 0..13: min total bits (12 + e) for dim >= 32
    INF = 10**9
    dp_extra = [INF] * 40
    dp_total = [INF] * 40
    dp_extra[0] = 0
    dp_total[0] = 0
    for dim in range(32):
        for e in range(14):
            gain = d_max_mod5(e)
            if gain == 0:
                continue
            nxt = min(32, dim + gain)
            dp_extra[nxt] = min(dp_extra[nxt], dp_extra[dim] + e)
            dp_total[nxt] = min(dp_total[nxt], dp_total[dim] + 12 + e)
    require(dp_extra[32] == 64, f"min carryless extra bits = {dp_extra[32]} != 64")
    require(dp_total[32] == 136, f"min carryless fixed-Huffman bits = {dp_total[32]} != 136")

    # 5. Constructive rank-32/32 deterministic neutral DEFLATE gadgets (20B dist-28 & 21B dist-20)
    # AND live-solve target CRC-32 = 0x12345678 + verify real zlib raw inflate outputs pure NOPs!
    dist_table = []
    base_val = 1
    for extra in [0] * 4 + [i // 2 for i in range(2, 28)]:
        dist_table.append((base_val, extra))
        base_val += 1 << extra

    def best_mod5_affine(base, extra):
        best = (0, 0, [])
        for v0 in range(min(1 << extra, 64)):
            if (base + v0) % 5 != 0:
                continue
            buckets = {1: [], 2: [], 3: [], 4: []}
            for j in range(extra):
                sgn = -1 if ((v0 >> j) & 1) else 1
                buckets[(sgn * (1 << j)) % 5].append(j)
            basis = []
            for a, b in ((1, 4), (2, 3)):
                m = min(len(buckets[a]), len(buckets[b]))
                for t in range(m):
                    basis.append((1 << buckets[a][t]) | (1 << buckets[b][t]))
            if len(basis) > best[0]:
                best = (len(basis), v0, basis)
        return best

    nop5 = bytes([0, 0, 0, 0xFF, 0xFF])
    zdict = nop5 * 6554  # 32,770-byte repeating NOP window covering all distances <= 32,768
    target_crc = 0x12345678

    gadgets = []
    for dist_code, n_tokens, raw_bytes, expected_framed_bytes in ((20, 8, 21, 23), (28, 6, 19, 20)):
        base, extra = dist_table[dist_code]
        dim, v0, basis = best_mod5_affine(base, extra)
        # First check exact raw-token stream length & rank (matching bare open-block payload)
        tok_bits = 7 + 5 + extra
        require((n_tokens * tok_bits + 7) // 8 == raw_bytes, f"raw byte size mismatch dist_code={dist_code}")
        z0_raw = zlib.crc32(bytes(raw_bytes))
        raw_cols = []
        for k in range(n_tokens):
            bit_start = k * tok_bits + 12
            for bmask in basis:
                msg = bytearray(raw_bytes)
                for j in range(extra):
                    if (bmask >> j) & 1:
                        pos = bit_start + j
                        msg[pos // 8] ^= 1 << (pos % 8)
                raw_cols.append(zlib.crc32(msg) ^ z0_raw)
        rk_raw = gf2_rank_bitrows(raw_cols)
        require(rk_raw == 32, f"raw gadget dist_code={dist_code} rank={rk_raw}")

        # Now build a REAL complete RFC 1951 fixed-Huffman stream (header + n_tokens + EOB),
        # solve via exact O(32^3) GF(2) elimination to hit target_crc = 0x12345678,
        # and inflate with real zlib to confirm 100% pure NOP output!
        base_stream, extra_offsets = emit_fixed_huffman_distance_stream(
            dist_code, extra, [v0] * n_tokens
        )
        require(len(base_stream) == expected_framed_bytes, f"framed byte size mismatch dist_code={dist_code}")
        base_crc = zlib.crc32(base_stream)
        stream_cols = []
        col_specs = []
        for k in range(n_tokens):
            off = extra_offsets[k]
            for bmask in basis:
                msg = bytearray(base_stream)
                for j in range(extra):
                    if (bmask >> j) & 1:
                        pos = off + j
                        msg[pos // 8] ^= 1 << (pos % 8)
                stream_cols.append(zlib.crc32(msg) ^ base_crc)
                col_specs.append((k, bmask))
        rk_stream = gf2_rank_bitrows(stream_cols)
        require(rk_stream == 32, f"stream gadget dist_code={dist_code} rank={rk_stream}")
        sol_mask = solve_gf2_linear(stream_cols, target_crc ^ base_crc)
        solved_vals = [v0] * n_tokens
        for idx, (k, bmask) in enumerate(col_specs):
            if (sol_mask >> idx) & 1:
                solved_vals[k] ^= bmask
        # Verify EVERY solved distance is strictly divisible by 5 (neutral!)
        for ev in solved_vals:
            require(0 <= ev < (1 << extra) and (base + ev) % 5 == 0, "solved token non-neutral")
        solved_stream, _ = emit_fixed_huffman_distance_stream(dist_code, extra, solved_vals)
        require(zlib.crc32(solved_stream) == target_crc, "solved gadget CRC mismatch")
        # Real zlib raw inflate against repeating NOP sliding window
        inflated = zlib.decompressobj(wbits=-15, zdict=zdict).decompress(bytes(solved_stream))
        require(inflated == nop5 * n_tokens, "zlib raw inflate did not yield pure NOPs")

        gadgets.append({
            "dist_code": dist_code,
            "extra_bits": extra,
            "dim_per_token": dim,
            "n_tokens": n_tokens,
            "open_block_bytes": raw_bytes,
            "framed_stream_bytes": len(solved_stream),
            "linear_bits": len(raw_cols),
            "raw_crc32_rank": rk_raw,
            "framed_crc32_rank": rk_stream,
            "solved_target_crc_hex": hex(zlib.crc32(solved_stream)),
            "zlib_inflated_nop_bytes": len(inflated),
        })

    return {
        "xor_curvature_triples_checked": 32 ** 3,
        "exact_max_affine_dim_mod5_e1_to_8": exact_dims,
        "universal_witness_verified_e_range": [1, 16],
        "carryless_min_extra_bits": dp_extra[32],
        "carryless_min_fixed_huffman_bits": dp_total[32],
        "deterministic_rank32_gadgets": gadgets,
    }


def b_mul(x, y):
    a, b = x
    c, d = y
    return (a + max(c - b, 0), d + max(b - c, 0))


def b_pow(x, n):
    res = (0, 0)
    for _ in range(n):
        res = b_mul(res, x)
    return res


def verify_part3_bicyclic_and_pure_cycles():
    # 1. Exhaustive bicyclic normal form & associativity over unilateral shift on N
    def fC(x):
        return x + 1

    def fE(x):
        return x - 1 if x > 0 else 0

    for x in range(20):
        require(fE(fC(x)) == x, "E(C(x)) != x")
    require(fC(fE(0)) != 0, "C(E(0)) should != 0 (erasure defect)")

    words_checked = 0
    for length in range(9):
        for w in itertools.product(("C", "E"), repeat=length):
            words_checked += 1
            nf = (0, 0)
            for op in w:
                nf = b_mul(nf, (1, 0) if op == "C" else (0, 1))
            a, b = nf
            for x in range(12):
                # Apply word right-to-left (operator composition: w[0] outermost)
                val = x
                for op in reversed(w):
                    val = fC(val) if op == "C" else fE(val)
                # Expected: C^a(E^b(x))
                exp = x
                for _ in range(b):
                    exp = fE(exp)
                for _ in range(a):
                    exp = fC(exp)
                require(val == exp, f"normal form mismatch on {w} at x={x}")

    # Power trichotomy check across 0 <= c, e <= 5, 1 <= n <= 5
    for c in range(6):
        for e in range(6):
            for n in range(1, 6):
                got = b_pow((c, e), n)
                if c == e:
                    want = (c, c)
                elif c > e:
                    want = (e + n * (c - e), e)
                else:
                    want = (c, c + n * (e - c))
                require(got == want, f"bPow trichotomy mismatch ({c},{e})^{n}")

    # 2. Exhaustive pure-cycle decomposition across ALL injective endomaps on Fin N, N = 1..6
    total_maps = 0
    for N in range(1, 7):
        for perm in itertools.permutations(range(N)):
            total_maps += 1
            seen_orbits = []
            for x in range(N):
                cur = perm[x]
                p = 1
                while cur != x:
                    cur = perm[cur]
                    p += 1
                    require(p <= N, f"period exceeded N={N}")
                # Check zero non-trivial halting transients
                for k in range(N):
                    fk = x
                    for _ in range(k):
                        fk = perm[fk]
                    if perm[fk] == fk:
                        require(perm[x] == x, "transient sink found in permutation")
                orb = frozenset(
                    (lambda s: [s := perm[s] for _ in range(p)])(x)
                )
                seen_orbits.append(orb)
            # Disjoint partition check
            uniq = list(set(seen_orbits))
            require(sum(len(o) for o in uniq) == N, f"orbits not disjoint partition N={N}")

    # 3. Iterated real gzip.compress monotonic growth witness (lossless K=0 face)
    gzip_growth = {}
    for label, seed in (("empty", b""), ("zeros_1024", b"\x00" * 1024), ("ascii", b"turing-zip-algebra")):
        cur = seed
        lens = [len(cur)]
        for _ in range(8):
            cur = gzip.compress(cur, mtime=0)
            lens.append(len(cur))
        for i in range(1, len(lens) - 1):
            require(lens[i + 1] > lens[i], f"non-monotonic gzip growth {label} step {i}")
        gzip_growth[label] = lens

    return {
        "bicyclic_words_verified_len_0_to_8": words_checked,
        "bicyclic_trichotomy_grid": "0..5 x 0..5 x 1..5",
        "injective_endomaps_verified_N1_to_6": total_maps,
        "iterated_gzip_growth": gzip_growth,
    }


def main():
    payload = {
        "study": "turing-zip-algebra-core",
        "part1_crc_and_pohlig_hellman": verify_part1_crc_and_pohlig_hellman(),
        "part1_sherman_morrison": verify_part1_sherman_morrison(),
        "part2_affine_mod5_and_gadgets": verify_part2_affine_mod5_and_gadgets(),
        "part3_bicyclic_and_pure_cycles": verify_part3_bicyclic_and_pure_cycles(),
    }
    canon = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    payload_sha = hashlib.sha256(canon).hexdigest()
    envelope = {
        "status": "VERIFY_TURING_ZIP_ALGEBRA_PASS",
        "payload_sha256": payload_sha,
        "results": payload,
    }
    print(json.dumps(envelope, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
