#!/usr/bin/env python3
"""Deterministic exact-arithmetic verifier for studies/mockingbird-fp8-int64-cert/.

Pure Python stdlib (int, fractions.Fraction, hashlib). Zero bare asserts.
Byte-identical stdout across python3 -I -B, -I -O -B, and -I -B -W error.
CPU exact reference only; no GPU launched and no speedup claimed.
"""

from __future__ import annotations

import hashlib
import sys
from fractions import Fraction


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError("VERIFICATION_FAILED: " + msg)


def verify_a2_and_jets() -> dict[str, object]:
    # Exact cleared-denominator A_2 identity across rational samples
    for q in (1, 2, 5, 16, 81):
        for p in range(0, q + 1):
            poly = 15 * p * (q ** 4) - 10 * (p ** 3) * (q ** 2) + 3 * (p ** 5)
            gap = 8 * (q ** 5) - poly
            rhs = ((q - p) ** 3) * (8 * q * q + 9 * p * q + 3 * p * p)
            require(gap == rhs, "A2 factorization")
            require(0 <= gap <= 20 * q * q * ((q - p) ** 3), "A2 cubic contraction")

    # CERT8 step-8 dyadic offsets & jet at s = 1
    a8 = Fraction(15 * (1 << 49) + 211058657, 1 << 52)
    b8 = Fraction(-10 * (1 << 49) - 234900081, 1 << 52)
    c8 = Fraction(3 * (1 << 51) + 95365713, 1 << 54)
    require(a8 - Fraction(15, 8) == Fraction(211058657, 1 << 52), "da")
    require(b8 - Fraction(-10, 8) == Fraction(-234900081, 1 << 52), "db")
    require(c8 - Fraction(3, 8) == Fraction(95365713, 1 << 54), "dc")
    require(a8 + b8 + c8 - 1 == Fraction(17, 1 << 54), "p(1)-1")
    require(a8 + 3 * b8 + 5 * c8 == Fraction(-1497737779, 1 << 54), "p'(1)")
    require(6 * b8 + 20 * c8 == Fraction(-932571921, 1 << 52), "p''(1)")

    # Stored ORTHO_MARGIN = 1.0125 binary64 and fp32 gaps against 81/80
    m_exact = Fraction(81, 80)
    m_f64 = Fraction(4559894622712627, 1 << 52)
    m_f32 = Fraction(4246733, 1 << 22)
    require(m_exact - m_f64 == Fraction(1, 5 * (1 << 52)), "f64 margin gap")
    require(m_f32 - m_exact == Fraction(1, 5 * (1 << 22)), "f32 margin gap")
    return {"a2_pairs_checked": sum(q + 1 for q in (1, 2, 5, 16, 81)), "jets_ok": 1}


def verify_int64_monoid() -> dict[str, object]:
    term_max = (1 << 40) - (1 << 17) + 1
    require(term_max == 1099511496705, "term_max")
    n_max = ((1 << 63) - 1) // term_max
    require(n_max == (1 << 23) == 8388608, "N_max flat")
    require(term_max * n_max < (1 << 63) <= term_max * (n_max + 1), "N_max sharp")

    shifted_chunk = (4096 * term_max) // 1024
    require(shifted_chunk == 4 * term_max == 4398045986820, "shifted_chunk")
    full_63 = ((1 << 63) - 1) // shifted_chunk
    rem_63 = ((1 << 63) - 1) - full_63 * shifted_chunk
    part_63 = (rem_63 * 1024) // term_max
    require((part_63 * term_max + 1023) // 1024 <= rem_63, "part_63 fits")
    require(((part_63 + 1) * term_max + 1023) // 1024 > rem_63, "part_63 sharp")
    n_shifted = full_63 * 4096 + part_63
    full_62 = ((1 << 62) - 1) // shifted_chunk
    rem_62 = ((1 << 62) - 1) - full_62 * shifted_chunk
    part_62 = (rem_62 * 1024) // term_max
    require((part_62 * term_max + 1023) // 1024 <= rem_62, "part_62 fits")
    require(((part_62 + 1) * term_max + 1023) // 1024 > rem_62, "part_62 sharp")
    n_62 = full_62 * 4096 + part_62
    n_nan = ((1 << 63) - 1) // (1 << 41)
    require(full_63 == 2097152 and part_63 == 1023 and n_shifted == 8589935615, "N_max shifted")
    require(full_62 == 1048576 and part_62 == 511 and n_62 == 4294967807, "N_max T<2^62")
    require(n_nan == 4194303, "N_max 2^41 cap")

    # 100 deterministic LCG permutation/tree folds on a 256-element vector
    mask64 = (1 << 64) - 1
    state = 20270101
    vals = []
    for _ in range(256):
        state = (1103515245 * state + 12345) & 0x7FFFFFFF
        vals.append((state * 1000003) % term_max)
    ref = sum(vals) & mask64
    distinct = set()
    for trial in range(100):
        arr = list(vals)
        for i in range(len(arr) - 1, 0, -1):
            state = (1103515245 * state + 12345) & 0x7FFFFFFF
            j = state % (i + 1)
            arr[i], arr[j] = arr[j], arr[i]
        # Pairwise tree reduction
        cur = arr
        while len(cur) > 1:
            nxt = []
            for idx in range(0, len(cur), 2):
                if idx + 1 < len(cur):
                    nxt.append((cur[idx] + cur[idx + 1]) & mask64)
                else:
                    nxt.append(cur[idx] & mask64)
            cur = nxt
        distinct.add(cur[0])
    require(distinct == {ref}, "100 trees span 0")
    return {"term_max": term_max, "n_max": n_max, "n_shifted": n_shifted, "tree_distinct": len(distinct)}


def build_e4m3_grid() -> list[Fraction]:
    pts = [Fraction(0)]
    for m in range(1, 8):
        pts.append(Fraction(m, 8) * Fraction(1, 64))
    for e in range(1, 15):
        for m in range(8):
            pts.append((1 + Fraction(m, 8)) * (Fraction(2) ** (e - 7)))
    for m in range(7):
        pts.append((1 + Fraction(m, 8)) * (Fraction(2) ** 8))
    return sorted(set(pts + [-v for v in pts]))


def quant_e4m3(x: Fraction, grid: list[Fraction]) -> Fraction:
    if x <= grid[0]:
        return grid[0]
    if x >= grid[-1]:
        return grid[-1]
    lo, hi = 0, len(grid) - 1
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if grid[mid] <= x:
            lo = mid
        else:
            hi = mid
    dl = abs(x - grid[lo])
    dr = abs(grid[hi] - x)
    if dl < dr:
        return grid[lo]
    if dr < dl:
        return grid[hi]
    # Exact ties-to-even: grid index parity on nonnegative branch matches mantissa LSB
    zero_idx = grid.index(Fraction(0))
    return grid[lo] if ((lo - zero_idx) % 2 == 0) else grid[hi]


def verify_two_slice_and_binades() -> dict[str, object]:
    grid = build_e4m3_grid()

    def q2(x: Fraction) -> Fraction:
        q1 = quant_e4m3(x, grid)
        return q1 + Fraction(1, 64) * quant_e4m3(64 * (x - q1), grid)

    # Check all 513 1024th grid points on [1/2, 1]
    max_unit = Fraction(0)
    for num in range(512, 1025):
        x = Fraction(num, 1024)
        err = abs(x - q2(x))
        if err > max_unit:
            max_unit = err
    require(max_unit == Fraction(1, 1024), "unit max 1/1024")
    require(Fraction(39, 40000) == Fraction(1, 1024) - Fraction(1, 640000), "9.75e-4 gap")

    # Verify exact 4-binade witnesses: [1/2,1], [1,2], [2,4], [4,8]
    expected = [
        (Fraction(529, 1024), Fraction(1, 1024)),
        (Fraction(529, 512), Fraction(1, 512)),
        (Fraction(529, 256), Fraction(1, 256)),
        (Fraction(529, 128), Fraction(1, 128)),
    ]
    for x, want_err in expected:
        got = abs(x - q2(x))
        require(got == want_err, f"binade witness {x}")
        require(got / x == Fraction(1, 529), "constant rel err 1/529")

    # Exact split_flags BAND falsifiers
    band_cap = Fraction(102, 100000)
    require(Fraction(33, 10) * Fraction(1, 1024) > band_cap, "3.3*2^-10 > band cap")
    require(Fraction(1, 256) > band_cap, "1/256 > band cap")
    require(Fraction(1, 32) > band_cap, "1/32 > band cap")
    return {"max_unit": str(max_unit), "peak_2_4": "1/256", "rel_err": "1/529"}


def main() -> int:
    a2 = verify_a2_and_jets()
    mon = verify_int64_monoid()
    sl = verify_two_slice_and_binades()

    lines = [
        "STATUS=MOCKINGBIRD_FP8_INT64_CERT_PASS",
        f"A2_JETS pairs={a2['a2_pairs_checked']} jets_ok={a2['jets_ok']}",
        f"INT64_MONOID term_max={mon['term_max']} n_max={mon['n_max']} n_shifted={mon['n_shifted']} trees_distinct={mon['tree_distinct']}",
        f"TWO_SLICE_E4M3 unit_max={sl['max_unit']} peak_2_4={sl['peak_2_4']} rel_err={sl['rel_err']}",
    ]
    body = "\n".join(lines) + "\n"
    digest = hashlib.sha256(body.encode("utf-8")).hexdigest()[:16]
    sys.stdout.write(body + f"RECEIPT_BODY_SHA256={digest}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
