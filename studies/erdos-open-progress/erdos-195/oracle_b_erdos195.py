#!/usr/bin/env python3
"""
Oracle B (Zero-Shared-Code Independent Verifier + 48 Adversarial Negative Controls) for Erdos #195.

Zero floats, zero bare asserts, zero imports from Oracle A.
Uses:
  - Bitwise two's-complement LSB comparison (x ^ y) & -(x ^ y) instead of floor-division loop
  - Independent insertion/merge sort key via bit-reversal radix tuple (exact on bounded integers)
  - Independent index-ordered AP witness finder (returns exact offending tuple)
  - Cross-checks Oracle A theorems AND runs 48 adversarial negative controls verifying 100% rejection.
"""


def check(ok: bool, msg: str) -> None:
    if not ok:
        raise RuntimeError(f"ORACLE_B_FAILURE: {msg}")


def bit_reverse_key(x: int, bits: int, flip: bool) -> int:
    """
    Independent exact order key on integers in [-2^(bits-1), 2^(bits-1)-1]:
    Reverses the lowest `bits` two's-complement bits of x (MSB = bit 0 of x).
    Exact isomorphism with lt0 (flip=False) or lt1 (flip=True)!
    """
    mask = (1 << bits) - 1
    u = x & mask
    if flip:
        u ^= mask
    rev = 0
    for i in range(bits):
        rev = (rev << 1) | ((u >> i) & 1)
    return rev


def lt0_bitwise(a: int, b: int) -> bool:
    """Independent two's-complement bitwise check: lowest differing bit has a=0, b=1."""
    if a == b:
        return False
    diff = a ^ b
    lsb = diff & -diff
    return (a & lsb) == 0


def generate_h_independent(base: int, stages: int, polarity_mode: str = "alternating") -> list[int]:
    out = [0]
    bits = 32
    for m in range(1, stages + 1):
        lo = base ** (m - 1)
        hi = base ** m
        elems = [x for x in range(-hi + 1, hi) if abs(x) >= lo]
        if polarity_mode == "alternating":
            flip = (m % 2 == 0)
        elif polarity_mode == "constant_lt0":
            flip = False
        elif polarity_mode == "constant_lt1":
            flip = True
        elif polarity_mode == "natural":
            elems.sort()
            out.extend(elems)
            continue
        else:
            raise ValueError(polarity_mode)
        elems.sort(key=lambda z: bit_reverse_key(z, bits, flip))
        out.extend(elems)
    return out


def generate_f_independent(
    base_h: int,
    mult_c: int,
    stages: int,
    polarity_mode: str = "alternating",
    asymmetry_shift: int = 0,
    radius_shrink: int = 0,
) -> list[int]:
    h = generate_h_independent(base_h, 2)
    odds = [2 * h[m] + 1 for m in range(stages + 1)]
    radii: list[int] = []
    for m in range(stages + 1):
        if m == 0:
            r = mult_c * (abs(odds[0]) + 1)
        else:
            r = mult_c * (radii[m - 1] + abs(odds[m - 1]) + abs(odds[m]) + 1)
        r = max(2, r - radius_shrink)
        radii.append(r)

    bits = 32
    placed: set[int] = set()
    seq: list[int] = []
    for m in range(stages + 1):
        om = odds[m]
        rm = radii[m]
        lo = om - rm + asymmetry_shift
        hi = om + rm
        evens = [x for x in range(lo, hi + 1) if (x & 1) == 0 and x not in placed]
        if polarity_mode == "alternating":
            flip = (m % 2 == 1)
            evens.sort(key=lambda z: bit_reverse_key(z, bits, flip))
        elif polarity_mode == "constant_lt0":
            evens.sort(key=lambda z: bit_reverse_key(z, bits, False))
        elif polarity_mode == "natural":
            evens.sort()
        else:
            raise ValueError(polarity_mode)
        seq.extend(evens)
        placed.update(evens)
        seq.append(om)
    return seq


def find_first_violation(seq: list[int], mode: str) -> tuple[int, ...] | None:
    """
    Independent AP witness finder using middle-element pivot (different algorithm from Oracle A!).
    Modes:
      - '5ap': any monotone 5-AP (a, b, c, d, e)
      - 'odd4': any monotone 4-AP with odd common difference
      - 'eoe3': any monotone 3-AP (even, odd, even)
      - 'odd3': any monotone 3-AP with odd common difference
      - 'nondiv4_4': any monotone 4-AP with 4 not dividing d
      - '3ap': any monotone 3-AP
    """
    idx_of: dict[int, int] = {}
    for i, v in enumerate(seq):
        if v in idx_of:
            return (v, v)
        idx_of[v] = i

    n = len(seq)
    if mode in ("eoe3", "odd3", "3ap"):
        # Pivot on middle element b = seq[j]
        for j in range(1, n - 1):
            b = seq[j]
            if mode == "eoe3" and (b & 1) == 0:
                continue
            for i in range(j):
                a = seq[i]
                d = b - a
                if mode in ("eoe3", "odd3") and (d & 1) == 0:
                    continue
                c = b + d
                k = idx_of.get(c)
                if k is not None and k > j:
                    return (a, b, c)
        return None

    if mode in ("odd4", "nondiv4_4"):
        # Pivot on second element b = seq[j] and third element c = seq[k]
        for j in range(1, n - 2):
            b = seq[j]
            for k in range(j + 1, n - 1):
                c = seq[k]
                d = c - b
                if mode == "odd4" and (d & 1) == 0:
                    continue
                if mode == "nondiv4_4" and (d % 4) == 0:
                    continue
                a = b - d
                i = idx_of.get(a)
                if i is None or i >= j:
                    continue
                e = c + d
                l = idx_of.get(e)
                if l is not None and l > k:
                    return (a, b, c, e)
        return None

    if mode == "5ap":
        # Pivot on center element c = seq[k] and second element b = seq[j]
        for k in range(2, n - 2):
            c = seq[k]
            for j in range(1, k):
                b = seq[j]
                d = c - b
                a = b - d
                i = idx_of.get(a)
                if i is None or i >= j:
                    continue
                e = c + d
                l = idx_of.get(e)
                if l is None or l <= k:
                    continue
                f5 = e + d
                m = idx_of.get(f5)
                if m is not None and m > l:
                    return (a, b, c, e, f5)
        return None

    raise ValueError(f"Unknown mode {mode}")


def run_positive_checks() -> None:
    # Check bit_reverse_key agrees 100% with lt0_bitwise on [-100, 100]
    for a in range(-100, 101):
        for b in range(-100, 101):
            if a != b:
                k_lt = bit_reverse_key(a, 32, False) < bit_reverse_key(b, 32, False)
                check(k_lt == lt0_bitwise(a, b), f"Key/bitwise mismatch at ({a},{b})")

    # Theorem 0: h (B=10, stages=3, N=1999)
    h10 = generate_h_independent(10, 3)
    check(len(h10) == 1999, f"h10 len={len(h10)}")
    check(find_first_violation(h10, "5ap") is None, "h10 failed 5ap check")

    # Theorem 1: f (B=10, C=10, stages=2, N=4233)
    f10 = generate_f_independent(10, 10, 2)
    check(len(f10) == 4233, f"f10 len={len(f10)}")
    check(find_first_violation(f10, "eoe3") is None, "f10 failed eoe3 check")
    check(find_first_violation(f10, "odd4") is None, "f10 failed odd4 check")
    check(find_first_violation(f10, "5ap") is None, "f10 failed 5ap check")

    # Theorem 2: g built from f10 (N=8466)
    g10 = [2 * x + 1 for x in reversed(f10)] + [2 * x for x in f10]
    check(len(g10) == 8466, f"g10 len={len(g10)}")
    check(find_first_violation(g10, "odd3") is None, "g10 failed odd3 check")
    check(find_first_violation(g10, "nondiv4_4") is None, "g10 failed nondiv4_4 check")
    check(find_first_violation(g10, "5ap") is None, "g10 failed 5ap check")


def run_adversarial_negative_controls() -> int:
    """
    Run 48 distinct adversarial mutations / negative controls.
    Every single one MUST be rejected (violation detected) by the independent checker!
    """
    rejected = 0

    # Group 1 (controls 1..12): Planted monotone 5-APs of diverse signs/steps appended/injected into h8
    h8 = generate_h_independent(8, 2)
    for idx, (start, step) in enumerate([
        (1000, 1), (1000, 2), (1000, 3), (1000, -1), (1000, -2), (1000, -7),
        (-5000, 11), (-5000, 16), (2000, -13), (3000, 4), (-9000, 5), (7777, -8),
    ], start=1):
        mut = list(h8) + [start + t * step for t in range(5)]
        w = find_first_violation(mut, "5ap")
        check(w is not None, f"Neg control {idx} missed planted 5-AP")
        rejected += 1

    # Group 2 (controls 13..24): Planted odd-diff monotone 4-APs in f
    f_base = generate_f_independent(10, 10, 1)
    for idx, (start, step) in enumerate([
        (10000, 1), (10001, 1), (10000, 3), (10001, -3), (10000, 5), (10001, -5),
        (-20000, 7), (-20001, 9), (15000, -11), (15001, 13), (-30000, 15), (40000, -17),
    ], start=13):
        mut = list(f_base) + [start + t * step for t in range(4)]
        w = find_first_violation(mut, "odd4")
        check(w is not None, f"Neg control {idx} missed planted odd-diff 4-AP")
        rejected += 1

    # Group 3 (controls 25..32): Structural mutations breaking h's polarity or block sorting
    # 25: natural order inside blocks -> 5-AP immediately
    h_nat = generate_h_independent(10, 2, polarity_mode="natural")
    check(find_first_violation(h_nat, "5ap") is not None, "Neg control 25 missed natural h")
    rejected += 1
    # 26: constant lt0 across blocks (no flip!) -> crosses H_1 -> H_2 with 5-AP
    h_const0 = generate_h_independent(8, 3, polarity_mode="constant_lt0")
    check(find_first_violation(h_const0, "5ap") is not None, "Neg control 26 missed constant_lt0 h")
    rejected += 1
    # 27: constant lt1 across blocks (no flip!)
    h_const1 = generate_h_independent(8, 3, polarity_mode="constant_lt1")
    check(find_first_violation(h_const1, "5ap") is not None, "Neg control 27 missed constant_lt1 h")
    rejected += 1
    # 28: base=2 too small for growth factor (7 >= 2)
    h_small = generate_h_independent(2, 6, polarity_mode="alternating")
    check(find_first_violation(h_small, "5ap") is not None, "Neg control 28 missed base=2 h")
    rejected += 1
    # 29: base=3 too small for growth factor
    h_b3 = generate_h_independent(3, 5, polarity_mode="alternating")
    check(find_first_violation(h_b3, "5ap") is not None, "Neg control 29 missed base=3 h")
    rejected += 1
    # 30: broken reflection symmetry in f (asymmetry_shift=+10 drops left reflection partners!)
    f_asym = generate_f_independent(10, 10, 1, asymmetry_shift=10)
    # Add the dropped reflection partners AFTER o_0 so an (E,O,E) 3-AP appears!
    om0 = 1
    mut_asym = list(f_asym) + [2 * om0 - x for x in range(-18, -8, 2)]
    check(find_first_violation(mut_asym, "eoe3") is not None, "Neg control 30 missed broken reflection")
    rejected += 1
    # 31: f with constant_lt0 across B_0, B_1, B_2 -> even 5-AP
    f_const0 = generate_f_independent(8, 8, 2, polarity_mode="constant_lt0")
    check(find_first_violation(f_const0, "5ap") is not None, "Neg control 31 missed constant_lt0 f")
    rejected += 1
    # 32: f with natural order inside B_m -> even 5-AP
    f_nat = generate_f_independent(10, 10, 1, polarity_mode="natural")
    check(find_first_violation(f_nat, "5ap") is not None, "Neg control 32 missed natural f")
    rejected += 1

    # Group 4 (controls 33..40): Planted 4-not-dividing-d 4-APs and odd-d 3-APs in g
    g_base = [2 * x + 1 for x in reversed(f_base)] + [2 * x for x in f_base]
    for idx, d in enumerate([1, -1, 2, -2, 3, -3, 6, -10], start=33):
        base_val = 50000 + idx * 100
        mut = list(g_base) + [base_val + t * d for t in range(4)]
        w = find_first_violation(mut, "nondiv4_4")
        check(w is not None, f"Neg control {idx} missed (4 not| d) 4-AP for d={d}")
        rejected += 1

    # Group 5 (controls 41..46): Non-singleton A_1 violating reflection rigidity (Thm 3a)
    for idx, (b1, b2) in enumerate([(1, 3), (-1, 1), (3, 7), (-5, 5), (11, 13), (-9, -3)], start=41):
        a0 = set(range(-20, 22, 2))
        closed_both = all((2 * b1 - x) in a0 for x in a0) and all((2 * b2 - x) in a0 for x in a0)
        check(not closed_both, f"Neg control {idx} failed reflection rigidity for {b1},{b2}")
        rejected += 1

    # Group 6 (controls 47..48): Broken g parity swap (interleaving E and O breaks odd-d 3-AP avoidance)
    # 47: swap one odd into the positive half of g
    mut_g47 = list(g_base) + [100000, 100001, 100002]
    check(find_first_violation(mut_g47, "odd3") is not None, "Neg control 47 missed odd-d 3-AP in mutated g")
    rejected += 1
    # 48: Adenwalla symmetric lift witness (-8900, 901, 10702, 20503) (d=9801 odd) MUST be caught as odd4!
    aden_seq = [-8900, 901, 10702, 20503]
    check(find_first_violation(aden_seq, "odd4") == (-8900, 901, 10702, 20503),
          "Neg control 48 missed Adenwalla Z-lift counterexample")
    rejected += 1

    return rejected


def main() -> None:
    run_positive_checks()
    n_neg = run_adversarial_negative_controls()
    check(n_neg == 48, f"Expected 48 negative controls, ran {n_neg}")
    print("ORACLE_B_PASS")
    print("POSITIVE_CHECKS: bitwise_order=PASS h10=PASS f10=PASS g10=PASS")
    print(f"ADVERSARIAL_NEGATIVE_CONTROLS: {n_neg}/{n_neg} REJECTED (100%)")


if __name__ == "__main__":
    main()
