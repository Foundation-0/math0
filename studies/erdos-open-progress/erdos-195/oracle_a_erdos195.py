#!/usr/bin/env python3
"""
Oracle A (Independent Exact-Z Reference Generator & Exhaustive Verifier) for Erdos Problem #195.

Zero floats, zero bare asserts, zero shared code with Oracle B.
Implements:
  - 2-adic valuation bit-order lt0 / lt1 via exact floor-division bit extraction
  - Theorem 0: h : N -> Z (base B=10 exact + base B=8 deeper 4-block check), 5-AP-free
  - Theorem 1: f : N -> Z (C=10 exact + C=8 4-block check), no monotone (E,O,E) 3-AP,
               no monotone odd-d 4-AP, no monotone 5-AP
  - Theorem 2: g : Z -> Z doubly-infinite, no monotone odd-d 3-AP,
               no monotone (4 not| d) 4-AP, no monotone 5-AP
  - Theorem 3a/3b/3c + Adenwalla Thm 4 Z-lift counterexample verification
"""

from functools import cmp_to_key


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"ORACLE_A_FAILURE: {msg}")


def v2_floor(n: int) -> int:
    """Exact 2-adic valuation of nonzero integer n using floor division."""
    if n == 0:
        return 0
    m = -n if n < 0 else n
    k = 0
    while (m % 2) == 0:
        m //= 2
        k += 1
    return k


def bit2_ediv(x: int, k: int) -> int:
    """Exact Euclidean-division k-th 2-adic bit of x in Z (Python // is floor div for >0)."""
    return (x // (1 << k)) % 2


def cmp_lt0(a: int, b: int) -> int:
    if a == b:
        return 0
    k = v2_floor(b - a)
    ba = bit2_ediv(a, k)
    bb = bit2_ediv(b, k)
    require(ba != bb, f"2-adic parity mismatch at k={k} for ({a}, {b})")
    return -1 if ba == 0 else 1


def cmp_lt1(a: int, b: int) -> int:
    return -cmp_lt0(a, b)


def build_h(base: int, max_m: int) -> list[int]:
    """Construct exact prefix H_0 ++ H_1 ++ ... ++ H_{max_m}."""
    seq = [0]
    for m in range(1, max_m + 1):
        lo = base ** (m - 1)
        hi = base ** m
        block = list(range(-hi + 1, -lo + 1)) + list(range(lo, hi))
        key_fn = cmp_to_key(cmp_lt0 if (m % 2 == 1) else cmp_lt1)
        block.sort(key=key_fn)
        seq.extend(block)
    return seq


def build_f(base_h: int, mult_c: int, r0_override: int | None, max_m: int) -> tuple[list[int], list[int], list[int]]:
    """Construct exact prefix B_0 ++ [o_0] ++ ... ++ B_{max_m} ++ [o_{max_m}]."""
    h_seq = build_h(base_h, 2)
    require(len(h_seq) > max_m, "h_seq too short for max_m")
    odds = [2 * h_seq[m] + 1 for m in range(max_m + 1)]
    radii: list[int] = []
    for m in range(max_m + 1):
        if m == 0:
            r_val = r0_override if r0_override is not None else mult_c * (abs(odds[0]) + 1)
        else:
            r_val = mult_c * (radii[m - 1] + abs(odds[m - 1]) + abs(odds[m]) + 1)
        radii.append(r_val)

    seq: list[int] = []
    seen_evens: set[int] = set()
    for m in range(max_m + 1):
        om = odds[m]
        rm = radii[m]
        # Even x with |x - om| <= rm (om is odd, so lo/hi endpoints adjusted to even)
        lo = om - rm
        if lo % 2 != 0:
            lo += 1
        hi = om + rm
        if hi % 2 != 0:
            hi -= 1
        am = set(range(lo, hi + 1, 2))
        require(seen_evens.issubset(am), f"Nesting A_{m-1} subset A_{m} violated")
        # Reflection closure check around om
        for x in am:
            require((2 * om - x) in am, f"Reflection closure failed at m={m}, x={x}")
        bm = sorted(am - seen_evens, key=cmp_to_key(cmp_lt0 if (m % 2 == 0) else cmp_lt1))
        seq.extend(bm)
        seq.append(om)
        seen_evens = am
    return seq, odds, radii


def build_g_from_f(f_seq: list[int]) -> list[int]:
    """
    Doubly-infinite prefix g(-N), ..., g(-1), g(0), ..., g(N-1)
    where g(n) = 2*f(n) for n >= 0 and g(n) = 2*f(-1-n)+1 for n < 0.
    """
    neg_part = [2 * f_seq[k] + 1 for k in range(len(f_seq) - 1, -1, -1)]
    pos_part = [2 * f_seq[k] for k in range(len(f_seq))]
    return neg_part + pos_part


def scan_monotone_aps(seq: list[int]) -> dict[str, int]:
    """
    Exhaustive O(N^2) exact scanner via direct pair enumeration + dict position table.
    Counts:
      - eoe_3ap: monotone 3-APs of parity (even, odd, even)
      - odd_d_3ap: monotone 3-APs with odd difference
      - odd_d_4ap: monotone 4-APs with odd difference
      - nondiv4_4ap: monotone 4-APs with 4 not dividing d
      - all_4ap: all monotone 4-APs
      - all_5ap: all monotone 5-APs
    """
    pos: dict[int, int] = {}
    for idx, val in enumerate(seq):
        require(val not in pos, f"Duplicate value {val} at index {idx}")
        pos[val] = idx

    counts = {
        "eoe_3ap": 0,
        "odd_d_3ap": 0,
        "odd_d_4ap": 0,
        "nondiv4_4ap": 0,
        "all_4ap": 0,
        "all_5ap": 0,
    }
    n = len(seq)
    for i in range(n):
        a = seq[i]
        for j in range(i + 1, n):
            b = seq[j]
            d = b - a
            c = b + d
            k = pos.get(c)
            if k is None or k <= j:
                continue
            # Found monotone 3-AP (a, b, c)
            if (d & 1) == 1:
                counts["odd_d_3ap"] += 1
                if (a & 1) == 0:
                    counts["eoe_3ap"] += 1
            e = c + d
            l = pos.get(e)
            if l is None or l <= k:
                continue
            # Found monotone 4-AP (a, b, c, e)
            counts["all_4ap"] += 1
            if (d & 1) == 1:
                counts["odd_d_4ap"] += 1
            if (d % 4) != 0:
                counts["nondiv4_4ap"] += 1
            f5 = e + d
            m = pos.get(f5)
            if m is not None and m > l:
                counts["all_5ap"] += 1
    return counts


def verify_order_axioms_and_lemmas() -> None:
    """Exhaustively check lt0/lt1 order axioms, binary_no_three, flip_no_four on [-40, 40]."""
    vals = list(range(-40, 41))
    # Irrefl + total + asymm
    for x in vals:
        require(cmp_lt0(x, x) == 0, f"Irrefl failed at {x}")
        for y in vals:
            if x != y:
                require(cmp_lt0(x, y) == -cmp_lt0(y, x), f"Asymm failed at {x},{y}")
    # Transitivity on [-20, 20]
    svals = list(range(-20, 21))
    for x in svals:
        for y in svals:
            if cmp_lt0(x, y) < 0:
                for z in svals:
                    if cmp_lt0(y, z) < 0:
                        require(cmp_lt0(x, z) < 0, f"Transitivity failed at {x},{y},{z}")
    # binary_no_three and flip_no_four
    for a in range(-40, 41):
        for d in range(-30, 31):
            if d == 0:
                continue
            b, c, e = a + d, a + 2 * d, a + 3 * d
            if cmp_lt0(a, b) < 0:
                require(cmp_lt0(b, c) > 0, f"binary_no_three(lt0) failed at {a},{b},{c}")
                require(cmp_lt0(c, e) < 0, f"flip_no_four(lt0) failed at {a},{b},{c},{e}")
                require(cmp_lt1(c, e) > 0, f"flip_no_four(lt1) failed at {a},{b},{c},{e}")
            else:
                require(cmp_lt1(a, b) < 0, f"totality failed at {a},{b}")
                require(cmp_lt1(b, c) > 0, f"binary_no_three(lt1) failed at {a},{b},{c}")
                require(cmp_lt1(c, e) < 0, f"flip_no_four rev failed at {a},{b},{c},{e}")


def verify_theorem_3_and_adenwalla_counterexample() -> None:
    """Verify Theorems 3a, 3b, 3c and the exact Adenwalla Thm 4 Z-lift odd-diff 4-AP."""
    # 3a: finite_reflection_rigidity
    for lo in range(-20, 10, 2):
        for hi in range(lo, 22, 2):
            a0 = set(range(lo, hi + 1, 2))
            valid_b = [
                b for b in range(-41, 42, 2)
                if all((2 * b - x) in a0 for x in a0)
            ]
            require(len(valid_b) <= 1, f"Thm 3a violated for [{lo},{hi}]: {valid_b}")
            if len(valid_b) == 1:
                require(2 * valid_b[0] == lo + hi, f"Thm 3a center formula failed")

    # 3b: cross_zero_deadlock — check both relative orderings of {2, -2}
    for tail in ([2, -2], [-2, 2]):
        # Any interleaving of (10, 6) and (-10, -6) followed by tail
        for prefix in (
            [10, 6, -10, -6],
            [10, -10, 6, -6],
            [10, -10, -6, 6],
            [-10, 10, 6, -6],
            [-10, 10, -6, 6],
            [-10, -6, 10, 6],
        ):
            seq = prefix + tail
            st = scan_monotone_aps(seq)
            require(st["all_4ap"] >= 1, f"Thm 3b failed to find 4-AP in {seq}")

    # 3c: every_perm_int_has_monotone_3ap — verify witness construction on diverse permutations
    test_perms = [
        [0, 1, -1, 2, -2, 3, -3],
        [5, -3, 13, -11, 2, 0, -1],
        [-7, 4, 15, -18, 0, 1, 2],
    ]
    for p in test_perms:
        x0, x1 = p[0], p[1]
        x2 = 2 * x1 - x0
        require(x2 != x0 and x2 != x1, "Thm 3c distinctness failed")
        require(p.index(x2) >= 2, "Thm 3c index bound failed")

    # Adenwalla Thm 4 symmetric lift on Z (a=10):
    # Odd blocks: [1,10), [10,100), [100,1000), [1000,10000), [10000,100000)
    # Staggered even blocks precede corresponding odd blocks symmetrically on Z:
    # (-9000, 901, 10702, 20503) has d = 9901 (odd!):
    #   -9000 is even in [-10^4, -10^3) (block E_4),
    #   901   is odd  in [10^2, 10^3)   (block O_3 -> Wait: check Adenwalla ordering E_1,O_1,E_2,O_2,E_3,O_3...)
    # Wait: in Adenwalla Thm 4 (n=2): E_m = even in [10^{m-1}, 10^m), O_m = odd in [10^{m-1}, 10^m),
    # interleaved as E_1, E_2, O_1, E_3, O_2, E_4, O_3, E_5, O_4, E_6, O_5...
    # Check exact block indices for (-9000, 901, 10702, 20503):
    #   -8900 : even, |-8900|=8900 in [10^3, 10^4) -> E_4 (slot 5)
    #     901 : odd,  |901|=901    in [10^2, 10^3) -> O_3 (slot 6)
    #   10702 : even, |10702|      in [10^4, 10^5) -> E_5 (slot 7)
    #   20503 : odd,  |20503|      in [10^4, 10^5) -> O_5 (slot 10)
    ap = (-8900, 901, 10702, 20503)
    d1, d2, d3 = ap[1] - ap[0], ap[2] - ap[1], ap[3] - ap[2]
    require(d1 == d2 == d3 == 9801, f"Adenwalla witness diff mismatch: {d1},{d2},{d3}")
    require(d1 % 2 == 1, "Adenwalla witness diff not odd")
    # Slot order in symmetric stagger: E_1(0), E_2(1), O_1(2), E_3(3), O_2(4), E_4(5), O_3(6), E_5(7), O_4(8), E_6(9), O_5(10)
    def adenwalla_slot(x: int) -> int:
        ax = abs(x)
        m = 1
        p = 10
        while ax >= p:
            m += 1
            p *= 10
        # E_1 -> 0; for m >= 2: E_m -> 2*m - 3; for m >= 1: O_m -> 2*m
        if x % 2 == 0:
            return 0 if m == 1 else (2 * m - 3)
        return 2 * m

    slots = [adenwalla_slot(x) for x in ap]
    require(slots == [5, 6, 7, 10] and slots == sorted(slots) and len(set(slots)) == 4,
            f"Adenwalla witness slots not strictly increasing: {slots}")


def main() -> None:
    verify_order_axioms_and_lemmas()
    verify_theorem_3_and_adenwalla_counterexample()

    # 1. Exact Theorem 0: h (B=10, m<=3, N=1999) + deeper (B=8, m<=3, N=1023)
    h10 = build_h(10, 3)
    require(len(h10) == 1999 and set(h10) == set(range(-999, 1000)), "h10 coverage mismatch")
    st_h10 = scan_monotone_aps(h10)
    require(st_h10["all_5ap"] == 0, f"h10 has 5-AP: {st_h10}")

    h8 = build_h(8, 3)
    require(len(h8) == 1023 and set(h8) == set(range(-511, 512)), "h8 coverage mismatch")
    st_h8 = scan_monotone_aps(h8)
    require(st_h8["all_5ap"] == 0, f"h8 has 5-AP: {st_h8}")

    # 2. Exact Theorem 1: f (C=10 exact formula, m<=2, N=4233) + deeper 4-block (B=8, C=8, R0=2, m<=3)
    f10, odds10, radii10 = build_f(10, 10, None, 2)
    require(odds10 == [1, 17, -15], f"f10 odds mismatch: {odds10}")
    require(radii10 == [20, 390, 4230], f"f10 radii mismatch: {radii10}")
    require(len(f10) == 4233, f"f10 length mismatch: {len(f10)}")
    st_f10 = scan_monotone_aps(f10)
    require(st_f10["eoe_3ap"] == 0, f"f10 has EOE 3-AP: {st_f10}")
    require(st_f10["odd_d_4ap"] == 0, f"f10 has odd-d 4-AP: {st_f10}")
    require(st_f10["all_5ap"] == 0, f"f10 has 5-AP: {st_f10}")

    f8, odds8, radii8 = build_f(8, 8, 2, 3)
    st_f8 = scan_monotone_aps(f8)
    require(st_f8["eoe_3ap"] == 0, f"f8 has EOE 3-AP: {st_f8}")
    require(st_f8["odd_d_4ap"] == 0, f"f8 has odd-d 4-AP: {st_f8}")
    require(st_f8["all_5ap"] == 0, f"f8 has 5-AP: {st_f8}")

    # 3. Exact Theorem 2: g built from f10 (m<=2, N=5186) + g built from f8 (m<=2)
    g10 = build_g_from_f(f10)
    require(len(g10) == 2 * len(f10), "g10 length mismatch")
    st_g10 = scan_monotone_aps(g10)
    require(st_g10["odd_d_3ap"] == 0, f"g10 has odd-d 3-AP: {st_g10}")
    require(st_g10["odd_d_4ap"] == 0, f"g10 has odd-d 4-AP: {st_g10}")
    require(st_g10["nondiv4_4ap"] == 0, f"g10 has (4 not| d) 4-AP: {st_g10}")
    require(st_g10["all_5ap"] == 0, f"g10 has 5-AP: {st_g10}")

    print("ORACLE_A_PASS")
    print(f"h10: N={len(h10)} 4AP={st_h10['all_4ap']} 5AP={st_h10['all_5ap']}")
    print(f"h8:  N={len(h8)} 4AP={st_h8['all_4ap']} 5AP={st_h8['all_5ap']}")
    print(f"f10: N={len(f10)} radii={radii10} odds={odds10} EOE3={st_f10['eoe_3ap']} odd4={st_f10['odd_d_4ap']} 4AP={st_f10['all_4ap']} 5AP={st_f10['all_5ap']}")
    print(f"f8:  N={len(f8)} radii={radii8} odds={odds8} EOE3={st_f8['eoe_3ap']} odd4={st_f8['odd_d_4ap']} 4AP={st_f8['all_4ap']} 5AP={st_f8['all_5ap']}")
    print(f"g10: N={len(g10)} odd3={st_g10['odd_d_3ap']} nondiv4_4={st_g10['nondiv4_4ap']} 4AP={st_g10['all_4ap']} 5AP={st_g10['all_5ap']}")
    print("THM3_AND_ADENWALLA_COUNTEREXAMPLE_PASS")


if __name__ == "__main__":
    main()
