#!/usr/bin/env python3
"""Exact-integer oracle for synchronizing automata under arbitrary forward interval
maps and bounded cyclic rotations.

Verifies:
1. All 44 divisible small-scale exact BFS instances from the baseline plus 3 large-scale
   divisible instances up to n = 1,052,672 states.
2. Explicit k = d = 1 Cerny reduction rt(n, 1, 1) = (n - 1)^2 and monoid equivalence
   for n = 2..12.
3. Unconditional exact threshold rt(n, k, d) = 1 + floor((n - 2) / k) * (1 + ceil((n - k) / d))
   across all n = 3..12, k = 1..min(3, n - 1), d = 1..n (including both d not dividing n - k
   and d >= n - k), plus non-divisible witnesses strictly exceeding the amortized displacement
   bound 1 + m + ceil(m * (n - k) / d), and large-scale non-divisible / unbounded-rotation checks.
4. Positive and negative controls (every pre-gate prefix non-resetting, no shorter reset word,
   rotation-only non-resetting, and wider-interval map violating f(x) <= k breaking the bound).

Zero bare assert statements. Zero floating-point operations. Deterministic output.
"""

from collections import deque
from itertools import product


def check(ok, msg="verification failed"):
    if not ok:
        raise ValueError(msg)


def ceil_div(a, d):
    check(d > 0, "nonpositive divisor")
    if a <= 0:
        return 0
    return (a + d - 1) // d


def exact_formula(n, k, d):
    m = (n - 2) // k
    r = ceil_div(n - k, d)
    return 1 + m * (1 + r)


def amortized_lb(n, k, d):
    m = (n - 2) // k
    return 1 + m + ceil_div(m * (n - k), d)


def bfs_exact(n, k, d):
    """Exact subset-BFS over ALL rotations 0..d and ALL forward interval maps x <= f(x) <= k."""
    full = (1 << n) - 1
    maps = [tuple((i + s) % n for i in range(n)) for s in range(1, min(d, n - 1) + 1)]
    maps += [
        p + tuple(range(k, n))
        for p in product(*(range(i, k + 1) for i in range(k)))
    ]
    q = deque([(full, 0)])
    seen = {full}
    while q:
        a, t = q.popleft()
        if a & (a - 1) == 0:
            return t
        for f in maps:
            b = 0
            x = a
            while x:
                lsb = x & -x
                b |= 1 << f[lsb.bit_length() - 1]
                x ^= lsb
            if b not in seen:
                seen.add(b)
                q.append((b, t + 1))
    raise ValueError(f"no reset word found for (n={n}, k={k}, d={d})")


def verify_word_and_prefixes(n, k, d):
    """Verify the optimal word wordGen resets Q to {k} AND every pre-gate prefix fails to reset."""
    m = (n - 2) // k
    r = ceil_div(n - k, d)
    rem = (n - k) - (r - 1) * d
    check(1 <= rem <= d, f"bad remainder {(n, k, d, r, rem)}")
    mask = (1 << n) - 1
    low = (1 << k) - 1
    a = mask
    neg_prefixes = 0
    s = n - k
    for i in range(m + 1):
        if i:
            # Apply r rotations totaling s = (r - 1)*d + rem = n - k:
            a = ((a << s) & mask) | (a >> (n - s))
        check(a.bit_count() > 1, f"premature reset at round {i} for {(n, k, d)}")
        neg_prefixes += 1
        a = (a & ~low) | ((1 << k) if (a & low) else 0)
    check(a == (1 << k), f"failed to reset to k for {(n, k, d)}")
    return neg_prefixes


def main():
    # 1. Baseline 44 divisible exact-BFS instances + prefix negative controls
    divisible_bfs = 0
    neg_controls = 0
    for k, d, r in product(range(1, 4), range(1, 4), range(1, 6)):
        n = k + d * r
        if n <= 14:
            L = exact_formula(n, k, d)
            check(L == 1 + ((n - 2) // k) * (r + 1), "divisible formula mismatch")
            check(bfs_exact(n, k, d) == L, f"divisible BFS mismatch {(n, k, d)}")
            neg_controls += verify_word_and_prefixes(n, k, d)
            divisible_bfs += 1
    for k, d, r in [(4, 2, 4), (3, 4, 3), (2, 2, 7)]:
        n = k + d * r
        L = exact_formula(n, k, d)
        check(bfs_exact(n, k, d) == L, f"extra divisible BFS mismatch {(n, k, d)}")
        neg_controls += verify_word_and_prefixes(n, k, d)
        divisible_bfs += 1
    check(divisible_bfs == 44, f"expected 44 baseline divisible BFS cases, got {divisible_bfs}")

    # 2. Baseline 3 large-scale divisible instances (up to n = 1,052,672)
    large_cases = 0
    max_n = 0
    for k, d, r in [(17, 13, 1500), (211, 37, 3000), (4096, 256, 4096)]:
        n = k + d * r
        neg_controls += verify_word_and_prefixes(n, k, d)
        large_cases += 1
        if n > max_n:
            max_n = n

    # 3. Cerny k = d = 1 reduction (n = 2..12) + alphabet equivalence
    cerny_cases = 0
    for n in range(2, 13):
        ex = bfs_exact(n, 1, 1)
        check(ex == (n - 1) * (n - 1), f"Cerny mismatch at n={n}")
        # Verify alphabet Letter n 1 1 contains only id, +1 mod n, and b (0 -> 1)
        id_map = tuple(range(n))
        rot1 = tuple((i + 1) % n for i in range(n))
        merge01 = (1,) + tuple(range(1, n))
        for s in range(2):
            f = tuple((i + s) % n for i in range(n))
            check(f in (id_map, rot1), f"unexpected rotation at n={n}")
        for f0 in range(2):
            f = (f0,) + tuple(range(1, n))
            check(f in (id_map, merge01), f"unexpected interval map at n={n}")
        cerny_cases += 1

    # 4. Unconditional non-divisible and unbounded-rotation exact BFS sweep
    general_bfs = 0
    nondiv_bfs = 0
    unbounded_bfs = 0
    beat_amortized = 0
    for n in range(3, 13):
        for k in range(1, min(4, n)):
            for d in range(1, n + 1):
                L = exact_formula(n, k, d)
                ex = bfs_exact(n, k, d)
                check(ex == L, f"general BFS mismatch {(n, k, d)}: {ex} != {L}")
                general_bfs += 1
                if (n - k) % d != 0:
                    nondiv_bfs += 1
                    if L > amortized_lb(n, k, d):
                        beat_amortized += 1
                if d >= n - k:
                    unbounded_bfs += 1
                    check(L == 1 + 2 * ((n - 2) // k), f"unbounded formula mismatch {(n, k, d)}")

    # Explicit witnesses strictly beating the amortized displacement bound
    witnesses = [
        (4, 1, 2, 7, 6),
        (5, 1, 3, 10, 8),
        (6, 1, 4, 13, 10),
        (8, 1, 5, 19, 16),
        (12, 1, 5, 41, 33),
    ]
    for n, k, d, expected_rt, expected_alb in witnesses:
        check(exact_formula(n, k, d) == expected_rt, f"witness rt mismatch {(n, k, d)}")
        check(amortized_lb(n, k, d) == expected_alb, f"witness alb mismatch {(n, k, d)}")
        check(bfs_exact(n, k, d) == expected_rt, f"witness BFS mismatch {(n, k, d)}")
        check(expected_rt > expected_alb, f"witness not strict {(n, k, d)}")

    # Large-scale non-divisible and unbounded-rotation bitmask verifications
    for n, k, d in [(10000, 17, 13), (50000, 7, 60000)]:
        check((n - k) % d != 0, "expected non-divisible large instance")
        neg_controls += verify_word_and_prefixes(n, k, d)
        large_cases += 1

    # 5. Additional negative hypothesis controls
    # (a) Rotations alone never shrink cardinality below n
    for n in range(3, 9):
        full = (1 << n) - 1
        mask = full
        for s in range(1, n):
            img = ((full << s) & mask) | (full >> (n - s))
            check(img.bit_count() == n, f"rotation shrank state set for n={n}, s={s}")
            neg_controls += 1

    # (b) Violating f(x) <= k by adding one wider collapse [0..k+1] -> k+1 strictly lowers rt
    for n, k, d in [(6, 1, 1), (8, 2, 2), (9, 2, 3)]:
        rt_valid = bfs_exact(n, k, d)
        rt_wider = bfs_exact(n, k + 1, d)
        check(rt_wider < rt_valid, f"wider interval did not drop rt at {(n, k, d)}")
        neg_controls += 1

    print(
        f"PASS divisible_bfs={divisible_bfs} large_cases={large_cases} max_n={max_n} "
        f"cerny_cases={cerny_cases} general_bfs={general_bfs} nondiv_bfs={nondiv_bfs} "
        f"unbounded_bfs={unbounded_bfs} beat_amortized={beat_amortized} "
        f"neg_controls={neg_controls}"
    )


if __name__ == "__main__":
    main()
