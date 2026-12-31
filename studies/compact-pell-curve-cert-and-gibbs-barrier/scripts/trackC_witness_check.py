#!/usr/bin/env python3
"""Track C: exact audit of the projective_abc_of_Bexp witnesses used for
Waring (n = 2) and Pillai (n = 5).  Exact ints, 0 floats, 0 bare asserts."""
import sys

FAILS = []
PASSES = [0]


def need(cond, msg):
    if cond:
        PASSES[0] += 1
    else:
        FAILS.append(msg)


def hyps(n, l, r, B, E):
    m = 2 ** l
    D = 3200 * l + 6900
    M = 2 * D + 11799
    K = ((20 * (r + m) + 1) * r + D - 1) // D
    s1 = (n + 2) * 11799 < D
    s2 = 8 * D * (n + 2) <= r * (D - (n + 2) * 11799)
    hB = 2 * (m + 1) * K * M + 2 <= 2 ** B
    hE = 2 ** 35 * 25 * (15 * r + 18) * (m + 1) * (1 + (m + 2) * B) <= 2 ** E
    return l >= 6 and r >= 2 and s1 and s2 and hB and hE


def best_for(n, lspan=30):
    best = None
    for l in range(6, 6 + lspan + 40):
        D = 3200 * l + 6900
        if not (n + 2) * 11799 < D:
            continue
        den = D - (n + 2) * 11799
        r = max(2, -(-8 * D * (n + 2) // den))
        m = 2 ** l
        M = 2 * D + 11799
        K = ((20 * (r + m) + 1) * r + D - 1) // D
        B = (2 * (m + 1) * K * M + 2 - 1).bit_length()
        E = (2 ** 35 * 25 * (15 * r + 18) * (m + 1) * (1 + (m + 2) * B) - 1).bit_length()
        need(hyps(n, l, r, B, E), f"search point valid n={n} l={l}")
        if best is None or E < best[4]:
            best = (n, l, r, B, E)
    return best


def main():
    for (n, l, r, B, E, upstream) in ((2, 13, 1191, 43, 86, 113), (5, 24, 4235, 67, 110, 149)):
        need(hyps(n, l, r, B, E), f"witness n={n}")
        need(not hyps(n, l, r, B, E - 1), f"E tight n={n}")
        need(not hyps(n, l, r, B - 1, E), f"B tight n={n}")
        need(not hyps(n, l, r - 1, B, E), f"r minimal n={n}")
        bst = best_for(n)
        need(bst[4] == E, f"E={E} optimal over the wrapper n={n}")
        need(upstream == 12 * n + 89, f"upstream abc_explicit exponent n={n}")
        print(f"n={n}: witness (l={l}, r={r}, B_exp={B}) -> E={E}; E-1, B-1, r-1 all fail; "
              f"wrapper optimum E={bst[4]} at l={bst[1]}; upstream E={upstream}; "
              f"log2 D shrinks by 2^{upstream - E}")
    # Waring: waringIdeal_of_doubleExp needs e >= 3 and gives k >= 2^(2^e + 6)
    need(86 >= 3, "e >= 3")
    print("Waring: WaringIdeal k for k >= 2^(2^86 + 6)  (upstream had 2^(2^113 + 6))")
    print(f"checks passed: {PASSES[0]}, failed: {len(FAILS)}")
    for f in FAILS:
        print("FAIL:", f)
    if FAILS:
        sys.exit(1)
    print("ALL OK")


if __name__ == "__main__":
    main()
