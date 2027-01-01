"""Exact tests of the bounds and of every seed in the adjacent Lean file."""

import json
import re
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import comb
from pathlib import Path


def check(test, where):
    if not test:
        raise ArithmeticError(where)


def target(k, n):
    """Second differences of the hinge envelope recover the proposed histogram."""
    mass = k * (k - 1)
    slots = 2 * k * (2 * k - 1)

    def hinge(m):
        delta = n * mass - slots * m
        lower = max(0, delta)
        if n % 2:
            lower = max(lower, (delta + mass) // 2 + (k & m & 1))
        return lower

    q = n * mass // slots
    counts = Counter()
    for x in range(max(q - 1, 0), q + 3):
        freq = hinge(x - 1) - 2 * hinge(x) + hinge(x + 1)
        if freq:
            counts[x] = freq
    return counts


def cost(counts, t):
    return sum(f * comb(a, t) for a, f in counts.items())


def formula(k, n, t):
    """Residue form with mathematical target size t."""
    slots = 2 * k * (2 * k - 1)
    q, s = divmod(n * k * (k - 1), slots)
    result = slots * comb(q, t) + s * comb(q, t - 1)
    u, r = divmod(n, 4 * k - 2)
    j = r // 4
    if r % 4 == 1 and 0 < j < k - 1:
        c = k * min(j, k - 1 - j) + (k & j & 1)
        result += c * comb((k - 1) * u + j - 1, t - 2)
    return result


def anchor_value(k, n, t):
    """Direct evaluation of the natural-number operations in Lean."""
    mass = k * (k - 1)
    slots = 2 * k * (2 * k - 1)
    q, s = divmod(n * mass, slots)
    a = max(0, q - 1) if n % 2 and s < mass else q
    e = 0
    if n % 2:
        bump = 2 if k % 2 and (a + 1) % 2 else 0
        e = max(0, (n + 1) * mass + bump - slots * (a + 1)) // 2
    return slots * comb(a, t) + (n * mass - slots * a) * comb(a, t - 1) + e * comb(a, t - 2)


def histogram(k, columns):
    mask = (1 << len(columns)) - 1
    rows = [sum(((c >> i) & 1) << j for j, c in enumerate(columns)) for i in range(2 * k)]
    return Counter(
        z.bit_count() for i, j in combinations(rows, 2) for z in (i & j, mask ^ (i | j))
    )


def transpose(k, n):
    mass = 2 * k * (comb(n // 2, 2) + comb(n - n // 2, 2))
    slots = n * (n - 1)
    if not slots:
        return 0
    q, s = divmod(mass, slots)
    return slots * comb(q, 2) + s * q


def sweep():
    count = 0
    for k in range(1, 67):
        slots = 2 * k * (2 * k - 1)
        for n in range(3 * (4 * k - 2)):
            h = target(k, n)
            check(min(h.values()) > 0 and sum(h.values()) == slots, (k, n, h))
            check(cost(h, 1) == n * k * (k - 1), (k, n, h))
            for t in {2, 3, 4, 5, 6, max(2, max(h) - 1), max(2, max(h)), max(h) + 2, n + 2}:
                check(cost(h, t) == formula(k, n, t) == anchor_value(k, n, t), (k, n, t, h))
                count += 1
    print("hinge, anchor and residue comparisons", count)
    for k in range(4, 501):
        n = 2 * k - 1
        h = k // 2
        gap = h * (h - 1) if k % 2 == 0 else h * h - h % 2
        check(transpose(k, n) - formula(k, n, 2) == gap > 0, (k, n, gap))
    print("boundary gaps verified for k = 4 through 500")


def audit_pairs():
    count = 0
    for n in range(16):
        for u, v, w in combinations_with_replacement(range(n + 1), 3):
            red, blue, a, b = u, v - u, w - v, n - w
            ri, rj = red + a, red + b
            g = abs(ri + rj - n)
            check(ri + rj + blue == red + n, (red, blue, a, b))
            same = (2 * ri > n) == (2 * rj > n)
            for m in range(n + 2):
                d = red + blue - 2 * m
                z = max(0, red - m) + max(0, blue - m)
                check(z == max(0, d, (d + g) // 2) and (d + g) % 2 == 0, (n, m, red, blue))
                if n % 2:
                    check(2 * z >= d + same, (n, m, ri, rj))
                    if 2 * z == d + same and not same:
                        check(red == blue == m, (n, m, ri, rj))
                count += 1
    print("pair checks", count)


def check_columns(k, n, columns):
    check(len(columns) == n, (k, n, "width"))
    check(all(type(c) is int and 0 <= c < 1 << (2 * k) and c.bit_count() == k
              for c in columns), (k, n, "column mask"))
    return histogram(k, columns)


def constructions():
    source = Path(__file__).with_name("EvenRowBipartiteRamsey.lean").read_text(encoding="utf-8")
    tables = re.findall(r"let data : List \(List Nat\) := (\[.*?\])\s+data\[", source, re.S)
    check(len(tables) == 4, "expected four seed tables")
    ten, short, twelve, fourteen = map(json.loads, tables)
    check(len(short) == 10, "short table")
    cases = 0
    for n, columns in enumerate(short):
        freq = check_columns(5, n, columns)
        dual = transpose(5, n)
        check(dual == [0, 0, 0, 4, 8, 20, 30, 54, 72, 104][n], ("transpose", n))
        for t in range(2, n + 3):
            lower = dual if t == 2 else 0
            if t == 3 and n % 2:
                lower = max(0, (dual + 20 - 90 + 2) // 3)
            check(cost(freq, t) == lower, ("short", n, t))
            cases += 1
    check(formula(5, 9, 2) == 100 < transpose(5, 9) == 104, "width-nine gap")
    for k, seeds in ((5, ten), (6, twelve), (7, fourteen)):
        period = 4 * k - 2
        check(len(seeds) == period, (k, "table length"))
        block = seeds[period - 2 * k]
        uniform = {k - 1: k * period}
        check(histogram(k, block) == uniform, (k, "uniformity"))
        altered = block.copy()
        altered[0] ^= 1
        check(histogram(k, altered) != uniform, (k, "undetected bit flip"))
        # Exchange one red and one blue row while preserving the column weight.
        altered = block.copy()
        c = altered[0]
        altered[0] = c ^ (c & -c) ^ ((c + 1) & ~c)
        check(check_columns(k, period, altered) != uniform, (k, "undetected swap"))
        for i, seed in enumerate(seeds):
            start = 43 if k == 7 and i == 3 else 2 * k + i
            for cycles in range(5):
                n = start + cycles * period
                freq = check_columns(k, n, block * cycles + seed)
                check(freq == target(k, n), (k, n, "profile mismatch"))
                for t in range(2, n + 3):
                    check(cost(freq, t) == formula(k, n, t) == anchor_value(k, n, t), (k, n, t))
                    cases += 1
    for k, n in ((5, 23), (5, 31), (7, 31), (7, 39), (7, 21)):
        slots = 2 * k * (2 * k - 1)
        q, s = divmod(n * k * (k - 1), slots)
        j = n % (4 * k - 2) // 4
        plain = slots * comb(q, 2) + s * q
        check(formula(k, n, 2) == plain + k * min(j, k - 1 - j) + 1, ("parity", k, n))
    print("constructed cases", cases, "including short widths and five shifts per long seed")
    print("OK negative controls")


if __name__ == "__main__":
    audit_pairs()
    sweep()
    constructions()
