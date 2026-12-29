"""Exact checks of the certificate table of lean/AbcImproved/Tuned.lean.

Lean proves that each row of TABLE gives the stated exponent. This script
checks, in integer arithmetic, the claims about the table that Lean does not
state: that no entry can be lowered with the same tuple, that each row is the
best in the box d <= 96, b <= 256, and that for n = 0 no tuple at all gives
less than 75. It also checks that TABLE is the table in the Lean file.
"""
import re
from pathlib import Path

RANGE = 211815584
D_MAX, B_MAX = 96, 256

# (t, d, u, b, l, n, e): the arguments of Abc.Tuned.sharp_rat_of_certificate.
TABLE = [
    (0, 12, 981, 1, 9, 19, 75), (1, 11, 899, 1, 15, 22, 87),
    (2, 26, 2122, 1, 20, 27, 99), (3, 19, 1552, 1, 26, 33, 111),
    (4, 53, 4323, 1, 31, 38, 123), (5, 31, 2530, 1, 37, 44, 135),
    (6, 24, 1959, 1, 43, 50, 147), (7, 50, 4079, 1, 48, 55, 158),
    (8, 34, 2774, 1, 54, 61, 170), (9, 85, 6932, 1, 59, 66, 182),
    (10, 49, 3997, 1, 65, 72, 193), (11, 36, 2937, 1, 71, 78, 205),
    (12, 72, 5872, 1, 76, 83, 216),
]


def check(condition, label):
    if not condition:
        raise ValueError(label)


def ceil_log2(x):
    return (x - 1).bit_length()


def room(d, u):
    """(48d+2)A + 2 + 64(floor(33dA/63) + 1) <= uA for every A >= 512.

    The left side minus the right side changes by a fixed amount when A grows
    by 63, so it is enough that this amount is not positive and that the
    inequality holds on 63 consecutive values of A.
    """
    step = (48 * d + 2) * 63 + 64 * 33 * d - 63 * u
    return step <= 0 and all(
        (48 * d + 2) * a + 2 + 64 * (33 * d * a // 63 + 1) <= u * a
        for a in range(512, 512 + 63))


def least_room(d):
    u = (5136 * d + 126 + 62) // 63  # least u with step <= 0
    while not room(d, u):
        u += 1
    return u


def slope(t, d, u, b, l):
    big_d, j = 16 * d * (l + 3), u + 8 * d + 1
    return (b * big_d * j + 48 * (big_d + j) + 2) * (t + 2) <= b * big_d * big_d


def product(d, u, b, l):
    """The least n with bound <= 2^n, and the product that must be <= 2^e."""
    big_d, j, m = 16 * d * (l + 3), u + 8 * d + 1, 2 ** l
    r = b * big_d
    n = ceil_log2(64 * (r + m + big_d + j))
    return n, n * (2 * m + 7) * (RANGE * (2 + 3) ** 2 * 160 * r * (m + 1))


def best_in_box(t, rooms):
    """Least exponent over d <= D_MAX, b <= B_MAX.

    For fixed (d, b) a larger u or a larger l never helps: both conditions on
    l are monotone in l, the product grows with l, and a larger u makes the
    slope condition harder and the bound larger. So the least admissible u
    and l are enough.
    """
    best = None
    for d in range(1, D_MAX + 1):
        u = rooms[d]
        j = u + 8 * d + 1
        for b in range(1, B_MAX + 1):
            # The slope condition needs D > j (t + 2), so start just below.
            l = max(0, j * (t + 2) // (16 * d) - 2)
            check(l == 0 or not slope(t, d, u, b, l - 1), (t, d, b, "start"))
            while not (512 <= b * 16 * d * (l + 3) and slope(t, d, u, b, l)):
                l += 1
            e = ceil_log2(product(d, u, b, l)[1])
            best = e if best is None else min(best, e)
    return best


def lean_table():
    path = Path(__file__).resolve().parent.parent / "lean/AbcImproved/Tuned.lean"
    text = path.read_text(encoding="utf-8")
    calls = re.findall(
        r"sharp_rat_of_certificate (\d+) \(d := (\d+)\) \(u := (\d+)\) "
        r"\(b := (\d+)\) \(l := (\d+)\) \(n := (\d+)\) \(e := (\d+)\)", text)
    exponents = re.findall(r"^  \| (\d+) => (\d+)$", text, flags=re.M)
    return ([tuple(map(int, c)) for c in calls],
            [tuple(map(int, x)) for x in exponents])


def main():
    calls, exponents = lean_table()
    check(calls == TABLE, "table differs from Tuned.lean")
    check(exponents == [(t, e) for t, *_, e in TABLE], "exponent differs")

    # Each row satisfies the six side conditions, and e is least for it.
    for t, d, u, b, l, n, e in TABLE:
        r = b * 16 * d * (l + 3)
        least_n, value = product(d, u, b, l)
        check(0 < d and 512 <= r and room(d, u), (t, "count"))
        check(slope(t, d, u, b, l), (t, "slope"))
        check(n == least_n, (t, "bound"))
        check(2 ** (e - 1) < value <= 2 ** e, (t, "exponent"))
        check(e + 5 <= 23 * t // 2 + 84 < 12 * t + 89, (t, "comparison"))

    # Each row is the best in the box.
    rooms = {d: least_room(d) for d in range(1, D_MAX + 1)}
    for t, d, u, *_, e in TABLE:
        check(u == rooms[d], (t, "least room"))
        check(best_in_box(t, rooms) == e, (t, "box"))

    # For n = 0 nothing outside the box does better than 75 either.
    # Room needs 63 u >= 5136 d + 126, so 63 j >= 5640 d + 189. The slope
    # condition at t = 0 needs 2 j < D = 16 d (l + 3), which then fails for
    # l + 3 <= 11: so l >= 9, m >= 512 and r >= 192 b d.
    for d in range(1, 4 * D_MAX):
        check(63 * rooms.get(d, least_room(d)) >= 5136 * d + 126, (d, "room"))
    check(2 * (5640 + 189) > 63 * 16 * 11 and 2 * 5640 > 63 * 16 * 11, "l >= 9")
    r = 192 * min(D_MAX + 1, B_MAX + 1)
    n = ceil_log2(64 * r)
    outside = n * (2 * 512 + 7) * (RANGE * 4000 * r * (512 + 1))
    check(r > 18000 and outside > 2 ** 76, "outside the box")

    print("PASS 13 rows: side conditions, least exponents, best for "
          f"d <= {D_MAX}, b <= {B_MAX}; n = 0 floor 75")


if __name__ == "__main__":
    main()
