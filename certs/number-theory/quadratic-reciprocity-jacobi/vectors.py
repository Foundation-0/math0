"""Independent exact reference for signed symbols and unsigned native powers."""

from math import gcd

from pseudoprimes import drift_rows, witness_rows
from records import fields
from symbols import jacobi

LIMIT = 1 << 64
HALF = LIMIT >> 1


def _vector(a, base, n, other):
    if not (-HALF <= a < HALF and 0 <= base < LIMIT and 0 <= other < LIMIT
            and 3 <= n < LIMIT and n % 2):
        raise ValueError("out of native range")
    # Compute each strong-test exponent afresh, independently of the C chain.
    odd = n - 1
    while odd % 2 == 0:
        odd //= 2
    strong = pow(base, odd, n) == 1
    while odd < n - 1 and not strong:
        strong = pow(base, odd, n) == n - 1
        odd *= 2
    euler = pow(base, n // 2, n)
    if strong and (gcd(base, n) != 1 or euler != jacobi(base, n) % n):
        raise ValueError("strong pass without Euler-Jacobi pass")
    j = jacobi(a, n)
    flip = -1 if a % 4 == n % 4 == 3 else 1
    if a % 2 and j and j * jacobi(n, abs(a)) != flip:
        raise ValueError("incorrect interchange sign")
    return dict(a=a, base=base, euler=euler, flip=flip,
                j=j, mul=base * other % n, n=n, other=other,
                strong=int(strong))


def _words():
    # Fixed SplitMix64 stream, independent of the interpreter's random library.
    x = 0
    while True:
        x = (x + 0x9E3779B97F4A7C15) % LIMIT
        z = ((x ^ (x >> 30)) * 0xBF58476D1CE4E5B9) % LIMIT
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) % LIMIT
        yield z ^ (z >> 31)


def native_rows():
    for row in witness_rows():
        a, n = row["a"], row["n"]
        yield _vector(a, a % n, n, a % n)
    for row in drift_rows():
        yield _vector(row["a"], row["a"], row["n"], row["b"])
    for n in range(3, 44, 2):
        for a in range(3, 44, 2):
            yield _vector(a, a, n, a + 1)
    for n in (3, 5, 7, 9, 15, 17, 25, 341, 561, 1729, 2047, 65537,
              2**32 - 1, 2**32 + 1, HALF - 1, HALF + 1, LIMIT - 59, LIMIT - 1):
        for a in (-HALF, -HALF + 1, -9, -2, -1, 0, 1, 2, 3, 7, 9, HALF - 1):
            yield _vector(a, a % LIMIT, n, LIMIT - 1)
    for k in range(2, 64):
        for delta in (-1, 1):
            n = 2**k + delta
            for b in (n - 1, n, n + 1, LIMIT - 1):
                yield _vector(b % HALF - HALF, b, n, b)
    words = _words()
    for _ in range(8193):
        a, b, c, d = (next(words) for _ in range(4))
        yield _vector(a - HALF, b, max(3, c | 1), d)


def check_native(row):
    if row != _vector(*fields(row, "a", "base", "n", "other")):
        raise ValueError("bad native vector")
