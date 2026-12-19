"""Cross-check the production C rational operations against unbounded Fraction."""

from fractions import Fraction as F
from itertools import product
from random import Random
import subprocess
import sys


M = (1 << 127) - 1


def comparisons(a, b):
    yield f"cmp {a} {b}", (a > b) - (a < b)
    yield f"eq {a} {b}", int(a == b)


def successes():
    # Adjacent Fibonacci ratios have long common continued fraction prefixes.
    u, v = 1, 1
    while u + v <= M:
        u, v = v, u + v
    positive = [F(1, M), F(1, 2), F(u, v), F(v-u, u), F(M-1, M),
                F(1), F(M, M-1), F(M)]
    edge = [F(0)] + positive + [-x for x in positive]
    for a in edge:
        yield f"parse {a}", a
    for a, b in product(edge, repeat=2):
        yield from comparisons(a, b)
    yield "size 2147483647", 2147483647
    yield "size 0", 0
    yield f"add {M-1} 1", M
    yield f"sub {1-M} 1", -M
    yield f"add {M} {-M}", 0
    yield f"sub 0 {M}", -M
    yield f"add 1/{M} {M-1}/{M}", 1
    # The unreduced common denominator 6g does not fit in a signed word.
    g = (1 << 125) - 1
    yield f"add 1/{2*g} {F((g-3)//2, 3*g)}", F(1, 6)
    for sign in (-1, 1):
        yield f"mul {M} {sign}", M * sign
        yield f"div {M} {sign}", M * sign
        yield f"mul {sign*M}/{M-1} {M-1}/{M}", sign
        yield f"div {M}/{M-1} {sign*M}/{M-1}", sign
        yield f"div 0 {sign}/{M}", 0
        yield f"mul 0 {sign*M}/{M-1}", 0

    rng = Random(6423)
    for _ in range(512):
        # Full-width operands for comparisons. Narrower ones ensure even
        # unreduced sums of two products fit the checked intermediate range.
        a = F(rng.randrange(-M, M+1), rng.randrange(1, M+1))
        b = F(rng.randrange(-M, M+1), rng.randrange(1, M+1))
        yield from comparisons(a, b)
        limit = (1 << 63) - 1
        a = F(rng.randrange(-limit, limit+1), rng.randrange(1, limit+1))
        b = F(rng.choice((-1, 1)) * rng.randrange(1, limit+1), rng.randrange(1, limit+1))
        yield f"add {a} {b}", a + b
        yield f"sub {a} {b}", a - b
        yield f"mul {a} {b}", a * b
        yield f"div {a} {b}", a / b


def rejections():
    # In addition to machine overflow, exact -2**127 must be rejected.
    for op in (f"add {M} 1", f"add {-M} -1", f"add {-M} -2", f"sub {-M} 1"):
        yield op, "addition overflow"
    for op in (f"mul {M} 2", f"mul {-M} 2", f"mul {-1 << 126} 2",
               f"mul 1/{M} 1/2", f"add -1/{M} 1/2", f"div {M} -1/2",
               f"div 1/{M} 2"):
        yield op, "multiplication overflow"
    for op in ("div 0 0", "div -1/3 0"):
        yield op, "division by zero"
    for token in (str(M+1), str(-M-1), f"1/{M+1}", "9" * 80):
        yield f"parse {token}", "decimal overflow"
    for token in ("1/0", "1/1", "2/4", "0/3"):
        yield f"parse {token}", "noncanonical fraction"
    for token in ("+1", "-", "1/", "1/-2"):
        yield f"parse {token}", "missing decimal"
    for token in ("00", "-01", "1/02"):
        yield f"parse {token}", "leading zero"
    yield "parse -0", "negative zero"
    yield "parse 1/2/3", "invalid rational"
    yield "size 2147483648", "number outside range"
    yield "size 1/2", "number outside range"


def check(driver):
    items = list(successes())
    payload = "".join(f"{op}\n" for op, _ in items).encode("ascii")
    result = subprocess.run([driver], input=payload, capture_output=True, timeout=10)
    if result.returncode or result.stderr:
        raise ValueError(f"{driver} exit {result.returncode} {result.stderr!r}")
    for (op, expected), line in zip(items, result.stdout.splitlines(keepends=True), strict=True):
        if line != f"{expected}\n".encode("ascii"):
            raise ValueError(f"{driver} {op} expected {expected}, got {line!r}")
    invalid = list(rejections())
    for op, reason in invalid:
        result = subprocess.run([driver], input=f"{op}\n".encode("ascii"),
                                capture_output=True, timeout=10)
        diagnostic = f"rejected - arithmetic - {reason}\n".encode("ascii")
        if result.returncode != 1 or result.stdout or result.stderr != diagnostic:
            raise ValueError(f"{driver} {op} unexpected result {result}")
    print(f"{driver} arithmetic passed values={len(items)} rejections={len(invalid)}")


if __name__ == "__main__":
    if len(sys.argv) < 2:
        raise ValueError("usage: exact.py C-driver [other-C-driver ...]")
    for binary in sys.argv[1:]:
        check(binary)
