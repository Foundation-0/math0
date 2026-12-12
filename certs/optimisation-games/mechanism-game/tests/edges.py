"""Malformed records, valid extreme inputs and an exact arithmetic oracle."""

from fractions import Fraction
from operator import add, sub, mul, truediv

MAX = (1 << 127) - 1


def capped_line():
    # Unused actions can carry arbitrary payoffs. Fill them with coprime
    # fractions of two successive widths to meet the byte limit exactly.
    pay = ["0" if i == 0 or j == 0 else
           f"{10**(31 + (31*(i-1)+j > 86))}/{10**32 + 1}"
           for i in range(32) for j in range(32)]
    pure = ["1"] + ["0"] * 31
    data = " ".join(["minimax cap 32 32", *pay, *pure, *pure, "0"]) + "\n"
    if len(data) != 65536:
        raise ValueError("wrong byte limit")
    return data.encode("ascii")


def boundary():
    yield capped_line()
    for value in (MAX, -MAX, Fraction(1, MAX), Fraction(-MAX, MAX - 1)):
        yield f"minimax boundary 1 1 {value} 1 1 {value}\n".encode()
    yield ("minimax " + "n" * 63 + " 1 1 0 1 1 0\n").encode()
    yield ("minimax full 32 32" + " 0" * 1024 + " 1/32" * 64 + " 0\n").encode()
    # Exercise every possible final block length in the SHA-256 implementation.
    for size in range(1, 64):
        yield ("minimax " + "b" * size + " 1 1 0 1 1 0\n").encode()
    yield ("minimax " + "b" * 62 + " 1 1 10 1 1 10\n").encode()


def cases(lines):
    yield "one-byte-over", capped_line().replace(b"cap", b"caps")
    for name, value in (("wide-numerator", MAX + 1), ("wide-negative", -MAX - 1),
                        ("wide-denominator", f"1/{MAX + 1}")):
        yield name, f"minimax wide 1 1 {value} 1 1 {value}"
    sample = lines["matching-pennies"]
    template = "minimax bad 1 1 {} 1 1 0"
    for name, value in (
        ("zero-denominator", "0/0"), ("unit-denominator", "0/1"),
        ("nonreduced", "0/2"), ("negative-zero", "-0"),
        ("leading-plus", "+0"), ("leading-zero", "00"),
        ("negative-denominator", "0/-1"), ("missing-numerator", "/3"),
        ("missing-denominator", "0/"), ("trailing-slash", "0/3/"),
        ("exponential", "0e0"), ("non-ascii", "０"),
        ("null", "0\0"), ("tab", "0\t"), ("token-long", "9" * 512),
    ):
        yield name, template.format(value)
    for name, value in (
        ("unknown-kind", sample.replace("minimax", "unknown")),
        ("name-first-digit", sample.replace("matching-pennies", "2a")),
        ("name-long", sample.replace("matching-pennies", "b" * 64)),
        ("extra-word", sample + " 0"), ("truncated", sample.rsplit(" ", 1)[0]),
        ("leading-space", " " + sample), ("trailing-space", sample + " "),
        ("blank", ""), ("two-spaces", sample.replace(" ", "  ", 1)),
        ("crlf", sample + "\r"), ("duplicate", sample + "\n" + sample),
        ("unordered", sample + "\n" + lines["airport"]),
        ("empty", b""), ("no-lf", sample.encode()), ("bad-ascii", b"\xff\n"),
        ("line-long", "x" * 65536),
        ("dimension-high", sample.replace(" 2 2 ", " 33 2 ")),
        ("dimension-low", sample.replace(" 2 2 ", " 0 2 ")),
        ("fraction-dimension", sample.replace(" 2 2 ", " 3/2 2 ")),
        ("unreduced-half", sample.replace("1/2", "2/4", 1)),
        ("padded-denominator", sample.replace("1/2", "1/02", 1)),
    ):
        yield name, value


def mutations():
    yield "python/verify.py", "len(raw) <= LINE", "len(raw) <= LINE + 1"
    yield "python/common.py", "abs(n) <= LIMIT", "abs(n) <= LIMIT + 1"
    for op in ("sum", "product"):
        yield "c/checked.h", f'r >= -bound, "{op} overflow"', f'r > -bound, "{op} overflow"'

    yield "python/common.py", "str(value) == token", "value == Fraction(token)"
    yield "python/verify.py", "name > previous", "name >= previous"
    yield "python/common.py", "self.pos == len(self.fields)", "self.pos <= len(self.fields)"
    yield "c/reader.h", "gcd128(n,d) == 1", "gcd128(n,d) >= 1"
    yield "c/verify.c", "strcmp(name, previous) > 0", "strcmp(name, previous) >= 0"
    yield "c/reader.h", "!neg || n != 0", "!neg || n >= 0"


def operations():
    def compare(a, b):
        return (a > b) - (a < b)

    # Deterministic signed values, enough headroom for all cross products.
    state = 17

    def draw():
        nonlocal state
        state = (6364136223846793005 * state + 1442695040888963407) % (1 << 64)
        return state >> 4

    for _ in range(1024):
        a = Fraction(draw() - (1 << 59), 1 + draw())
        b = Fraction(draw() - (1 << 59), 1 + draw())
        for op, fn in (("cmp", compare), ("add", add), ("sub", sub),
                       ("mul", mul), ("div", truediv)):
            yield f"{op} {a} {b} {fn(a, b)}"
    x, y = Fraction(MAX, MAX - 1), Fraction(MAX - 1, MAX - 2)
    for a in (0, x, -x, y, -y, MAX, -MAX):
        for b in (0, x, -x, y, -y, MAX, -MAX):
            yield f"cmp {a} {b} {compare(a, b)}"
    yield f"mul {x} {1 / x} 1"
    yield f"div {x} {-x} -1"
    yield f"sub {-x} {-x} 0"
    yield f"add 1/{MAX} -1/{MAX} 0"
    yield f"sub 0 {MAX} {-MAX}"
    yield f"mul 0 1/{MAX} 0"


def rejected_operations():
    yield f"add {MAX} 1 0", "sum overflow"
    yield f"sub {-MAX} 1 0", "sum overflow"
    yield f"add {MAX}/2 {MAX}/2 0", "sum overflow"
    yield f"mul {MAX} 2 0", "product overflow"
    yield f"mul {-1 << 126} 2 0", "product overflow"
    yield f"div 1/{MAX} 2 0", "product overflow"
    yield f"add 1/{MAX} 1/2 0", "sum overflow"
    yield f"mul 1/{MAX} 1/2 0", "product overflow"
    yield f"add 1/{MAX} -1/2 0", "product overflow"
    yield "div 0 0 0", "division by zero"
