"""Mertens and Liouville checkpoints and a von Sterneck counterexample."""

from array import array
from copy import deepcopy
from functools import cache
from itertools import accumulate
from math import isqrt
from pathlib import Path

LAST = 906_150_257
WITNESS = 7_725_038_629
ZEROS = (2, 4, 6, 10, 16, 26, 40, 96, 586, LAST - 1)


def generate():
    """Read the exhaustive scan and its extension to one large argument."""
    path = Path(__file__).resolve().parent.joinpath("build", "prefix.txt")
    rows = [list(map(int, line.split())) for line in path.read_text("ascii").splitlines()]
    x, m = rows.pop()
    return {
        "checkpoints": rows,
        "polya_first_positive_after_one": rows[-1][0],
        "mertens_strict_prefix_count": rows[-1][0] - 1,
        "von_sterneck": {"n": x, "M": m, "four_M_squared_minus_n": 4 * m * m - x},
    }


def _mobius(limit):
    """Return μ(0)..μ(limit), with the extra zero for prefix indexing."""
    prime = bytearray([1]) * (limit + 1)
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            prime[p * p::p] = bytes(limit // p - p + 1)

    # Encode μ as 1 + μ, so sign changes interchange 0 and 2.
    codes = bytearray([2]) * (limit + 1)
    codes[0] = 1
    flip = bytes.maketrans(bytes([0, 2]), bytes([2, 0]))
    p = prime.find(1, 2)
    while p != -1:
        codes[p::p] = codes[p::p].translate(flip)
        if p * p <= limit:
            codes[p * p::p * p] = bytes([1]) * (limit // (p * p))
        p = prime.find(1, p + 1)
    return array("b", (code - 1 for code in codes))


@cache
def _independent_values():
    """Compute immutable reference values once per verification process."""
    mu = _mobius(2_000_000)
    prefix = array("i", accumulate(mu))
    size = len(prefix)

    @cache
    def large(n):
        # Split the pairs i*j <= n at the diagonal, subtracting the overlap.
        r = isqrt(n)
        total = 1 + r * prefix[r] - n
        for i in range(2, r + 1):
            q = n // i
            total -= (prefix[q] if q < size else large(q)) + mu[i] * q
        return total

    def mertens(n):
        return prefix[n] if n < size else large(n)

    def liouville(n):
        # lambda = mu convolved with the indicator of the squares.
        return sum(mertens(n // (d * d)) for d in range(1, isqrt(n) + 1))

    points = sorted({10**k for k in range(9)} | set(ZEROS) | {LAST})
    return tuple((n, mertens(n), liouville(n)) for n in points), mertens(WITNESS)


def verify(data):
    rows, m = _independent_values()
    if tuple(x for x, _, l in rows if l == 0) != ZEROS or rows[-1][2] != 1:
        raise ValueError("Pólya boundary failed")
    if any(a * a >= x for x, a, _ in rows if x > 1):
        raise ValueError("Mertens inequality failed at a checkpoint")
    if not (WITNESS > 200 and m * m < WITNESS < 4 * m * m):
        raise ValueError("von Sterneck obstruction failed")
    expected = {
        "checkpoints": [list(row) for row in rows],
        "polya_first_positive_after_one": LAST,
        "mertens_strict_prefix_count": LAST - 1,
        "von_sterneck": {
            "n": WITNESS, "M": m, "four_M_squared_minus_n": (2 * m)**2 - WITNESS
        },
    }
    if data != expected:
        raise ValueError("summatory certificate mismatch")


def mutations(data):
    for name, index, field in (
        ("missing square factor", 2, 1),
        ("false Liouville zero", -2, 2),
        ("lost Pólya violation", -1, 2),
    ):
        bad = deepcopy(data)
        bad["checkpoints"][index][field] -= 1
        yield name, bad
    bad = deepcopy(data)
    bad["checkpoints"].pop(5)
    yield "omitted checkpoint", bad
    bad = deepcopy(data)
    bad["polya_first_positive_after_one"] += 1
    yield "late Pólya reversal", bad
    bad = deepcopy(data)
    bad["mertens_strict_prefix_count"] += 1
    yield "spurious Mertens coverage", bad
    for field in ("M", "n", "four_M_squared_minus_n"):
        bad = deepcopy(data)
        bad["von_sterneck"][field] -= 1
        yield "altered von Sterneck " + field, bad
