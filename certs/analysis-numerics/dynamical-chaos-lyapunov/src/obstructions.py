"""Failure witnesses. The floating-point oracle uses integer arithmetic throughout."""

from fractions import Fraction

KINDS = frozenset(("collapse", "reorder", "nonminimal"))
STEPS = 10_002
SEEDS = ((249997, 500000), (1, 7))


def rounded(value, width):
    """Return (exact rounded value, positive IEEE interchange bits) for 0 <= x <= 4."""
    if (type(width) is not int or width not in (32, 64)
            or type(value) not in (int, Fraction) or not 0 <= value <= 4):
        raise ValueError("unsupported rounding domain")
    mantissa, bias = (23, 127) if width == 32 else (52, 1023)
    a, b = value.numerator, value.denominator
    if a == 0:
        return Fraction(0), 0
    exponent = a.bit_length() - b.bit_length()
    if (a << max(0, -exponent)) < (b << max(0, exponent)):
        exponent -= 1
    # Keep one fixed quantum for subnormals. Rounding may carry into a new binade.
    exponent = max(1 - bias, exponent)
    scale = 1 << (mantissa - exponent)
    units, remainder = divmod(a * scale, b)
    if 2 * remainder > b or (2 * remainder == b and units % 2):
        units += 1
    bits = ((exponent + bias - 1) << mantissa) + units
    return Fraction(units, scale), bits


def collapse(p):
    """Check the rational cycle and the first zero of its nearest binary64 seed."""
    if p not in (1, 2, 4):
        raise ValueError("expected a point of the seventh-denominator cycle")
    exact = Fraction(p, 7)
    initial = rounded(exact, 64)[0]
    approx = initial
    cycle = (exact, 2 * exact % 1, 4 * exact % 1)
    first_zero = None
    for step in range(1, STEPS + 1):
        exact = 2 * exact % 1
        if exact != cycle[step % 3]:
            raise ValueError("lost exact period three")
        # Scaling a dyadic by two and subtracting one when needed are exact.
        if approx:
            approx = 2 * approx % 1
            if not approx:
                first_zero = step
    denominator = initial.denominator
    if first_zero is None or denominator != 1 << first_zero:
        raise ValueError("unexpected binary64 termination")
    return ("collapse", p, 7, initial.numerator, denominator, first_zero, STEPS)


def divergence(width, p, q):
    """Round every elementary operation separately, recording the first gap >= 1/4."""
    if (p, q) not in SEEDS:
        raise ValueError("unknown divergence seed")
    seed = Fraction(p, q)
    if 4 * seed * (1 - seed) != 4 * seed - 4 * seed * seed:
        raise ValueError("rational logistic identity failed")
    x = y = rounded(seed, width)[0]
    first = None
    for step in range(1, 81):
        a = rounded(4 * x, width)[0]
        b = rounded(1 - x, width)[0]
        c = rounded(4 * y, width)[0]
        d = rounded(c * y, width)[0]
        x, xb = rounded(a * b, width)
        y, yb = rounded(c - d, width)
        if first is None and x != y:
            first = step
        if abs(x - y) >= Fraction(1, 4):
            return ("reorder", width, p, q, first, step, xb, yb)
    raise ValueError("no divergence witness in search window")


def check_nonminimal(p, q, claim, period):
    """A closed trajectory can have a strict divisor as its first return."""
    if not (0 < p < q <= 65535 and 1 <= period < claim <= 64 and claim % period == 0):
        raise ValueError("invalid divisor witness")
    x = start = Fraction(p, q)
    if start.denominator != q:
        raise ValueError("noncanonical fraction")
    for i in range(1, claim + 1):
        x = 2 * x % 1
        if (x == start) != (i % period == 0):
            raise ValueError("wrong return times")


def records():
    for p in (1, 2, 4):
        yield collapse(p)
    for p, q in SEEDS:
        for width in (32, 64):
            yield divergence(width, p, q)
    yield ("nonminimal", 1, 7, 6, 3)
    yield ("nonminimal", 1, 5, 8, 4)


def verify(row):
    if (type(row) is not tuple or not row or type(row[0]) is not str
            or any(type(v) is not int for v in row[1:])):
        raise ValueError("expected integer fields")
    kind, *values = row
    if kind == "collapse" and len(values) == 6 and row == collapse(values[0]):
        return
    if kind == "reorder" and len(values) == 7 and row == divergence(*values[:3]):
        return
    if kind == "nonminimal" and len(values) == 4:
        check_nonminimal(*values)
        return
    raise ValueError("invalid obstruction")
