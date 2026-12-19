"""Replay the two recurrences using exact dyadic rounding after each operation."""

from fractions import Fraction as Q


def _rn(x):
    """Round to nearest, ties to even. This experiment uses normal values only."""
    if not x:
        return Q(0)
    exp = x.numerator.bit_length() - x.denominator.bit_length()
    if abs(x) < Q(2)**exp:
        exp -= 1
    if not -1022 <= exp <= 1023:
        raise ValueError("outside binary64 normal range")
    step = Q(2)**(exp - 52)
    return step * round(x / step)


def _decode(text):
    # Parse the dyadic value of a hexadecimal significand without using floats.
    digits, exponent = text.split("p")
    whole, tail = digits.split(".")
    return int(whole + tail, 16) * Q(2)**(int(exponent) - 4*len(tail))


def verify(rows):
    if [r["n"] for r in rows] != list(range(26)):
        raise ValueError("incomplete recurrence history")
    lo = [Q(r["lo"]) for r in rows]
    hi = [Q(r["hi"]) for r in rows]
    f = [_rn(lo[0]), _rn(lo[1])]
    if f != [_rn(hi[0]), _rn(hi[1])]:
        raise ValueError("ambiguous seeds")

    # J0*f1 - J1*f0 is the determinant of the true and rounded seeds.
    # Bounding it strictly away from zero detects a second-solution component.
    if not (Q(-4, 10**17) < lo[0]*f[1] - hi[1]*f[0]
            <= hi[0]*f[1] - lo[1]*f[0] < Q(-3, 10**17)):
        raise ValueError("lost second-solution witness")
    exact = f.copy()
    for n in range(1, 25):
        f.append(_rn(_rn(2*n*f[-1]) - f[-2]))
        exact.append(2*n*exact[-1] - exact[-2])
    if not exact[-1] < -(10**47) * hi[-1]:
        raise ValueError("no seed-only amplification")

    b = [Q(0)] * 52
    b[50] = Q(1)
    for n in range(50, 0, -1):
        b[n-1] = _rn(_rn(2*n*b[n]) - b[n+1])
    scale = b[0]
    for value in b[2::2]:
        scale = _rn(scale + _rn(2*value))
    for n, row in enumerate(rows):
        if _decode(row["forward"]) != f[n] or _decode(row["miller"]) != _rn(b[n] / scale):
            raise ValueError(f"binary64 replay mismatch at order {n}")


def mutations(rows):
    # A 1-ulp perturbation can pass a relative tolerance check.
    for key in ("forward", "miller"):
        changed = rows.copy()
        significand, power = rows[9][key].split("p")
        last = int(significand[-1], 16) ^ 1
        changed[9] = dict(rows[9], **{key: f"{significand[:-1]}{last:x}p{power}"})
        try:
            verify(changed)
        except ValueError:
            continue
        raise ValueError(f"undetected {key} rounding fault")
    return 2
