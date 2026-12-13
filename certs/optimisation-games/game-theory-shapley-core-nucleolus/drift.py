"""Binary32 core decisions with one erroneous excess, at mask 3.

Round each input, add in increasing player order starting from zero, then
subtract. The grand coalition checks efficiency in the same arithmetic.
All nonzero operands and results here are normal binary32 magnitudes.
"""

from copy import deepcopy
from fractions import Fraction as Q
from struct import pack, unpack


_SCALE = 1 << 25
_CASES = (
    ("false_accept", (33554435, 33554438, 16777221), 1, -8),
    ("false_reject", (33554433, 33554437, 16777227), -1, 8),
    ("tight_nucleolus", (33554433, 33554437, 16777227), 0, 8),
)


def _packed(z):
    # Prove the intermediate conversion introduces no double rounding.
    if Q(float(z)) != z:
        raise ValueError("inexact binary64 intermediate")
    return Q(unpack(">f", pack(">f", float(z)))[0])


def _rounded(z):
    """Round exactly at the normal binade spacing, ties to even."""
    if z == 0:
        return Q(0)
    magnitude = abs(z)
    exponent = magnitude.numerator.bit_length() - magnitude.denominator.bit_length()
    if magnitude < Q(2) ** exponent:
        exponent -= 1
    if not -126 <= exponent <= 126:
        raise ValueError("outside normal witness range")
    unit = Q(2) ** (exponent - 23)
    result = round(z / unit) * unit
    if result != _packed(z):
        raise ValueError("binary32 rounding discrepancy")
    return result


def generate():
    records = []
    for kind, amounts, delta, _ in _CASES:
        a, b, c = amounts
        v = [Q(t, _SCALE) for t in (0, a, b, a + b + delta, c, a + c, b + c, a + b + c)]
        x = [Q(t, _SCALE) for t in amounts]
        e = [Q(0)] * 8
        e[3] = Q(delta, _SCALE)
        observed = []
        for s, worth in enumerate(v):
            paid = Q(0)
            for i, share in enumerate(x):
                if s & (1 << i):
                    paid = _packed(paid + _packed(share))
            observed.append(_packed(_packed(worth) - paid))
        records.append({
            "kind": kind, "v": list(map(str, v)), "x": list(map(str, x)),
            "exact_excess": list(map(str, e)), "binary32_excess": list(map(str, observed)),
            "core": delta <= 0, "core32": observed[-1] == 0 and max(observed) <= 0,
        })
    return records


def verify(records):
    if type(records) is not list or len(records) != len(_CASES):
        raise ValueError("wrong binary32 witness count")
    for record, (kind, amounts, delta, drift) in zip(records, _CASES):
        if type(record) is not dict or record.keys() != {
            "kind", "v", "x", "exact_excess", "binary32_excess", "core", "core32"
        } or record["kind"] != kind:
            raise ValueError("unexpected binary32 record")
        x = [Q(t, _SCALE) for t in amounts]
        v = [sum((x[i] for i in range(3) if s >> i & 1), Q(0)) for s in range(8)]
        v[3] += Q(delta, _SCALE)
        if record["v"] != list(map(str, v)) or record["x"] != list(map(str, x)):
            raise ValueError("incorrect binary32 inputs")
        for quantize, field, flag, target in (
            (Q, "exact_excess", "core", delta),
            (_rounded, "binary32_excess", "core32", drift),
        ):
            sums = [Q(0)] * 8
            for bit, share in zip((1, 2, 4), x):
                for s in range(bit, 2 * bit):
                    sums[s] = quantize(sums[s - bit] + quantize(share))
            excess = [quantize(quantize(w) - t) for w, t in zip(v, sums)]
            if excess != [Q(target if s == 3 else 0, _SCALE) for s in range(8)]:
                raise ValueError("wrong sign, magnitude or coalition")
            member = excess[7] == 0 and all(e <= 0 for e in excess[1:7])
            if record[field] != list(map(str, excess)) or record[flag] is not member:
                raise ValueError("invalid excess or core certificate")
        if record["core"] == record["core32"]:
            raise ValueError("missing core decision reversal")
        if kind == "tight_nucleolus":
            # Every proper excess is zero. The sole upper set has uniform
            # positive weights. Efficiency and singleton bounds force x.
            tight = [s for s in range(1, 7) if record["exact_excess"][s] == "0"]
            for bit in (1, 2, 4):
                if sum(Q(1, 3) for s in tight if s & bit) != 1:
                    raise ValueError("unbalanced additive game")


def test_mutations(records):
    verify(records)
    count = 0
    for i, record in enumerate(records):
        for field, value in record.items():
            bad = deepcopy(records)
            if type(value) is list:
                j = 0 if field == "x" else 3
                bad[i][field][j] = str(Q(value[j]) + Q(1, _SCALE))
            else:
                bad[i][field] = not value if type(value) is bool else "changed"
            try:
                verify(bad)
            except ValueError:
                count += 1
            else:
                raise ValueError("accepted corrupted binary32 record")
    return count
