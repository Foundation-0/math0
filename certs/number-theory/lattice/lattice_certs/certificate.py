"""A bounded, canonical witness format and a fail-closed verifier."""

import json
import re
from fractions import Fraction
from math import lcm

from . import harmonics, modular
from .gap import certify_gap

LENGTHS = (12, 24, 5) + (6,) * 5 + (14, 22)
MAX_BYTES = 2048
INTEGER = re.compile(rb"(?:0|-?[1-9][0-9]{0,9})")


def encode(rows):
    return "".join(" ".join(map(str, row)) + "\n" for row in rows).encode("ascii")


def make_witness():
    rows = [[(0xae3 << i) | (1 << 23) for i in range(12)],
            [4, 4] + [0] * 22, [3, 4, 4, 1, 1]]
    rows.extend(modular.construct().values())
    for d in (8, 24):
        rows.append([a for c in harmonics.construct(d) for a in c.as_integer_ratio()])
    return encode(rows)


def decode(raw):
    if type(raw) is not bytes or len(raw) > MAX_BYTES or not raw.endswith(b"\n"):
        raise ValueError("invalid certificate envelope")
    lines = raw[:-1].split(b"\n")
    if len(lines) != len(LENGTHS):
        raise ValueError("wrong number of rows")
    rows = []
    for length, line in zip(LENGTHS, lines, strict=True):
        parts = line.split(b" ")
        if len(parts) != length or any(not INTEGER.fullmatch(s) for s in parts):
            raise ValueError("invalid integer or row length")
        rows.append(list(map(int, parts)))
    return rows


def verify(raw):
    from .lattices import certify_lattices

    rows = decode(raw)
    series = modular.verify_series(dict(zip(modular.SERIES, rows[3:8], strict=True)))
    lp = {}
    for d, row in zip((8, 24), rows[-2:], strict=True):
        if max(map(abs, row)) > 10**7 or lcm(*row[1::2]) > 10**8:
            raise ValueError("coefficient encoding outside arithmetic limits")
        lp[d] = harmonics.verify_polynomial(d, list(zip(row[::2], row[1::2], strict=True)))

    data, e8, leech = certify_lattices(rows[0] + rows[1] + rows[2])
    for key, counts, d in (("E8", e8, 8), ("Leech", leech, 24)):
        if list(counts) != series[key]:
            raise ValueError(f"direct {key} count disagrees with modular series")
        if lp[d]["bound"] != data[key]["kissing"]:
            raise ValueError("shell does not attain upper bound")
        if set(map(Fraction, lp[d]["factors"])) != set(map(Fraction, data[key]["angles"])):
            raise ValueError("shell angle and root sets disagree")
        data[key]["mod_two_gauss_sum"] = modular.gauss_sum(data[key]["gram"])
    return {"lattices": data, "series": series, "sharp": lp, "dimension_4": certify_gap()}


def summary(report):
    """Compact common output for independent implementations."""
    data = report["lattices"]
    return json.dumps({
        "bounds": [report["sharp"][d]["bound"] for d in (8, 24)],
        "kissing": [data[key]["kissing"] for key in ("A2", "D4", "E8", "Leech")],
        "series": report["series"],
    }, sort_keys=True, separators=(",", ":"))
