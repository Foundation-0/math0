"""Bounded canonical JSON Lines, complete case inventory and native transport."""

import json
import sys
from collections import Counter
from fractions import Fraction
from math import lcm
from pathlib import Path

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from src import drift, quadrature
from src.families import (FAMILIES, ORDER, family_record, obstruction, require,
                          verify_family, verify_obstruction)
from src.identities import cd_record, sturm_record, verify_cd, verify_sturm

DATA = Path(__file__).resolve().parents[1] / "data" / "certificates.jsonl"
MAX_LINE = 32768
_CHECKS = {
    "family": (verify_family, "order parameters recurrence polynomials norms gram "
               "diagonal subdiagonal moments pivots minors"),
    "cd": (verify_cd, "family n scale kernel diagonal"),
    "sturm": (verify_sturm, "family n intervals"),
    "obstruction": (verify_obstruction, "atoms moments pivots det polynomial norm"),
    "quadrature": (quadrature.verify, "rule n node_poly numerator moments witness "
                   "integral error points"),
    "drift": (drift.verify, "bits degree projection condition_lower_bound "
              "gram_cross gram_norm fitted_leading fitted_endpoint exact_endpoint"),
}


def inventory():
    """Define required identities independently of the certificate generator."""
    for key in FAMILIES:
        yield key, ("family",)
        for n in range(ORDER):
            yield f"cd-{key}-{n}", ("cd", key, n)
            if n:
                yield f"sturm-{key}-{n}", ("sturm", key, n)
    yield "signed", ("obstruction",)
    for rule in quadrature.RULES:
        for n in quadrature.ORDERS:
            yield f"{rule}-{n}", ("quadrature", rule, n)
    for bits, degree in drift.CASES:
        yield f"drift-{bits}-{degree}", ("drift", bits, degree)


CASES = dict(inventory())


def records():
    for key in FAMILIES:
        yield family_record(key)
        for n in range(ORDER):
            yield cd_record(key, n)
            if n:
                yield sturm_record(key, n)
    yield obstruction()
    yield from quadrature.records()
    yield from drift.records()


def verify(record):
    """Reject unknown, ill-typed, structurally inconsistent or false claims."""
    require(type(record) is dict, "expected object")
    key = record.get("id")
    require(type(key) is str and key in CASES, "unknown id")
    kind, *labels = CASES[key]
    check, fields = _CHECKS[kind]
    require(record.get("kind") == kind and set(record) == {"kind", "id", *fields.split()},
            "record fields")
    if labels:
        names = {"quadrature": ("rule", "n"), "drift": ("bits", "degree")}.get(
            kind, ("family", "n"))
        for name, expected in zip(names, labels, strict=True):
            require(type(record[name]) is type(expected) and record[name] == expected,
                    "case parameters")
    if kind == "family":
        require(type(record["order"]) is int, "order type")
    try:
        check(record)
    except (ArithmeticError, TypeError, KeyError, IndexError) as exc:
        raise ValueError("invalid record shape or arithmetic") from exc


def encode(record):
    return (json.dumps(record, sort_keys=True, separators=(",", ":"), allow_nan=False)
            + "\n").encode("ascii")


def _forbidden(_):
    raise ValueError("expected integer or rational string")


def decode(line):
    """Canonical bytes also rule out duplicate keys and noncanonical integers."""
    require(0 < len(line) <= MAX_LINE, "line size")
    try:
        record = json.loads(line.decode("ascii"), parse_float=_forbidden,
                            parse_constant=_forbidden)
        require(encode(record) == line, "noncanonical JSON")
    except RecursionError as exc:
        raise ValueError("excess nesting") from exc
    verify(record)
    return record


def read(stream):
    for number, expected in enumerate(CASES, start=1):
        try:
            record = decode(stream.readline(MAX_LINE+1))
            require(record["id"] == expected, "missing or out-of-order id")
        except ValueError as exc:
            raise ValueError(f"line {number}, expected {expected} ({exc})") from exc
        yield record
    require(not stream.read(1), "extra data")


def check_file(path=DATA):
    with Path(path).open("rb") as stream:
        return Counter(record["kind"] for record in read(stream))


def gram_input(families):
    """Clear one common denominator per vector for the C integer verifier."""
    def line(values):
        q = list(map(Fraction, values))
        denominator = lcm(*(v.denominator for v in q))
        return " ".join(str(v) for v in [denominator, *(int(x*denominator) for x in q)])

    lines = []
    for record in families:
        lines.extend(line(v) for v in [record["moments"], record["norms"],
                                      *record["polynomials"]])
    return ("\n".join(lines) + "\n").encode("ascii")
