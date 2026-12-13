"""Canonical line protocol and catalogue verification."""

import re

from . import ideal, vinberg
from .census import (canonical, census, check_words, classification, diagram,
                     edges, signature, triangle)
from .field import Field

_LINE = re.compile(rb"[SGTVFQ](?: (?:0|-?[1-9][0-9]{0,18})){1,192}\n")
_FIELDS = {d: Field(d) for d in (2, 3, 5)}


def parse(line):
    if type(line) is not bytes or len(line) > 4096 or not _LINE.fullmatch(line):
        raise ValueError("expected canonical ASCII record ending in LF")
    args = tuple(map(int, line[2:].split()))
    if any(x < -(1 << 63) or x >= 1 << 63 for x in args):
        raise ValueError("integer out of range")
    return chr(line[0]), args


def encode(tag, args):
    return (tag + " " + " ".join(map(str, args)) + "\n").encode("ascii")


def check(tag, args):
    """Validate a record. Return an identity for checking catalogue coverage."""
    if (type(tag) is not str or type(args) is not tuple or not 1 <= len(args) <= 192
            or any(type(x) is not int or not -(1 << 63) <= x < (1 << 63) for x in args)):
        raise ValueError("invalid payload")
    if tag == "V":
        vinberg.verify(args)
        return tag, args[:2]
    if tag == "F":
        ideal.verify(args)
        return tag, ()
    if tag == "T":
        if (len(args) != 4 or max(args[:3]) > 10**9
                or triangle(*args[:3]) != args[3]):
            raise ValueError("triangle mismatch")
    elif tag == "Q":
        if len(args) != 4 or args[0] not in _FIELDS:
            raise ValueError("unsupported sign test")
        d, a, b, sign = args
        field = _FIELDS[d]
        if d*b*b >= 1 << 127:
            raise ValueError("signed 128-bit product out of range")
        if field.sign(field.element(a, b)) != sign:
            raise ValueError("quadratic sign mismatch")
    elif tag in ("S", "G"):
        offset = 6 if tag == "S" else 4
        g = diagram(args[0], args[offset:])
        if signature(g) != args[1:4]:
            raise ValueError("wrong inertia")
        if tag == "S":
            if len(g) < 3 or not args[4] or classification(g) != args[4:6]:
                raise ValueError("invalid simplex or ideal vertex set")
            check_words(g)
            return tag, (len(g), canonical(g))
    else:
        raise ValueError("unknown record")
    return tag, args


def records():
    for _, (kind, g) in sorted(census()[0].items()):
        yield encode("S", (len(g), *signature(g), kind, classification(g)[1], *edges(g)))
    for args in vinberg.witnesses():
        yield encode("V", args)
    yield encode("F", ideal.witness())


def verify_catalog(lines):
    required = {("S", key) for key in census()[0]}
    required.update(("V", (n, n+i)) for n in range(2, 10) for i in (0, 1))
    required.add(("F", ()))
    counts = [[0, 0] for _ in range(12)]
    for no, line in enumerate(lines, 1):
        try:
            tag, args = parse(line)
            key = check(tag, args)
            if key not in required:
                raise ValueError("unexpected or duplicate record")
            required.remove(key)
            if tag == "S":
                counts[args[0]][args[4]-1] += 1
        except ValueError as error:
            raise ValueError(f"line {no} {error}") from error
    if required:
        raise ValueError(f"{len(required)} missing records")
    return "".join(f"H{r-1} compact={a} cusped={b}\n"
                   for r, (a, b) in enumerate(counts) if r >= 3) + (
        "Vinberg closed=8 punctured=8\nfigure-eight complete=1\n"
        "PSD ranks 2..11 " + " ".join(f"{p-a}+{a}" for _, p, a in census()[1]) + "\n")
