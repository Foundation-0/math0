"""Strict byte format and bounded, regular-file input."""

import os
import re
import stat

from . import abc, lattice, quadratic, torsion
from .common import require


LIMIT = 65536
MODULES = {"abc": abc, "lattice": lattice, "quadratic": quadratic, "torsion": torsion}
INTEGER = re.compile(rb"0|-?[1-9][0-9]{0,38}")


def read_record(path):
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    try:
        stat_result = os.fstat(fd)
        require(stat.S_ISREG(stat_result.st_mode) and 0 < stat_result.st_size <= LIMIT,
                "expected a bounded, nonempty regular file")
        data = bytearray()
        while len(data) <= LIMIT:
            block = os.read(fd, LIMIT + 1 - len(data))
            if not block:
                break
            data.extend(block)
        require(len(data) == stat_result.st_size, "file changed size")
        return bytes(data)
    finally:
        os.close(fd)


def encode(kind, values):
    require(kind in MODULES and type(values) is list and values)
    require(all(type(x) is int and abs(x) < 1 << 127 for x in values))
    data = (kind + " " + " ".join(map(str, values)) + "\n").encode("ascii")
    require(len(data) <= LIMIT)
    return data


def decode(data):
    require(type(data) is bytes and 0 < len(data) <= LIMIT and data.endswith(b"\n"))
    head, *tokens = data[:-1].split(b" ")
    kind = head.decode("ascii")
    require(kind in MODULES and tokens and all(map(INTEGER.fullmatch, tokens)), "bad syntax")
    values = list(map(int, tokens))
    require(all(abs(x) < 1 << 127 for x in values), "integer out of range")
    return kind, values


def verify(data):
    kind, values = decode(data)
    MODULES[kind].verify(values)


def corpus():
    records = {}
    for kind, module in MODULES.items():
        for stem, values in module.generate():
            name = stem + ".cert"
            require(name not in records, "duplicate filename")
            records[name] = encode(kind, values)
            verify(records[name])
    return dict(sorted(records.items()))


def replay(directory):
    records = corpus()
    require(set(records) == {p.name for p in directory.iterdir()}, "certificate set changed")
    for name, data in records.items():
        require(data == read_record(directory / name), f"changed record {name}")
    return records
