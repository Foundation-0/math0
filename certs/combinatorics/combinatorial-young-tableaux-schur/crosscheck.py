"""Replay Python certificates against each available C implementation."""

import ctypes as c
from collections import defaultdict
from itertools import chain


# Mirrors the public batch interface in native/check.h.
I32, I64 = c.c_int32, c.c_int64
P64 = c.POINTER(I64)
Batch = (c.c_size_t, c.c_int)


def tableau_function(label):
    pointer = c.POINTER(label)
    return c.CFUNCTYPE(None, *Batch, c.POINTER(c.c_int), c.c_bool, pointer, pointer)


class Engine(c.Structure):
    _fields_ = [
        ("name", c.c_char_p),
        ("dominance", c.CFUNCTYPE(None, *Batch, P64, P64, P64)),
        ("hooks", c.CFUNCTYPE(None, *Batch, P64, P64, P64, P64)),
        ("tableau32", tableau_function(I32)),
        ("tableau64", tableau_function(I64)),
    ]


def pack(rows, width, label=I64):
    """Store all cases for one position contiguously, padding partitions with zeros."""
    bound = 1 << (8 * c.sizeof(label) - 1)
    if any(len(row) > width or any(not -bound <= x < bound for x in row) for row in rows):
        raise ValueError("input outside native bounds")
    values = (row[j] if j < len(row) else 0 for j in range(width) for row in rows)
    return (label * (len(rows) * width))(*values)


def compare(engine, name, expected, label, *args):
    count = len(expected)
    out = (label * count)(*([-1] * count))
    getattr(engine, name)(count, *args, out)
    if list(out) != expected:
        raise ValueError(f"{engine.name.decode()} {name} disagrees with Python")


def replay(library, tables):
    lib = c.CDLL(str(library))
    backends = (c.POINTER(Engine) * 3)()
    lib.available_engines.argtypes = [c.POINTER(c.POINTER(Engine))]
    lib.available_engines.restype = c.c_size_t
    count = lib.available_engines(backends)
    if not 1 <= count <= len(backends):
        raise RuntimeError("invalid native backend count")
    groups = defaultdict(list)
    for pair in tables["rsk"]:
        for name in ("P", "Q"):
            groups[pair["shape"], True].append(tuple(chain.from_iterable(pair[name])))
    for case in tables["kostka"]:
        if case["witness"] is not None:
            groups[case["shape"], False].append(tuple(chain.from_iterable(case["witness"])))

    for pointer in backends[:count]:
        engine = pointer.contents
        rows = tables["hooks"]
        claims = [r["product"] for r in rows]
        compare(engine, "hooks", claims, I64, 12, pack([r["shape"] for r in rows], 12),
                pack([r["conjugate"] for r in rows], 12), (I64 * len(rows))(*claims))
        cases = tables["kostka"]
        compare(engine, "dominance", [int(r["kostka"] > 0) for r in cases], I64, 6,
                pack([r["shape"] for r in cases], 6), pack([r["content"] for r in cases], 6))
        for (shape, standard), group in groups.items():
            widths = (c.c_int * len(shape))(*shape)
            for label, name in ((I32, "tableau32"), (I64, "tableau64")):
                compare(engine, name, [1] * len(group), label, len(shape), widths, standard,
                        pack(group, sum(shape), label))
        print(f"{engine.name.decode()}: {len(rows)} hooks, {len(cases)} dominance, "
              f"{sum(map(len, groups.values()))} tableaux per width match Python")
