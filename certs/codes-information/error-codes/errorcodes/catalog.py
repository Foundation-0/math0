"""Catalog, canonical wire encoding and complete verification."""

import re
from collections.abc import Iterator

from . import bounds, classical, quantum
from .common import require

CLASSICAL = (
    (2, 7, 4, 3), (2, 8, 4, 4), (3, 11, 6, 5), (3, 12, 6, 6),
    (2, 23, 12, 7), (2, 24, 12, 8), (7, 6, 3, 4), (7, 6, 2, 5),
    (5, 5, 3, 3), (2, 7, 3, 4), (2, 16, 5, 8),
)
EXTRA = {
    (2, 8, 5, 4): "both",
    (2, 15, 8, 5): "boundary",
    (2, 9, 5, 4): "strict",
    (2, 10, 6, 4): "strict",
    (2, 16, 6, 7): "strict",
}
KEYS = (
    *(("C", key) for key in CLASSICAL),
    *(("L", key) for key in (*CLASSICAL, *EXTRA)),
    ("R", (2, 15, 8, 5)),
    *(("Q", key) for key in quantum.PARAMETERS),
    ("S", (4, 1, 3)),
)
NAT = re.compile(rb"0|[1-9][0-9]{0,14}")
MAX_LINE = 8192


def encode(tag: str, fields: list[int]) -> bytes:
    require(all(type(x) is int for x in fields), "non-integer field")
    return (tag + " " + " ".join(map(str, fields)) + "\n").encode("ascii")


def generate() -> Iterator[bytes]:
    for row in classical.records():
        yield encode("C", row)
    for key in (*CLASSICAL, *EXTRA):
        yield encode("L", bounds.generate(*key))
    yield encode("R", [2, 15, 8, 5, 15, 16, *bounds.generate(2, 10, 7, 3)])
    for row in quantum.records():
        yield encode("Q", row)
    yield encode("S", [4, 1, 3, 3, 4])


def parse(line: bytes) -> tuple[str, list[int]]:
    require(type(line) is bytes and 3 <= len(line) <= MAX_LINE, "record size")
    require(line.endswith(b"\n") and line[1] == 32, "record framing")
    tag = chr(line[0])
    values = line[2:-1].split(b" ")
    require(len(values) <= 640 and all(NAT.fullmatch(v) for v in values), "integer syntax")
    return tag, list(map(int, values))


def _lp_report(v: list[int]) -> str:
    q, n, k, d, s, hn, hd, pn, pd, g, cap, num, den, strict = v[:14]
    plotkin = f"{pn}/{pd}" if pn else "-"
    return (f"L [{n},{k},{d}]_{q} LP={num}/{den} Singleton={s} Hamming={hn}/{hd} "
            f"Plotkin={plotkin} Griesmer={g} kmax={cap} strict={strict}")


def check(line: bytes, index: int | None = None) -> str:
    tag, v = parse(line)
    key = tuple(v[:3 if tag in ("Q", "S") else 4])
    if index is None:
        require((tag, key) in KEYS, "unknown record")
    else:
        require(0 <= index < len(KEYS) and (tag, key) == KEYS[index], "catalog order")
    if tag == "C":
        classical.verify(v)
        q, n, k, d, sd = v[:5]
        dual_d = next(i for i in range(1, n + 1) if v[-n - 1 + i])
        return f"C [{n},{k},{d}]_{q} dual_d={dual_d} self_dual={sd}"
    if tag == "L":
        bounds.verify(v, EXTRA.get(key, "attained"))
        return _lp_report(v)
    if tag == "R":
        bounds.residual(v)
        return f"R [15,8,5]_2 impossible via residual {_lp_report(v[6:])}"
    if tag == "Q":
        quantum.verify(v)
        n, k, d, css, low, ball, logical = v[:7]
        difference = v[-n-1+d] - v[-2*n-2+d]
        return (f"Q [[{n},{k},{d}]] CSS={css} low={low} ball={ball} "
                f"syndromes={1 << (n-k)} logical={logical} B_d-A_d={difference}")
    bounds.quantum_impossible(v)
    return f"S [[4,1,3]] impossible redundancy={v[3]} required={v[4]}"


def verify_file(stream) -> str:
    reports = [check(stream.readline(MAX_LINE + 1), i) for i in range(len(KEYS))]
    require(not stream.read(1), "trailing data")
    return "\n".join(reports) + "\n"
