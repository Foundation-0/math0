"""Corrupt actual certificate fields, canonical encodings and stream framing."""

import sys
from collections import Counter
from copy import deepcopy
from io import BytesIO
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from certify import CORPUS, MAX_LINE, canonical, records, verify_line, verify_stream


def change_value(value, index):
    if type(value) is int:
        return value ^ (1 << (index % 8))
    if type(value) is list:
        out = deepcopy(value)
        if out:
            i = index % len(out)
            out[i] = change_value(out[i], index)
        else:
            out.append(1)
        return out
    raise TypeError("no corruption rule for this field")


def altered(item, index):
    # Every trace receives a bad key polynomial, a corrupted channel or
    # correction vector, and an independent support or solver defect.
    if item["id"].startswith("decode_"):
        for group in (("locator", "evaluator"), ("word", "received", "magnitudes", "syndrome"),
                      ("erasures", "positions", "bm", "euclid", "unknown")):
            field = group[index % len(group)]
            yield "trace", canonical({**item, field: change_value(item[field], index)})
    else:
        for field in sorted(item.keys() - {"id"}):
            yield "algebra", canonical({**item, field: change_value(item[field], index)})
    if index % 11 == 0:
        yield "schema", canonical({**item, "extra": 0})
        yield "schema", canonical({key: val for key, val in item.items() if key != "id"})
        yield "syntax", b'{"id":"duplicate",' + canonical(item)[1:]
        yield "syntax", canonical(item)[:-2] + b"\n"


def invalid_streams(items):
    a, b, c = map(canonical, items)
    yield b""
    yield a + b
    yield b + a + c
    yield a + a + c
    yield a + b + c + c
    yield a + b + c[:-1]
    yield a + b"\n" + b + c
    yield a + b + c.replace(b"\n", b"\r\n")
    yield a + b + c + b"\x00"


def main():
    reference = list(records())
    if len(reference) != 388 or len({r["id"] for r in reference}) != 388:
        raise RuntimeError("unexpected coverage")
    with CORPUS.open("rb") as stream:
        verify_stream(stream, reference)
    counts = Counter()
    seen = set()
    for index, item in enumerate(reference):
        for kind, line in altered(item, index):
            if line in seen or line == canonical(item):
                raise RuntimeError("duplicate or unchanged corruption")
            seen.add(line)
            try:
                verify_line(line, item)
            except ValueError:
                counts[kind] += 1
            else:
                raise RuntimeError(f"accepted damaged {kind} record {index}")

    item = next(r for r in reference if r["id"] == "decode_8_4_0_0")
    # Values equal under loose numeric comparisons must still fail.
    wire = canonical(item)
    malformed = [
        canonical({**item, "unknown": False}), canonical({**item, "unknown": 0.0}),
        canonical({**item, "erasures": [{}]}), canonical({**item, "word": None}),
        canonical({**item, "erasures": [-1]}), canonical({**item, "locator": [True]}),
        wire.replace(b'"unknown":0', b'"unknown":NaN'),
        wire.replace(b'"unknown":0', b'"unknown":-0'),
        wire.replace(b'"unknown":0', b'"unknown":Infinity'),
        b"[" * 2000 + b"]" * 2000 + b"\n", b'{"id":"\xff"}\n', b" " + wire,
        b" " * (MAX_LINE + 1), b"", b"null\n",
    ]
    for line in malformed:
        try:
            verify_line(line, item)
        except ValueError:
            counts["wire"] += 1
        else:
            raise RuntimeError("accepted malformed or noncanonical line")

    sample = reference[:3]
    for stream in invalid_streams(sample):
        try:
            verify_stream(BytesIO(stream), sample)
        except ValueError:
            counts["stream"] += 1
        else:
            raise RuntimeError("accepted damaged stream")
    total = sum(counts.values())
    if counts["trace"] < 500:
        raise RuntimeError("insufficient corruptions")
    summary = " ".join(f"{k}={v}" for k, v in sorted(counts.items()))
    print(f"corruptions rejected={total}/{total} {summary}")


if __name__ == "__main__":
    main()
