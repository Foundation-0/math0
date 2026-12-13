"""Canonical certificate stream and the small independent C checker's input."""

import json
from collections import Counter

if __name__ == "__main__":
    import sys
    from pathlib import Path
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    __package__ = "matroid"

from .core import CertificateError


def encode(record):
    return (json.dumps(record, ensure_ascii=True, allow_nan=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("ascii")


def check_stream(stream, expected):
    """Match exactly one bounded canonical line per freshly computed record.

    Untrusted data never supplies counts, field sizes, arithmetic or paths.
    Byte equality also rejects duplicate keys, alternate numeric types and
    noncanonical encodings without parsing arbitrary input.
    """
    for i, line in enumerate(expected, 1):
        if stream.readline(len(line) + 1) != line:
            raise CertificateError(f"mismatched or missing record {i}")
    if stream.read(1):
        raise CertificateError("trailing data")


def native_input(records):
    """Encode validated tables and intersection witnesses as little-endian data."""
    tables = {}
    for row in records:
        if row["kind"] == "matroid":
            table = bytes(row["ranks"])
            tables[row["name"]] = table
            yield bytes([1, row["n"]]) + table
        elif row["kind"] == "intersection":
            ranks = [tables[m] for m in row["matroids"]]
            n = (len(ranks[0]) - 1).bit_length()
            masks = [row["set"], *row["parts"]]
            yield bytes([len(ranks), n]) + b"".join(ranks) + b"".join(
                mask.to_bytes(2, "little") for mask in masks)


def summary(rows):
    counts = Counter(r["kind"] for r in rows)
    totals = {key: sum(r.get(key, 0) for r in rows) for key in
              ("hereditary_pairs", "augmentation_pairs", "submodular_pairs", "eliminations",
               "orders", "prefix_states", "bases_checked", "partitions", "square_minors")}
    return {"records": len(rows), "kinds": counts, "totals": totals}
