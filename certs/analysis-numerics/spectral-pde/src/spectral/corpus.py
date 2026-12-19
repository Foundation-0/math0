"""Canonical JSON Lines transport for the fixed certificate catalogue."""

import json
from pathlib import Path

if __package__:
    from . import drift, fourier, spatial, temporal
else:
    import sys
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    from spectral import drift, fourier, spatial, temporal


DATA = Path(__file__).resolve().parents[2] / "data" / "certificates.jsonl"
_MAX_LINE = 16384
_FAMILIES = (spatial, temporal, fourier, drift)
_CHECKERS = {name: module.verify for module in _FAMILIES for name in module.CASE_IDS}


def encode(record):
    """Canonical key order, plain ASCII and exactly one final LF."""
    return (json.dumps(record, sort_keys=True, separators=(",", ":"), allow_nan=False)
            + "\n").encode("ascii")


def _object(pairs):
    out = dict(pairs)
    if len(out) != len(pairs):
        raise ValueError("duplicate field")
    return out


def _small_integer(token):
    if len(token) > 8:
        raise ValueError("oversized integer")
    return int(token)


def _forbid_number(token):
    raise ValueError("only short integer JSON numbers are allowed")


def verify(record):
    """Validate one decoded witness against its named problem."""
    if type(record) is not dict or type(record.get("id")) is not str:
        raise ValueError("missing identifier")
    checker = _CHECKERS.get(record["id"])
    if checker is None:
        raise ValueError("unknown identifier")
    checker(record)


def decode(line):
    """Check both the wire format and mathematical content of one line."""
    if type(line) is not bytes or len(line) > _MAX_LINE:
        raise ValueError("invalid record size or type")
    try:
        record = json.loads(line.decode("ascii"), object_pairs_hook=_object,
                            parse_int=_small_integer, parse_float=_forbid_number,
                            parse_constant=_forbid_number)
        if encode(record) != line:
            raise ValueError("noncanonical encoding")
        verify(record)
        return record
    except RecursionError as exc:
        raise ValueError("excess nesting") from exc


def read(stream):
    """Verify the complete ordered set. A short prefix cannot pass."""
    records = []
    for name in _CHECKERS:
        line = stream.readline(_MAX_LINE + 1)
        try:
            record = decode(line)
            if record["id"] != name:
                raise ValueError("missing or reordered record")
        except ValueError as exc:
            raise ValueError(f"{name}: {exc}") from exc
        records.append(record)
    if stream.read(1):
        raise ValueError("trailing data")
    return records


def generate():
    """Return serialized witnesses from the producers."""
    return b"".join(encode(record) for module in _FAMILIES for record in module.records())
