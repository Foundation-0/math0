"""Deterministic certificate storage and strict decoding."""

import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
FILES = ("stirling", "lattices", "cancellation")


def encode(data):
    # Keep each row of integers on its own line even for the largest matrices.
    def render(obj, indent):
        if isinstance(obj, dict):
            entries = [json.dumps(k) + ": " + render(v, indent + "  ")
                       for k, v in sorted(obj.items())]
            opening, closing = "{", "}"
        elif isinstance(obj, list) and any(isinstance(v, (list, dict)) for v in obj):
            entries = [render(v, indent + "  ") for v in obj]
            opening, closing = "[", "]"
        else:
            return json.dumps(obj, ensure_ascii=True, allow_nan=False, separators=(",", ":"))
        sep = "\n" + indent + "  "
        return opening + sep + ("," + sep).join(entries) + "\n" + indent + closing

    return (render(data, "") + "\n").encode("ascii")


def _reject(token):
    raise ValueError(f"invalid certificate value {token!r}")


def _unique(pairs):
    result = dict(pairs)
    if len(result) != len(pairs):
        raise ValueError("duplicate field")
    return result


def decode(raw):
    return json.loads(raw.decode("ascii"), parse_float=_reject, parse_constant=_reject,
                      object_pairs_hook=_unique)


def manifest(blobs):
    return "".join(f"{hashlib.sha256(blobs[name]).hexdigest()}  data/{name}.json\n"
                   for name in FILES).encode("ascii")


def path(name):
    return ROOT / "data" / (name + ".json")


def read():
    blobs = {name: path(name).read_bytes() for name in FILES}
    if (ROOT / "SHA256SUMS").read_bytes() != manifest(blobs):
        raise ValueError("incorrect certificate manifest or checksum")
    return tuple(decode(blobs[name]) for name in FILES)
