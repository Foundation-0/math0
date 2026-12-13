"""Canonical JSON and a complete, path-bounded SHA-256 manifest."""

import hashlib
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
DIRECTORY = ROOT / "certificates"
MANIFEST = ROOT / "SHA256SUMS"
NAMES = ("bernoulli", "cancellation", "clausen", "euler", "faulhaber", "kummer", "zeta")


def encode(value):
    return (json.dumps(value, sort_keys=True, indent=2, allow_nan=False) + "\n").encode("ascii")


def manifest(files):
    return "".join(f"{hashlib.sha256(files[key]).hexdigest()}  certificates/{key}.json\n"
                   for key in NAMES).encode("ascii")


def reject_literal(token):
    raise ValueError(f"forbidden numeric literal {token}")


def decode(raw):
    obj = json.loads(raw, parse_float=reject_literal, parse_constant=reject_literal)
    # This also rejects duplicate keys, alternate encodings and padded integers.
    if encode(obj) != raw:
        raise ValueError("non-canonical JSON")
    return obj


def read_files():
    if DIRECTORY.is_symlink() or MANIFEST.is_symlink():
        raise ValueError("unexpected link")
    expected = {f"{key}.json" for key in NAMES}
    paths = list(DIRECTORY.iterdir())
    if {p.name for p in paths} != expected or any(
            p.is_symlink() or not p.is_file() for p in paths):
        raise ValueError("unexpected certificate inventory")
    files = {p.stem: p.read_bytes() for p in paths}
    if MANIFEST.read_bytes() != manifest(files):
        raise ValueError("SHA256SUMS mismatch")
    return files
