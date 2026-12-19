"""A fixed corpus with a single canonical encoding, checked by reconstruction."""

from io import BytesIO
import re

from . import geometry, lattice, lp
from .core import require


def generate():
    result = BytesIO()
    keys = set()

    def emit(key, *values):
        require(re.fullmatch(r"[a-z0-9_.-]{1,90}", key) and key not in keys, "record key")
        require(1 <= len(values) <= 128 and all(type(x) is int for x in values), key)
        keys.add(key)
        line = " ".join((key, *map(str, values))) + "\n"
        result.write(line.encode("ascii"))

    geometry.certify(emit)
    lattice.certify(emit)
    lp.certify(emit)
    return result.getvalue()


def check(stream, expected):
    """Read at most one byte beyond the reference to enforce exact EOF."""
    require(stream.read(len(expected) + 1) == expected, "certificate")
