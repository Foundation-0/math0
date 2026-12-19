"""Strict, bounded ASCII certificate codec."""

from .geometry import geometry_lines, verify_geometry
from .series import series_fields

SIZE_LIMIT = 65536
LINE_LIMIT = 4096
HEADER = "MODULAR-CERTS 1"


def generate() -> bytes:
    """Return a deterministic instance with complete class and series data."""
    rows = [HEADER, *geometry_lines()]
    rows.extend(f"{tag} {i} {value}" for tag, i, value in series_fields())
    return ("\n".join(rows) + "\n").encode("ascii")


def verify(data: bytes) -> int:
    """Return the record count, or raise ValueError for invalid evidence."""
    if type(data) is not bytes or len(data) > SIZE_LIMIT or not data.endswith(b"\n"):
        raise ValueError("expected bounded LF-terminated bytes")
    rows = data[:-1].decode("ascii").split("\n")
    if len(rows) != 832 or rows[0] != HEADER:
        raise ValueError("wrong record count or header")
    for row in rows:
        if (not row or len(row) > LINE_LIMIT or not row.isprintable()
                or row != row.strip() or "  " in row):
            raise ValueError("malformed record")
    lines = iter(rows[1:])
    verify_geometry(lines)
    for tag, index, value in series_fields():
        if next(lines, None) != f"{tag} {index} {value}":
            raise ValueError(f"incorrect {tag} at index {index}")
    if next(lines, None) is not None:
        raise ValueError("trailing data")
    return len(rows)
