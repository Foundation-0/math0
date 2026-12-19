"""Verify a canonical stream, then output the SHA-256 of the accepted bytes."""

import hashlib
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import LABEL, LINE, Reader, require
import coalitions
import games
import markets


def verify_line(raw, previous):
    require(len(raw) <= LINE and raw.endswith(b"\n"), "bad line length or missing LF")
    fields = raw[:-1].decode("ascii").split(" ")
    require(len(fields) >= 3, "incomplete record")
    kind, name = fields[:2]
    require(LABEL.fullmatch(kind) and LABEL.fullmatch(name), "invalid label")
    require(name > previous, "names must increase")
    r = Reader(fields[2:])
    if kind in ("minimax", "blotto", "nash", "all-nash", "dominance", "ce",
                "farkas", "irrational"):
        games.verify(kind, r)
    elif kind in ("tu", "arrow", "iia", "condorcet"):
        coalitions.verify(kind, r)
    elif kind in ("vcg", "paybid", "myerson", "matching", "roth"):
        markets.verify(kind, r)
    else:
        raise ValueError("unknown kind")
    r.finish()
    return name


def verify(stream):
    digest = hashlib.sha256()
    previous = ""
    count = 0
    while raw := stream.readline(LINE + 1):
        count += 1
        try:
            previous = verify_line(raw, previous)
        except ValueError as exc:
            raise ValueError(f"line {count}: {exc}") from exc
        digest.update(raw)
    require(count, "empty corpus")
    return digest.hexdigest()


if __name__ == "__main__":
    try:
        require(len(sys.argv) == 2, "usage: verify.py FILE")
        with open(sys.argv[1], "rb") as source:
            result = verify(source)
        print(result)
    except (OSError, ValueError) as error:
        sys.exit(f"reject: {error}")
