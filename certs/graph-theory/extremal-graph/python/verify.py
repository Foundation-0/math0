"""Canonical certificate reader and deterministic corpus generator."""

import hashlib
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import flags
import ramsey
import srg

DEFAULT = HERE.parent / "certs" / "extremal.txt"
MAX_LINE = 4096


def decimal(token):
    """Decode only the canonical signed 128-bit subset of ASCII decimals."""
    magnitude = token[1:] if token.startswith(b"-") else token
    if len(magnitude) > 39 or not magnitude.isdigit():
        raise ValueError("invalid decimal field")
    value = int(token)
    if str(value).encode("ascii") != token:
        raise ValueError("noncanonical decimal field")
    if not -(1 << 127) <= value < (1 << 127):
        raise ValueError("signed integer overflow")
    return value


class Certificate:
    """Replay fixed schemas, returning only checked field values to the proofs."""

    def __init__(self, stream, emit=False):
        self.stream = stream
        self.emit = emit
        self.count = 0
        self.digest = hashlib.sha256()

    def row(self, tag, *expected):
        self.count += 1
        key = tag.encode("ascii")
        if any(type(x) is not int for x in expected):
            raise ValueError(f"{tag} requires integer fields")
        if self.emit:
            line = b" ".join([key, *(str(x).encode("ascii") for x in expected)]) + b"\n"
        else:
            line = self.stream.readline(MAX_LINE + 1)
        if len(line) > MAX_LINE or not line.endswith(b"\n"):
            raise ValueError(f"missing or oversized row {self.count}")
        name, *tokens = line[:-1].split(b" ")
        if name != key or len(tokens) != len(expected):
            raise ValueError(f"unexpected schema at row {self.count} ({tag})")
        fields = tuple(map(decimal, tokens))
        if fields != expected:
            index = next(i for i, pair in enumerate(zip(fields, expected)) if pair[0] != pair[1])
            raise ValueError(f"wrong {tag} field {index + 1} at row {self.count}")
        self.digest.update(line)
        if self.emit:
            self.stream.write(line)
        return fields

    def run(self):
        self.row("format", 1)
        ramsey.verify(self)
        flags.verify(self)
        srg.verify(self)
        self.row("end", self.count + 1)
        if not self.emit and self.stream.read(1):
            raise ValueError("trailing data")
        return self.digest.hexdigest()


def main(args):
    if args == ["--emit"]:
        Certificate(sys.stdout.buffer, emit=True).run()
    elif len(args) <= 1:
        with open(args[0] if args else DEFAULT, "rb") as stream:
            print(Certificate(stream).run())
    else:
        raise ValueError("usage: verify.py [file | --emit]")


if __name__ == "__main__":
    try:
        main(sys.argv[1:])
    except (ValueError, OSError) as error:
        sys.exit(f"rejected: {error}")
