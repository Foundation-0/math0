#!/usr/bin/env python3
"""Read an instance or a certificate from standard input."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from tropical import prove, verify
from tropical.io import LIMIT


def records(stream, batch):
    """Discard oversized records without buffering arbitrary input."""
    if not batch:
        yield stream.read(LIMIT + 1)
        return
    seen = False
    while True:
        data = stream.readline(LIMIT + 1)
        if not data:
            if not seen:
                yield b""
            return
        seen = True
        if len(data) > LIMIT:
            while data and not data.endswith(b"\n"):
                data = stream.readline(LIMIT + 1)
            yield b""
        else:
            yield data


def main(args):
    if args not in (["prove"], ["verify"], ["verify", "--batch"]):
        print("usage: cert.py prove | verify [--batch]", file=sys.stderr)
        return 2
    failed = False
    for raw in records(sys.stdin.buffer, "--batch" in args):
        try:
            text = raw.decode("ascii")
            if args[0] == "prove":
                sys.stdout.write(prove(text))
            else:
                verify(text)
                print("OK")
        except ValueError as error:
            if args[0] == "prove":
                print(error, file=sys.stderr)
            else:
                print("REJECT")
            failed = True
    return int(failed)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
