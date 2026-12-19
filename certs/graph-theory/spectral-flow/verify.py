#!/usr/bin/env python3
"""Verify the examples, one or more supplied files, or a witness on stdin."""

import argparse
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

from spectral_flow import bochner, certificate, graphs
from spectral_flow.core import MAX_BYTES, Invalid, require


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate", metavar="DIRECTORY", type=Path)
    parser.add_argument("files", nargs="*", help="witness paths or -")
    args = parser.parse_args()
    if args.generate:
        if args.files:
            parser.error("choose generation or verification")
        args.generate.mkdir(parents=True, exist_ok=True)
        for name, text in certificate.catalogue():
            (args.generate / (name + ".cert")).write_bytes(text.encode("ascii"))
        return
    paths = args.files or [ROOT / "certs" / (s + ".cert")
                           for s in sorted([*graphs.graphs(), *bochner.examples()])]
    for path in paths:
        if path == "-":
            data = sys.stdin.buffer.read(MAX_BYTES + 1)
        else:
            with open(path, "rb") as f:
                data = f.read(MAX_BYTES + 1)
        require(data.isascii(), "invalid input byte")
        print(certificate.verify(data.decode("ascii")))


if __name__ == "__main__":
    try:
        main()
    except Invalid as e:
        sys.exit(f"invalid: {e}")
    except OSError as e:
        print(e, file=sys.stderr)
        sys.exit(2)
