"""Verify every record before emitting a digest of the original bytes."""

from hashlib import sha256
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from core import Reader


def verify(data):
    reader = Reader(data)
    count = 0
    for kind, name in reader.records():
        try:
            if kind in ("graph", "unit", "radical"):
                import systems
                systems.verify(kind, name, reader)
            elif kind == "identity":
                import systems
                systems.verify_identity(reader)
            elif kind == "gb":
                import groebner
                groebner.verify(name, reader)
            elif kind in ("res", "projective"):
                import elimination
                elimination.verify(kind, name, reader)
            elif kind == "plucker":
                import plucker
                plucker.verify(name, reader)
            else:
                raise ValueError("unknown record type")
        except ValueError as error:
            raise ValueError(f"{name} line {reader.line}: {error}") from error
        count += 1
    return f"verified {count} {sha256(data).hexdigest()}"


def main():
    if len(sys.argv) != 2:
        sys.exit("usage: verify.py FILE")
    try:
        with open(sys.argv[1], "rb") as stream:
            print(verify(stream.read(16777217)))
    except (ValueError, OSError, ArithmeticError) as error:
        sys.exit(f"invalid certificate: {error}")


if __name__ == "__main__":
    main()
