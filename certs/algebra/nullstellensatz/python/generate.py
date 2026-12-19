"""Write the deterministic benchmark corpus to stdout."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import systems
import groebner
import elimination
import plucker
from verify import verify


def records():
    yield from systems.generate()
    yield from systems.field_examples()
    yield from groebner.generate()
    yield from elimination.generate()
    yield from plucker.generate()


def encode(items):
    lines = ["CERT1"]
    for kind, name, n, p, body in items:
        lines.append(f"@ {kind} {name} {n} {p}")
        lines.extend(body)
        lines.append("end")
    return ("\n".join(lines) + "\n").encode("ascii")


if __name__ == "__main__":
    data = encode(records())
    verify(data)
    sys.stdout.buffer.write(data)
