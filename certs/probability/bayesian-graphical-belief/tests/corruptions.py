"""Adversarial files are checked by exactly the same replay as the CLI."""

import hashlib
import io
import json
import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from verify import DEFAULT, Rejected, Replay, encode


def leaves(value):
    if isinstance(value, (list, dict)):
        keys = range(len(value)) if isinstance(value, list) else value
        for key in keys:
            child = value[key]
            if isinstance(child, (list, dict)):
                yield from leaves(child)
            else:
                yield value, key


def change(x):
    if isinstance(x, bool):
        return not x
    if isinstance(x, int):
        return x + 1
    try:
        return str(Fraction(x) + Fraction(1, 13))
    except ValueError:
        return x + "X"


def damaged_lines(line):
    obj = json.loads(line)
    # Spread ten single-field changes across each input and proof. Every
    # numeric alteration retains the original type and rational syntax.
    fields = list(leaves([obj.get("input", {}), obj["proof"]]))
    if len(fields) < 10:
        raise RuntimeError("too few independent fields")
    for i in range(10):
        parent, key = fields[i * (len(fields) - 1) // 9]
        original = parent[key]
        parent[key] = change(original)
        yield encode(obj)
        parent[key] = original
    yield encode({**obj, "extra": 1})
    yield encode({**obj, "kind": None})
    yield encode({k: v for k, v in obj.items() if k != "case"})
    yield b'{"kind":"shadow",' + line[1:]
    yield line[:-2] + b"\n"
    yield b"\xff" + line[1:]


def attacks(lines):
    blob = b"".join(lines)
    yield blob + lines[0]
    yield blob[:-1]
    yield b"".join([lines[1], lines[0], *lines[2:]])
    yield b"\n" + blob
    for i, line in enumerate(lines):
        before, after = b"".join(lines[:i]), b"".join(lines[i + 1:])
        for altered in damaged_lines(line):
            yield before + altered + after


def main():
    replay = Replay()
    original = DEFAULT.read_bytes()
    replay.check(io.BytesIO(original))
    seen = set()
    for blob in attacks(original.splitlines(keepends=True)):
        key = hashlib.sha256(blob).digest()
        if key in seen:
            raise RuntimeError("duplicate attack")
        seen.add(key)
        try:
            replay.check(io.BytesIO(blob))
        except Rejected:
            continue
        raise RuntimeError(f"accepted corruption {len(seen)}")
    if len(seen) != 612:
        raise RuntimeError("corruption coverage changed")
    print(f"rejected {len(seen)}/{len(seen)} distinct corruptions")


if __name__ == "__main__":
    main()
