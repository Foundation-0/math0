"""Emit the reference corpus or a single user-specified cone certificate."""
from fractions import Fraction
from io import BytesIO
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify import MODULES, verify, number
from cones import _cover_record, _slacks


def custom(args):
    if len(args) < 3 or args[0] not in ("cover", "shannon") or args[1] not in ("2", "3", "4"):
        raise ValueError("expected cover N MASK... or shannon N COORDINATE...")
    n = int(args[1])
    fields = args[2:]
    if args[0] == "cover":
        sets = list(map(int, fields))
        if len(sets) > 64 or not all(0 < m < 1 << n for m in sets):
            raise ValueError("use up to 64 nonempty masks in range")
        return _cover_record("custom", n, 3, sets)
    if len(fields) != (1 << n) - 1:
        raise ValueError("expected one coordinate for each nonempty mask")
    h = [0, *(number(token.encode("ascii")) for token in fields)]
    return ("shannon", "custom", n, 0, *h[1:], *_slacks(n, h))


def corpus(args=()):
    if args:
        rows = [custom(args)]
    else:
        rows = sorted(row for module in MODULES for row in module.records())
    lines = [f"ITC1 {len(rows)}"]
    for kind, name, *numbers in rows:
        if any(type(x) not in (int, Fraction) for x in numbers):
            raise ValueError("generator produced a non-exact field")
        lines.append(" ".join((kind, name, *map(str, numbers))))
    data = ("\n".join(lines) + "\n").encode("ascii")
    verify(BytesIO(data))
    return data


if __name__ == "__main__":
    try:
        sys.stdout.buffer.write(corpus(sys.argv[1:]))
    except ValueError as exc:
        sys.exit(f"cannot certify, {exc}")
