"""Build or verify the canonical certificate stream from the defining equations."""

import argparse
from fractions import Fraction as F
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import obstructions
import rk


DEFAULT = HERE.parent / "data" / "certificates.jsonl"


def examples():
    functions = {m.name: rk.stability(m) for m in rk.METHODS}
    rows = []
    for name in ("euler", "midpoint", "heun", "rk4", "backward_euler", "radau2"):
        factor = rk.ratio(*functions[name], -100)
        grows = name in ("euler", "midpoint", "heun", "rk4")
        rk.check(abs(factor) > 1 if grows else abs(factor) < 1, "stiff amplification")
        rows.append({"id": "stiff_" + name, "z": -100, "factor": factor,
                     "amplitudes": [factor**k for k in range(5)], "grows": grows})

    factor = rk.ratio(*functions["trapezoidal"], -1000)
    rk.check(factor == F(-499, 501), "trapezoidal ringing")
    rows.append({"id": "ringing", "z": -1000, "factor": factor,
                 "amplitudes": [factor**k for k in range(9)],
                 "loss_per_step": 1 - abs(factor)})

    # f(u) = -4 max(u,0) is dissipative. h=2 makes the endpoint equation simple.
    start, end = [1, 2], [-3, -6]
    def f(u):
        return -4 * max(u, 0)

    rk.check(all(y == x + f(x) + f(y) for x, y in zip(start, end)),
             "trapezoidal endpoint")
    rk.check(abs(end[1] - end[0]) > abs(start[1] - start[0]), "loss of contractivity")
    rows.append({"id": "trapezoidal_expansion", "step": 2, "start": start,
                 "end": end, "slope_right": -4, "slope_left": 0})
    return rk.rational_strings(rows)


def records():
    rows = rk.records() + examples() + obstructions.records()
    rk.check(len({r["id"] for r in rows}) == len(rows), "duplicate identifier")
    return rows


def encode(record):
    return (json.dumps(record, sort_keys=True, separators=(",", ":"),
                       allow_nan=False) + "\n").encode("ascii")


def verify(stream, expected):
    """Only accept the exact canonical encoding. Never parse untrusted JSON."""
    for index, record in enumerate(expected, 1):
        line = encode(record)
        if stream.readline(len(line) + 1) != line:
            raise ValueError(f"mismatch in record {index} ({record['id']})")
    if stream.read(1):
        raise ValueError("trailing data")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path, nargs="?", default=DEFAULT)
    parser.add_argument("--write", action="store_true", help="regenerate the indicated file")
    args = parser.parse_args()
    try:
        expected = records()
        if args.write:
            args.file.write_bytes(b"".join(map(encode, expected)))
        with args.file.open("rb") as stream:
            verify(stream, expected)
    except (ValueError, ArithmeticError, OSError) as error:
        parser.exit(1, f"verification failed: {error}\n")
    print(f"Verified {len(expected)} records including {len(rk.METHODS)} Runge–Kutta tableaux")


if __name__ == "__main__":
    main()
