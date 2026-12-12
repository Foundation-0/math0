"""Produce binary32 bit patterns for a rounded multiplier and 13 products."""

import argparse
import json
import struct
from fractions import Fraction
from pathlib import Path


def rounded(number):
    try:
        return struct.pack(">f", number)
    except OverflowError:
        return struct.pack(">f", float("inf") if number > 0 else -float("inf"))


def experiment(name, z, ratio):
    multiplier = rounded(ratio)
    scale, = struct.unpack(">f", multiplier)
    value = 1.0
    steps = [rounded(value).hex()]
    for _ in range(13):
        product = rounded(value * scale)
        value, = struct.unpack(">f", product)
        steps.append(product.hex())
    return dict(name=name, z=z, r=str(ratio), bits=multiplier.hex(), trajectory=steps)


def generate():
    for x in (1000, 2000):
        for method, factor in (
            ("forward_euler", Fraction(1 - x)),
            ("implicit_midpoint", Fraction(2 - x, 2 + x)),
            ("trapezoidal", Fraction(2 - x, 2 + x)),
            ("radau_iia2", Fraction(6 - 2 * x, 6 + 4 * x + x * x)),
        ):
            yield experiment(method, -x, factor)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path(__file__).parent / "data")
    parser.add_argument("--check", action="store_true")
    options = parser.parse_args()
    result = "".join(json.dumps(row, sort_keys=True, separators=(",", ":")) + "\n"
                     for row in generate()).encode("ascii")
    target = options.output / "stiff.jsonl"
    if options.check:
        if target.read_bytes() != result:
            raise SystemExit("stiff.jsonl differs from binary32 experiment")
    else:
        options.output.mkdir(parents=True, exist_ok=True)
        target.write_bytes(result)
