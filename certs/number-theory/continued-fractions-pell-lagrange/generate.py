"""Construct a deterministic, integer-only set of witnesses."""

import json
import sys
from hashlib import sha256
from math import isqrt
from pathlib import Path

DATA = Path(__file__).resolve().parent / "data"


def period(d, root):
    m, b, a = 0, 1, root
    block, states = [], []
    while True:
        m = b * a - m
        b, r = divmod(d - m * m, b)
        if r or b <= 0 or (m, b) in states:
            raise ArithmeticError("invalid complete quotient")
        a = (root + m) // b
        states.append((m, b))
        block.append(a)
        if a == 2 * root:
            return {"D": d, "a0": root, "block": block, "states": states}


def convergents(d, root, block):
    r, p, s, q = 0, 1, 1, 0
    for k in range(48):
        a = root if k == 0 else block[(k - 1) % len(block)]
        r, p = p, a * p + r
        s, q = q, a * q + s
        yield d, k, a, p, q, p * s - r * q, p * p - d * q * q


def pell(d, length, rows):
    minus = rows[length - 1][3:5] if length % 2 else None
    plus = rows[(2 if minus else 1) * length - 1][3:5]
    x, y = minus or plus
    u, v = 1, 0
    powers = []
    for _ in range(8):
        u, v = x * u + d * y * v, x * v + y * u
        powers.append((u, v))
    factors = []
    n = d
    for p in range(2, d + 1):
        while n % p == 0:
            factors.append(p)
            n //= p
    return {"D": d, "factors": factors, "obstructions": sorted({p for p in factors if p % 4 == 3}),
            "negative": minus, "positive": plus, "powers": powers}


def golden():
    p, q = 1, 0
    for k in range(1, 129):
        p, q = p + q, p
        t = (2 * p - q) * q + isqrt(5 * q**4)
        yield k, p, q, p * p - p * q - q * q, 2 * q * q, t + 1, t


def table(header, rows):
    lines = ["\t".join(map(str, row)) for row in rows]
    return "\n".join([header.replace(" ", "\t"), *lines, ""]).encode("ascii")


def records(items):
    body = ",\n".join("  " + json.dumps(item, separators=(",", ":")) for item in items)
    return ("[\n" + body + "\n]\n").encode("ascii")


def generate():
    periods, units, steps = [], [], []
    for d in range(2, 121):
        root = isqrt(d)
        if root * root == d:
            continue
        cycle = period(d, root)
        rows = list(convergents(d, root, cycle["block"]))
        periods.append(cycle)
        units.append(pell(d, len(cycle["block"]), rows))
        steps.extend(rows)
    return {
        "periods.json": records(periods),
        "pell.json": records(units),
        "convergents.tsv": table("D k a p q determinant norm", steps),
        "golden.tsv": table("k p q cassini numerator lower_den upper_den", golden()),
    }


def main():
    write = sys.argv[1:] == ["--write"]
    if not write and sys.argv[1:]:
        raise SystemExit("usage: generate.py [--write]")
    files = generate()
    manifest = DATA.parent / "SHA256SUMS"
    checksums = "".join(
        f"{sha256(files[name]).hexdigest()}  data/{name}\n" for name in sorted(files)
    ).encode("ascii")
    if write:
        DATA.mkdir(exist_ok=True)
        for name, content in files.items():
            (DATA / name).write_bytes(content)
        manifest.write_bytes(checksums)
    if manifest.read_bytes() != checksums:
        raise SystemExit("regeneration mismatch: SHA256SUMS")
    if set(DATA.iterdir()) != {DATA / name for name in files}:
        raise SystemExit("unexpected certificate inventory")
    for name, content in files.items():
        if (DATA / name).read_bytes() != content:
            raise SystemExit(f"regeneration mismatch: {name}")
    print(f"regeneration: {len(files)} files and SHA256SUMS identical")


if __name__ == "__main__":
    main()
