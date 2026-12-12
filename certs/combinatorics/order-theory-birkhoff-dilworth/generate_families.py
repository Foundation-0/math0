"""Construct Boolean families, rounding examples and failed order axioms."""

import argparse
import json
import math
import struct
from pathlib import Path


def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def candidates(n, banned):
    """Each chosen vertex removes its entire comparability neighbourhood."""
    full = (1 << (1 << n)) - 1

    def extend(family, available):
        yield family
        while available:
            bit = available & -available
            available ^= bit
            yield from extend(family | bit, available & ~banned[bit.bit_length() - 1])

    if n <= 5:
        yield from extend(0, full)
        return

    yield 0
    for rank in range(n + 1):
        yield sum(1 << s for s in range(1 << n) if s.bit_count() == rank)
    for x in range(1 << n):
        yield 1 << x
        for y in range(x + 1, 1 << n):
            if banned[x] & (1 << y):
                continue
            family = (1 << x) | (1 << y)
            yield family
            rest = full & ~(banned[x] | banned[y])
            while rest:
                bit = rest & -rest
                family |= bit
                rest &= ~banned[bit.bit_length() - 1]
            yield family


def families():
    for n in range(2, 7):
        points = range(1 << n)
        banned = [sum(1 << y for y in points if (x & y) in (x, y)) for x in points]
        sizes = [math.comb(n, k) for k in range(n + 1)]
        scale = math.lcm(*sizes)
        full = (1 << (1 << n)) - 1
        # Comparable pairs include controls that pass the numerical bound.
        controls = {3, (1 << 1) | (1 << 3), full}
        for mask in sorted(set(candidates(n, banned)) | controls):
            blocked = 0
            weight = 0
            for x in members(mask):
                blocked |= banned[x]
                weight += scale // sizes[x.bit_count()]
            g = math.gcd(weight, scale)
            yield dict(n=n, mask=mask, antichain=mask not in controls,
                       maximal=mask not in controls and blocked == full,
                       fraction=[weight // g, scale // g], scaled=weight,
                       le=weight <= scale)


def drift():
    def single(x):
        return struct.unpack(">f", struct.pack(">f", x))[0]

    for n, rank, extra in [(5, 2, None), (5, 3, None), (6, 3, None), (17, 8, 511)]:
        size = math.comb(n, rank)
        term = single(1 / size)
        value = 0.0
        for _ in range(size):
            value = single(value + term)
        ratio = [1, 1]
        if extra is not None:
            denominator = math.comb(n, extra.bit_count())
            value = single(value + single(1 / denominator))
            ratio = [denominator + 1, denominator]
        yield dict(n=n, rank=rank, extra=extra, fraction=ratio,
                   term_bits=struct.pack(">f", term).hex(),
                   sum_bits=struct.pack(">f", value).hex())


def invalid():
    yield dict(name="two-cycle", up=[3, 3], antisymmetry=[0, 1], transitivity=None,
               chain=[0, 1], antichain=[0], chains=[[0, 1]], levels=[[0], [1]])
    cycle = [(1 << x) | (1 << ((x + 1) % 5)) for x in range(5)]
    for doubled in (False, True):
        rows = cycle.copy()
        if doubled:
            rows[1] |= 1
        yield dict(name="doubled-edge" if doubled else "five-cycle", up=rows,
                   antisymmetry=[0, 1] if doubled else None, transitivity=[0, 1, 2],
                   chain=[0, 1], antichain=[0, 2], chains=[[0, 1], [2, 3], [4]],
                   levels=[[0, 2], [1, 3], [4]])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    destination = parser.parse_args().directory
    destination.mkdir(parents=True, exist_ok=True)
    for group in (families, drift, invalid):
        path = destination / f"{group.__name__}.jsonl"
        with path.open("w", encoding="ascii", newline="\n") as stream:
            for row in group():
                print(json.dumps(row, sort_keys=True, separators=(",", ":")), file=stream)


if __name__ == "__main__":
    main()
