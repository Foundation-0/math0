"""Test agreement multiplicity from raw permutations, without field arithmetic."""
import struct
import sys
from math import isqrt
from pathlib import Path

LENGTHS = (85, 259, 260, 261, 262, 363, 364, 365, 366, 369, 370, *range(531, 541))


def verify(path):
    n = int(path.stem)
    q = isqrt(n)
    m = (q - 1) * (q*q - 1) + n - q*q
    raw = path.read_bytes()
    if n not in LENGTHS or len(raw) != 6 + 2*n*m or raw[:6] != struct.pack("<3H", n, n-1, m):
        raise ValueError("dimensions")
    symbols = set(range(n))
    columns = [[0]*n for _ in symbols]
    found = False
    size = 0
    # Each bit names one earlier row. A second hit means two equal columns.
    for values in struct.iter_unpack(f"<{n}H", memoryview(raw)[6:]):
        if set(values) != symbols:
            raise ValueError("not a permutation")
        flag = 1 << size
        overlap = 0
        for table, value in zip(columns, values):
            prior = table[value]
            if prior & overlap:
                raise ValueError("repeated agreement")
            overlap |= prior
            table[value] = flag | prior
        if overlap:
            found = True
        size += 1
    if size != m or not found:
        raise ValueError("size or exact distance")
    print(n, n-1, size, size*(size-1)//2, flush=True)


if __name__ == "__main__":
    for item in sys.argv[1:] or [f"arrays/{k}.pa" for k in LENGTHS]:
        verify(Path(item))
