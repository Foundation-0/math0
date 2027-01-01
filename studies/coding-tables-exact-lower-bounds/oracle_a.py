"""Read binary masks and count bits in the XOR of each pair."""
from itertools import combinations
from pathlib import Path
import sys


def inspect(words, n, size):
    if len(words) != size:
        raise ValueError("number of words")
    bins = [0] * (n + 1)
    for x, y in combinations(words, 2):
        d = (x ^ y).bit_count()
        if d < 10:
            raise ValueError("distance " + str(d))
        bins[d] += 1
    if not bins[10] or sum(bins) != size * (size - 1) // 2:
        raise ValueError("minimum or coverage")
    if any(x.bit_count() != 8 or x < 0 or x >= (1 << n) for x in words):
        raise ValueError("weight or range")
    return [bins[i] for i in (10, 12, 14, 16)]


def attack(words, n, size, partner):
    x, y = words[0], words[partner]
    off = x & ~y
    on = y & ~x
    for mask, want in ((off & -off, 9), ((off & -off) | (on & -on), 8)):
        damaged = words.copy()
        damaged[0] ^= mask
        if (damaged[0] ^ y).bit_count() != want:
            raise RuntimeError("invalid negative control")
        try:
            inspect(damaged, n, size)
        except ValueError as error:
            if str(error) != "distance " + str(want):
                raise
        else:
            raise RuntimeError("accepted a corrupted word")


def main():
    if len(sys.argv) > 2:
        raise SystemExit("expected at most one data directory")
    root = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).parent.joinpath("data")
    for n, m, j in ((57, 2916, 1), (60, 3149, 2)):
        raw = root.joinpath(f"code{n}.txt").read_bytes()
        if len(raw) != (n + 1) * m or not raw.endswith(b"\n"):
            raise ValueError("byte count or final newline")
        rows = raw[:-1].split(b"\n")
        if any(len(s) != n or s.strip(b"01") for s in rows):
            raise ValueError("bad width or digit")
        values = [int(s, 2) for s in rows]
        hist = inspect(values, n, m)
        attack(values, n, m, j)
        print(n, m, 8, 10, sum(hist), *hist, "rejected", 9, 8)


if __name__ == "__main__":
    main()
