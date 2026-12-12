"""Pack native input rows and independent, unbounded integer answers."""

import json
from pathlib import Path
from struct import Struct

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data"
RECORD = Struct("<12Q")
BASE = 1 << 32
MASK = (1 << 64) - 1


def halves(n):
    if not -(1 << 127) <= n < (1 << 127):
        raise OverflowError("signed result outside 128 bits")
    return n & MASK, (n >> 64) & MASK


def fits(d, p, q):
    return max(p, d * q) <= MASK


def pack(inputs):
    a, p1, p2, q1, q2, d = inputs
    p, q = a * p1 + p2, a * q1 + q2
    if not (2 <= d <= 120 and fits(d, p, q)):
        raise OverflowError("invalid native step")
    det, norm = p * q1 - p1 * q, p * p - d * q * q
    # Struct also rejects any negative or oversized unsigned word.
    record = RECORD.pack(*inputs, p, q, *halves(det), *halves(norm))
    small = max(*inputs, p, d * q) < BASE
    return record, small, abs(norm) == 1


def steps(golden):
    path = DATA / ("golden.tsv" if golden else "convergents.tsv")
    with path.open(encoding="ascii") as stream:
        next(stream)
        for line in stream:
            fields = list(map(int, line.split()))
            if golden:
                # The determinant is Cassini's form. Exercise the norm at D=2.
                k, p, q, det = fields[:4]
                d, a, k = 2, 1, k - 1
            else:
                d, k, a, p, q, det, norm = fields
                if p * p - d * q * q != norm:
                    raise ValueError("incorrect certificate norm")
            if k == 0:
                p1, p2, q1, q2 = 1, 0, 0, 1
            if (a * p1 + p2, a * q1 + q2, p * q1 - p1 * q) != (p, q, det):
                raise ValueError("incorrect convergent or determinant")
            if fits(d, p, q):
                yield a, p1, p2, q1, q2, d
            p1, p2, q1, q2 = p, p1, q, q1


def powers(certificates):
    for item in certificates:
        d = item["D"]
        x, y = item["negative"] or item["positive"]
        u, v = 1, 0
        sign = -1 if item["negative"] else 1
        if x < 1 or y < 1:
            raise ValueError("expected a positive generator")
        n = 0
        while True:
            # Express composition as two multiply-adds, extending the stored
            # powers up to the last one in the fixed-width domain.
            p, q = x * u + d * y * v, x * v + y * u
            if not fits(d, p, q):
                break
            if n < len(item["powers"]) and [p, q] != item["powers"][n]:
                raise ValueError("incorrect unit power")
            n += 1
            if p * p - d * q * q != sign**n:
                raise ValueError("invalid unit norm")
            yield x, u, d * y * v, v, y * u, d
            u, v = p, q


def neighbours(certificates):
    for item in certificates:
        d = item["D"]
        x, y = item["positive"]
        for z in (x - 1, x + 1):
            if abs(z * z - d * y * y) == 1:
                raise ValueError("expected a forged solution")
            yield z, 1, 0, 0, y, d


def boundaries():
    # The last pair attains the largest signed 128-bit norm. Splitting
    # opposite operands leaves both signs of the determinant in the corpus.
    for a in (1, 2, BASE - 1, BASE, BASE + 1):
        for p, q, d in ((BASE - 1, BASE, 2), (BASE, BASE - 1, 2),
                        (BASE + 1, BASE + 2, 3), (MASK // 2, MASK // 120, 120),
                        (MASK, MASK // 2, 2)):
            for p1, q1 in ((p // a, q // (2 * a)), (p // (2 * a), q // a)):
                yield a, p1, p - a * p1, q1, q - a * q1, d


def main():
    certificates = json.loads((DATA / "pell.json").read_bytes())
    groups = {"convergents": steps(False), "Cassini": steps(True),
              "forgeries": neighbours(certificates), "boundaries": boundaries(),
              "powers": powers(certificates)}
    narrow, wide = [], []
    units = 0
    for name, rows in groups.items():
        count = 0
        for inputs in rows:
            record, small, unit = pack(inputs)
            (narrow if small else wide).append(record)
            units += unit
            count += 1
        print(f"{name}={count}", end=" ")
    path = ROOT / "build" / "vectors.bin"
    path.parent.mkdir(exist_ok=True)
    path.write_bytes(b"".join(narrow + wide))
    print(f"unit_norms={units} small={len(narrow)} total={len(narrow) + len(wide)}")


if __name__ == "__main__":
    main()
