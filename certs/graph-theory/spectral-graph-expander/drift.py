"""Two precision-loss certificates for repeated adjacency products."""

import argparse
from fractions import Fraction
import json
from pathlib import Path
import struct


DATA = Path(__file__).resolve().parent / "data" / "drift.jsonl"


def measure(width, trajectory):
    """Construct with ordinary floating-point additions on all 32 vertices."""
    binary32 = struct.Struct(">f")

    def single(value):
        return binary32.unpack(binary32.pack(value))[0]

    rounded = single if width == 32 else float
    rows = [[j for j in range(32)
             if i != j and (i // 16 == j // 16 or i % 16 == j % 16)]
            for i in range(32)]

    def step(vector):
        result = []
        for neighbors in rows:
            total = 0.0
            for j in neighbors:
                total = rounded(total + vector[j])
            result.append(rounded(total / 16))
        return result

    def compressed(vector):
        if len(set(vector[:16])) != 1 or len(set(vector[16:])) != 1:
            raise ArithmeticError("inconsistent clique coordinates")
        return [int(v * 2**192) for v in vector[::16]]

    raw = projected = [1.0] * 16 + [-1.0] * 16
    first = last_zero = 0
    for t in range(1, 461):
        raw = step(raw)
        updated = step(projected)
        # The exact mean is identical across vertices. Recast after projection.
        mean = sum(map(Fraction, updated)) / 32
        projected = [rounded(float(Fraction(v) - mean)) for v in updated]
        trajectory.append(compressed(raw) + compressed(projected))
        if sum(map(Fraction, raw)) == 0:
            last_zero = t
        elif not first:
            first = t

    def quotient(vector):
        x = list(map(Fraction, vector))
        norm = sum(v * v for v in x)
        q = sum(x[i] * x[j] for i in range(32) for j in rows[i]) / norm
        return [q.numerator, q.denominator]

    return {"bits": width, "steps": t, "first_drift": first,
            "last_zero_mean": last_zero, "raw": compressed(raw),
            "deflated": compressed(projected), "rayleigh": quotient(raw),
            "deflated_rayleigh": quotient(projected)}


def require(condition, description):
    if not condition:
        raise ValueError(description)


def replay(precision, trajectory):
    """Independent integer simulation. Unit = 2^-192, no float conversion."""
    def quantize(value):
        # Every nonzero result here is normal. Bound both exponents explicitly.
        a = abs(value)
        if a == 0:
            return 0
        exponent = a.bit_length() - 1 - 192
        require(-126 <= exponent <= 126, "outside verified normal range")
        ulp = 1 << (a.bit_length() - precision)
        q, r = divmod(a, ulp)
        if 2 * r > ulp or (2 * r == ulp and q % 2):
            q += 1
        return q * (ulp if value > 0 else -ulp)

    def advance(left, right):
        # First clique sees its partner last, second clique sees it first.
        top, bottom = 0, left
        for _ in range(15):
            top = quantize(top + left)
            bottom = quantize(bottom + right)
        top = quantize(top + right)
        require(top % 16 == bottom % 16 == 0, "inexact walk scaling")
        return quantize(top // 16), quantize(bottom // 16)

    def remove_mean(left, right):
        require((left - right) % 2 == 0, "inexact centering")
        signal = quantize((left - right) // 2)
        require(signal != 0, "lost entire signal")
        return signal, -signal

    def spectral_ratio(left, right):
        # Constant and balanced components belong to eigenvalues 16 and 14.
        dc, ac = (left + right)**2, (left - right)**2
        return Fraction(16 * dc + 14 * ac, dc + ac)

    a = c = 1 << 192
    b = e = -a
    unbalanced = []
    for t in range(1, 461):
        a, b = advance(a, b)
        c, e = remove_mean(*advance(c, e))
        require(spectral_ratio(c, e) == 14, "deflation failed")
        trajectory.append([a, b, c, e])
        unbalanced.append(a != -b)

    raw = spectral_ratio(a, b)
    require(15999 * raw.denominator < 1000 * raw.numerator
            < 16000 * raw.denominator, "no material drift")
    require(spectral_ratio(*remove_mean(a, b)) == 14, "no residual eigensignal")
    return {"bits": {24: 32, 53: 64}[precision], "steps": 460,
            "first_drift": unbalanced.index(True) + 1,
            "last_zero_mean": 460 - unbalanced[::-1].index(False),
            "raw": [a, b], "deflated": [c, e],
            "rayleigh": [raw.numerator, raw.denominator],
            "deflated_rayleigh": [14, 1]}


def encode(records):
    return "".join(json.dumps(row, sort_keys=True, separators=(",", ":")) + "\n"
                   for row in records).encode("ascii")


def verify(content, expected):
    require(content == encode(expected), "drift certificate mismatch")


def mutations(rows, expected):
    count = 0
    for index, row in enumerate(rows):
        for key, value in row.items():
            for pos in range(len(value) if isinstance(value, list) else 1):
                altered = rows.copy()
                altered[index] = row.copy()
                if isinstance(value, list):
                    altered[index][key] = value.copy()
                    altered[index][key][pos] ^= 1
                else:
                    altered[index][key] ^= 1
                try:
                    verify(encode(altered), expected)
                except ValueError:
                    count += 1
                else:
                    raise RuntimeError(f"accepted mutated {key}")
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate", action="store_true")
    args = parser.parse_args()
    if args.generate:
        DATA.write_bytes(encode([measure(32, []), measure(64, [])]))
        return

    simulated, measured = [], []
    expected = [replay(p, simulated) for p in (24, 53)]
    content = DATA.read_bytes()
    verify(content, expected)
    rows = [json.loads(line) for line in content.splitlines()]
    verify(encode([measure(w, measured) for w in (32, 64)]), expected)
    require(simulated == measured, "rounding mismatch during iteration")
    count = mutations(rows, expected)
    print(f"drift PASS records={len(rows)} mutations={count} "
          "15999/1000 < raw < 16, deflated = 14")


if __name__ == "__main__":
    main()
