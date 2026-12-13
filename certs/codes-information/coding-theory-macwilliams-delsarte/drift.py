"""Reproducible binary64 failures of valid, integer-scaled LP inequalities."""
from math import comb
from fractions import Fraction
import sys


def _binary64(n, i, j):
    # Each exact binomial product is rounded once. Add in increasing r.
    acc = 0.0
    for r in range(j + 1):
        term = comb(i, r) * comb(n - i, j - r)
        acc += float(-term if r % 2 else term)
    return acc


def _dot(a, b):
    # Keep the operation order independent of compensated sum implementations.
    total = 0.0
    for x, y in zip(a, b):
        total += float(x) * float(y)
    return total


def build(matrix):
    rows = []
    for n in range(48, 65):
        K = matrix(n, 2)
        indices = range(n + 1)
        columns = [[_binary64(n, i, j) for j in indices] for i in indices]
        # The autocorrelation of a radius-t ball vanishes beyond 2t.
        t = 2 if n == 48 else 3
        scaled = [sum(row[j] for row in K[:t+1])**2 for j in indices]
        positive, i = max((_dot(scaled, columns[x]), x) for x in range(2*t+1, n+1))
        # Off-diagonal error in K^2. Scan all off-diagonal entries.
        residual, r, s = max((abs(_dot(row, col)), r, s)
                             for r, row in enumerate(zip(*columns))
                             for s, col in enumerate(columns) if r != s)
        delta, u, v = max((abs(int(columns[a][b])-K[b][a]), a, b)
                          for a in range(1, n) for b in range(1, n))
        entry = (dict(i=u, j=v, exact=K[v][u], binary64=columns[u][v].hex())
                 if delta else None)
        rows.append(dict(n=n, q=2, t=t, d=2*t+1, i=i, scaled=scaled, entry=entry,
                         exact=0, binary64=positive.hex(), r=r, s=s,
                         involution_error=residual.hex(),
                         rounded_entries=sum(x != K[j][a] for a, col in enumerate(columns)
                                             for j, x in enumerate(col))))
    return rows


def _round(x):
    """Round an integer to 53 significant bits, breaking halfway ties to even."""
    if x.bit_length() <= 53:
        return x
    unit = 1 << (x.bit_length() - 53)
    a, b = divmod(x, unit)
    return (a + int(2*b > unit or (2*b == unit and a % 2))) * unit


def _replay(n):
    # Independently construct Pascal rows and convolve them, with integer
    # emulation of the rounding of each binary64 term and partial sum.
    pascal = [[1]]
    for _ in range(n):
        prev = pascal[-1]
        pascal.append([1] + [a+b for a, b in zip(prev, prev[1:])] + [1])
    table = [[0]*(n+1) for _ in range(n+1)]
    for i in range(n+1):
        for a, x in enumerate(pascal[i]):
            for b, y in enumerate(pascal[n-i]):
                term = _round((-x if a % 2 else x)*y)
                table[a+b][i] = _round(table[a+b][i] + term)
    return table


def _product(vector, column):
    total = 0
    for x, y in zip(vector, column, strict=True):
        total = _round(total + _round(_round(x)*_round(y)))
    return total


def verify(rows, matrix):
    if (sys.float_info.radix, sys.float_info.mant_dig, sys.float_info.rounds) != (2, 53, 1):
        raise ValueError("binary64 with round-to-nearest required")
    if [row["n"] for row in rows] != list(range(48, 65)):
        raise ValueError("missing drift case")
    for row in rows:
        n, t, i = row["n"], row["t"], row["i"]
        r, s, coeff = row["r"], row["s"], row["scaled"]
        size = sum(comb(n, h) for h in range(t+1))
        K = matrix(n, 2)
        indices = range(n + 1)
        if not (row["q"] == 2 and row["d"] == 2*t+1 <= i <= n
                and r in indices and s in indices and r != s):
            raise ValueError("invalid indices")
        if len(coeff) != n+1 or coeff[0] != size**2 or min(coeff) < 0:
            raise ValueError("invalid scaling")
        values = [sum(a*b for a, b in zip(coeff, col)) for col in zip(*K)]
        if (Fraction(values[0], coeff[0]) != Fraction(2**n, size)
                or any(values[2*t+1:]) or values[i] != row["exact"]):
            raise ValueError("exact ball witness")
        replay = _replay(n)
        if sum(K[b][a] != replay[b][a] for a in indices for b in indices) != row["rounded_entries"]:
            raise ValueError("wrong table error count")
        entry = row["entry"]
        if entry is not None:
            a, b = entry["i"], entry["j"]
            if not (0 < a < n and 0 < b < n and entry["exact"] == K[b][a]
                    and float.fromhex(entry["binary64"]) == replay[b][a] != K[b][a]):
                raise ValueError("incorrect alternating sum")
        elif any(K[b][1:n] != replay[b][1:n] for b in range(1, n)):
            raise ValueError("missing alternating sum")
        observed = _product(coeff, [poly[i] for poly in replay])
        if observed <= 0 or observed != float.fromhex(row["binary64"]):
            raise ValueError("no false positive")
        error = abs(_product(replay[r], [poly[s] for poly in replay]))
        if error == 0 or error != float.fromhex(row["involution_error"]):
            raise ValueError("no involution error")
        if sum(K[r][j]*K[j][s] for j in indices) != 0:
            raise ValueError("exact involution failed")


def mutations(rows, matrix):
    count = 0
    for key, value in (("binary64", "0x0.0p+0"), ("exact", 1), ("i", 0),
                       ("involution_error", "0x0.0p+0"), ("d", 2), ("rounded_entries", -1),
                       ("entry", {"i": 0, "j": 0})):
        try:
            verify([dict(rows[0], **{key: value}), *rows[1:]], matrix)
        except ValueError:
            count += 1
        else:
            raise ValueError("accepted corrupt drift witness")
    return count
