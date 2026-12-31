"""Recover the polynomial and check every mixed coefficient of each QC source.
The restricted-model bounds here are separate from the equivalence proof.
"""

from pathlib import Path
import csv
import hashlib
import re

ROOT = Path(__file__).resolve().parent


def check(test, message):
    if not test:
        raise ValueError(message)


def rem(a, p):
    while a.bit_length() >= p.bit_length():
        a ^= p << (a.bit_length() - p.bit_length())
    return a


def gcd(a, b):
    while b:
        a, b = b, rem(a, b)
    return a


def irreducible(f):
    # Any reducible f has an irreducible divisor of degree i <= deg(f)/2.
    power = 2
    for i in range(1, (f.bit_length() - 1) // 2 + 1):
        power = rem(
            sum(((power >> j) & 1) << (2 * j) for j in range(power.bit_length())), f
        )
        if gcd(power ^ 2, f) != 1:
            return False
    return True


def polynomial(path, n):
    # Keep each output wire as a bit set of input coefficients c_i and a_i b_j.
    polys = [1 << i for i in range(n)]
    fourier = set()
    wires = [f"{a}{i}" for a in "abc" for i in range(n)]
    rows = [
        s.split()
        for s in path.read_text().splitlines()
        if s.strip() and not s.startswith("#")
    ]
    check(rows[0] == [".v"] + wires and rows[-1] == ["END"], path)
    for op, *args in rows[rows.index(["BEGIN"]) + 1 : -1]:
        regs = "".join(x[0] for x in args)
        q = [int(x[1:]) for x in args]
        check(all(x in wires for x in args), args)
        if op == "H" and regs == "c":
            fourier.symmetric_difference_update(q)
        elif op == "tof" and regs == "cc" and not fourier:
            polys[q[1]] ^= polys[q[0]]
        elif op in ("Z", "Zd") and regs == "abc" and q[2] in fourier:
            polys[q[2]] ^= 1 << (n + n * q[0] + q[1])
        else:
            raise ValueError((op, args))
    check(not fourier, "open Fourier frame")
    p = (1 << n) | sum((v & 1) << i for i, v in enumerate(polys))
    expected = [v & ((1 << n) - 1) for v in polys]
    for i in range(n):
        for j in range(n):
            col = rem(1 << (i + j), p)
            while col:
                b = col & -col
                expected[b.bit_length() - 1] |= 1 << (n + n * i + j)
                col ^= b
    check(expected == polys, "incorrect multiplication table")
    return p


def main():
    hashes = {
        name: h
        for h, name in (
            s.split() for s in (ROOT / "reference/PINNED").read_text().splitlines()
        )
    }
    with (ROOT / "metrics.tsv").open() as f:
        data = {
            int(m[1]): r
            for r in csv.DictReader(f, delimiter="\t")
            if (m := re.fullmatch(r"gf2\^(\d+)_mult", r["name"]))
        }
    check(len(data) == 12, "coverage")
    print(
        "degree\tmodulus_hex\tfield\tmixed_products_checked\tphase_lower_bound\tT\tdepth_floor_at_T"
    )
    for n, row in sorted(data.items()):
        filename = "qc/" + row["name"] + ".qc"
        path = ROOT / "reference" / filename
        check(
            hashlib.sha256(path.read_bytes()).hexdigest() == hashes[filename], "source"
        )
        p = polynomial(path, n)
        field = irreducible(p)
        check(field == (n != 32), (n, p))
        bound = 6 * n + 1
        if not field:
            check(
                p == 0x1000000AB
                and all(not rem(p, g) for g in [0x55, 7, 11, 0x3D5, 0x154B]),
                "CRT",
            )
            check(all(irreducible(g) for g in [7, 11, 0x3D5, 0x154B]), "CRT fields")
        else:
            # Even extension, dimension 3n+1, distance at least 2n+2.
            d = 2 * n + 2
            length = sum(1 + ((d - 1) >> i) for i in range(3 * n + 1))
            bound = max(bound, length + (length % 2) - 1)
        t, depth = int(row["T"]), int(row["depth"])
        check(bound <= t and depth == (t + 3 * n - 1) // (3 * n), "cost bounds")
        print(n, hex(p), int(field), n * n, bound, t, depth, sep="\t")


if __name__ == "__main__":
    main()
