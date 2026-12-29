#!/usr/bin/env python3
"""Recheck the screening ledger for archived FMMQ1 files against full multiplication."""
import argparse
import csv
import gzip
import hashlib
import io
import json
import math
import subprocess
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
COLUMNS = "format rank branch file bytes sha256 shape missing_A missing_B missing_C equation value".split()


def full_tensor(m, n, p, terms):
    """Use signed integer packing for the entire last edge, in trace order."""
    denominator = math.lcm(*(d for _, d, *_ in terms))
    prepared = []
    bound = denominator
    for num, den, u, v, w in terms:
        scale = num * (denominator // den)
        bound += abs(scale) * math.prod(max(abs(x) for _, x in row) for row in (u, v, w))
        prepared.append((scale, u, v, w))
    # Each residual coefficient has magnitude below 2**bits. Reducing a
    # vanishing packed integer modulo this base and dividing proves all zero.
    bits = bound.bit_length()
    accum = [0] * (m*n*n*p)
    for scale, u, v, w in prepared:
        packed = scale * sum(coeff << (bits * i) for i, coeff in w)
        for i, ui in u:
            start = i*n*p
            x = packed * ui
            for j, vj in v:
                accum[start+j] += x * vj
    for i in range(m):
        for j in range(n):
            for k in range(p):
                accum[(i*n+j)*n*p+j*p+k] -= denominator << (bits * (k*m+i))
    if any(accum):
        raise ValueError("Full multiplication tensor does not match")
    return (m*n*p)**2


def screen(cache, pin, branch, name, contract=False):
    path = f"astra-research/branches/astra-{branch}/{name}"
    url = f"https://raw.githubusercontent.com/{pin['repo']}/{pin['commit']}/{path}"
    local = pin["repo"].split("/")[1] + "_" + path.replace("/", "_")
    if len(local) > 250:
        local = hashlib.sha256(url.encode()).hexdigest()
    dest = cache / local
    if not dest.is_file():
        dest.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(["curl", "-fsSL", "--retry", "2", "-o", dest, url], check=True)
    support = [set(), set(), set()]
    value = Fraction()
    terms = []
    with gzip.open(dest, "rb") as f:
        magic, *header = f.readline().split()
        m, n, p, rank = map(int, header)
        if magic != b"FMMQ1" or min(m, n, p, rank) < 1:
            raise ValueError(name)
        sizes = m*n, n*p, p*m
        for _ in range(rank):
            row = list(map(int, f.readline().split()))
            product, den = row[:2]
            forms = []
            pos = 2
            for h, size in enumerate(sizes):
                length = row[pos]
                end = pos + 1 + 2 * length
                indices = row[pos+1:end:2]
                if not (length > 0 and len(indices) == length and indices == sorted(set(indices))
                        and 0 <= indices[0] <= indices[-1] < size and all(row[pos+2:end:2])):
                    raise ValueError(name)
                support[h].update(indices)
                if contract:
                    forms.append(list(zip(indices, row[pos+2:end:2], strict=True)))
                product *= row[pos+2] if indices[0] == 0 else 0
                pos = end
            if pos != len(row):
                raise ValueError(name)
            if product:
                value += Fraction(product, den)
            if contract:
                terms.append((row[0], den, *forms))
        if f.read().strip():
            raise ValueError(name)
    missing = [size - len(s) for size, s in zip(sizes, support)]
    equation = "0/0/0"
    if any(missing):
        # Complete one missing edge to a triangle. Its required coefficient is 1.
        h = next(q for q, a in enumerate(missing) if a)
        a = min(set(range(sizes[h])) - support[h])
        i = j = k = 0
        if h == 0:
            i, j = divmod(a, n)
        elif h == 1:
            j, k = divmod(a, p)
        else:
            k, i = divmod(a, m)
        equation = f"{i*n+j}/{j*p+k}/{k*m+i}"
        value = 0
    shape = "x".join(map(str, sorted((m, n, p))))
    if contract:
        print(shape, rank, "PASS", full_tensor(m, n, p, terms), name)
    return [shape, rank, branch, name, dest.stat().st_size, hashlib.sha256(dest.read_bytes()).hexdigest(),
            f"{m}x{n}x{p}", *missing, equation, value]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--examples", action="store_true", help="Only the three cubes discussed in the notes")
    mode.add_argument("--full", action="store_true", help="Contract all six unmasked files within the 24 box")
    args = parser.parse_args()
    pins = json.loads((HERE / "pins.json").read_bytes())
    data = gzip.decompress((HERE / "mask-screen.csv.gz").read_bytes()).decode()
    count = 0
    for row in csv.DictReader(io.StringIO(data)):
        if args.examples and row["rank"] not in ("1014", "1756", "2932"):
            continue
        if args.full and (row["value"] != "1" or max(map(int, row["format"].split("x"))) > 24):
            continue
        expected = [row[k] for k in COLUMNS]
        actual = screen(args.cache, pins["Zer0"], row["branch"], row["file"], args.full)
        if list(map(str, actual)) != expected:
            raise ValueError(row["file"])
        count += 1
    if count != (3 if args.examples else 6 if args.full else 485):
        raise ValueError(count)
    print("PASS", count, "screening rows")


if __name__ == "__main__":
    main()
