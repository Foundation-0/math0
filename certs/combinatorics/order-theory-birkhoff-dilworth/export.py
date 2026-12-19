"""Flatten checked JSON records for the independent native reader."""

import json
from pathlib import Path


DATA = Path(__file__).with_name("data")


def mask(block):
    return sum(1 << x for x in block)


def write_order(row):
    n = len(row["labels"])
    print(n, row["width"], row["height"])
    print(*row["up"])
    print(*row["covers"])
    print(mask(row["antichain"]), *map(mask, row["chains"]))
    print(mask(row["chain"]), *map(mask, row["levels"]))
    lat = row["lattice"]
    print(int(lat is not None))
    if lat is None:
        return
    print(int(lat["distributive"]))
    for table in (lat["meet"], lat["join"]):
        for line in table:
            print(*line)
    irr = lat["irr"]
    print(len(irr))
    for p in irr:
        print(mask(i for i, q in enumerate(irr) if row["up"][q] >> p & 1))
    print(len(lat["ideals"]), *lat["ideals"])


def main():
    orders = (DATA / "orders.jsonl").read_bytes().splitlines()
    print(len(orders))
    for record in orders:
        write_order(json.loads(record))
    families = (DATA / "families.jsonl").read_bytes().splitlines()
    print(len(families))
    for record in families:
        row = json.loads(record)
        print(row["n"], row["mask"], row["scaled"], int(row["le"]))


if __name__ == "__main__":
    main()
