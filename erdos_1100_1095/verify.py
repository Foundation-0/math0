"""Verify the certificate, independent calculations and rejection tests."""

import argparse
from copy import deepcopy
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parent
CERT = ROOT / "certificate.json"
FACTORS = [[2], [2, 3], [2, 3, 5], [2, 3, 5, 7], [2, 5, 7, 11, 19],
           [3, 5, 13, 19, 29, 41], [5, 11, 19, 127, 409, 863, 1259],
           [11, 19, 47, 61, 131, 353, 1613, 1951]]
SCORES = [1, 2, 4, 7, 13, 22, 38, 62]
CUTS = [15, 33, 61, 83]
CENSUS = [1, 1, 2, 14, 546, 173588, 618686010]
SEARCH = [29266047, 17468655344, 128]
ORDERS_DIGEST = "db802e9329e364c2ebaea7b306d5101f2821544e9a818d9332f05ac07a9c32ab"


def load(name):
    return runpy.run_path(str(ROOT / (name + ".py")))


def canonical(obj):
    return (json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False)
            + "\n").encode("ascii")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def reject_number(value):
    raise ValueError("nonintegral number " + value)


def decode(raw):
    data = json.loads(raw, parse_float=reject_number, parse_constant=reject_number)
    require(canonical(data) == raw, "noncanonical encoding or repeated key")
    return data


def examples():
    rows = []
    for factors, goal in zip(FACTORS, SCORES):
        sums = [(1, 0)]
        for i, p in enumerate(factors):
            require(p > 1 and all(p % t for t in range(2, isqrt(p)+1)), "not prime")
            sums += [(d*p, a | (1 << i)) for d, a in sums]
        sums.sort()
        require(len(set(d for d, _ in sums)) == len(sums), "repeated divisor")
        score = sum(not (a & b) for (_, a), (_, b) in zip(sums, sums[1:]))
        require(score == goal, "lower bound")
        rows.append([factors.copy(), sums[-1][0], score])
    return rows


def from_transcript(raw):
    rows = [list(map(int, line.split())) for line in raw.splitlines()]
    return dict(examples=examples(), cuts=CUTS.copy(), levels=rows[:7],
                search=rows[7], orders=[bytes(row).hex() for row in rows[8:]])


def chambers(data):
    require(type(data) is dict and set(data) ==
            {"cuts", "examples", "levels", "search", "orders"}, "chamber fields")
    require(canonical(data["examples"]) == canonical(examples()), "divisors")
    levels = [list(row) for row in zip(CENSUS, SCORES)]
    require(canonical(data["levels"]) == canonical(levels), "level count")
    require(canonical(data["cuts"]) == canonical(CUTS), "wrong cuts")
    require(canonical(data["search"]) == canonical(SEARCH), "search totals")
    lines = data["orders"]
    require(type(lines) is list and all(type(line) is str for line in lines)
            and len(lines) == SEARCH[2] and sorted(set(lines)) == lines, "survivor set")
    for line in lines:
        a = list(bytes.fromhex(line))
        require(len(a) == 128 and bytes(a).hex() == line, "prefix length")
        order = a + [255-x for x in reversed(a)]
        require(sorted(order) == list(range(256)), "invalid order")
        require(sum(x & y == 0 for x, y in zip(order, order[1:])) == 63, "wrong score")
        for i in range(8):
            net = sum(((a[t+1] >> i) & 1) - ((a[t] >> i) & 1) for t in data["cuts"])
            require(net == 0, "infeasibility certificate")
    require(sha256(canonical(lines)).hexdigest() == ORDERS_DIGEST, "different survivors")
    return 7 + 11*len(lines)


def mutate(data, check, paths):
    killed = 0
    for path in paths:
        variant = deepcopy(data)
        target = variant
        for part in path[:-1]:
            target = target[part]
        key = path[-1]
        old = target[key]
        target[key] = old+1 if type(old) is int else "00"+old
        try:
            check(variant)
        except ValueError:
            killed += 1
        else:
            raise ValueError(f"surviving mutation at {path}")
    return killed


def mutations(data, carry, family):
    total = mutate(data["chambers"], chambers, [
        ("cuts", 2), ("orders", 0), ("orders", 127), ("examples", 7, 0, 1),
        ("examples", 7, 1), ("examples", 6, 2), ("levels", 5, 0), ("levels", 6, 1),
        ("search", 0), ("search", 1), ("search", 2)])
    total += mutate(data["carry"], carry, [
        ("minima", 0), ("minima", 63), ("jumps", 6, 1), ("jumps", 20, 2),
        ("saving", 1), ("sieves", 8, 3), ("sieves", 11, 4)])
    total += mutate(data["family"], family, [
        ("primary", 0), ("secondary", 2), ("scale",), ("corrections", 0),
        ("multiplicities", 3), ("counts", 9)])
    for bad in (b'{"a":1,"a":1}\n', b'[0.5]\n', b'[NaN]\n'):
        try:
            decode(bad)
        except ValueError:
            total += 1
        else:
            raise ValueError("bad encoding accepted")
    return total


def main():
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--full", action="store_true", help="rerun the complete search")
    mode.add_argument("--transcript", type=Path, help="compare a previous search output")
    parser.add_argument("--scalar", action="store_true", help="use the scalar recurrence for --full")
    parser.add_argument("--save-transcript", type=Path, help="save the verified --full search output")
    args = parser.parse_args()
    if (args.scalar or args.save_transcript) and not args.full:
        parser.error("--scalar and --save-transcript require --full")
    raw = CERT.read_bytes()
    data = decode(raw)
    require(set(data) == {"chambers", "carry", "family"}, "schema")
    count = chambers(data["chambers"])
    carry, family = load("carry")["verify"], load("fibonacci")["verify"]
    carry(data["carry"])
    family(data["family"])
    cross = load("independent_orders")["check"]() + load("independent")["check"](data)
    killed = mutations(data, carry, family)
    require(killed == 27, "mutation inventory")
    source_kills = load("mutations")["check"](data)
    require(source_kills == 25, "source mutation inventory")
    if args.full or args.transcript:
        if args.full:
            print("Full search:", "scalar" if args.scalar else "native", flush=True)
            log = load("replay")["search"](scalar=args.scalar)
        else:
            log = args.transcript.read_bytes()
        require(canonical(from_transcript(log)) == canonical(data["chambers"]), "search mismatch")
        if args.save_transcript:
            args.save_transcript.write_bytes(log)
        print("Search transcript verified", sha256(log).hexdigest())
        print("G(8) =", SCORES[-1], "with", SEARCH[-1], "score-63 refutations")
    print("PASS", count+2+cross+killed+source_kills, "checks including", cross, "independent and",
          killed, "data mutations and", source_kills, "source mutations")
    print("SHA256", sha256(raw).hexdigest())


if __name__ == "__main__":
    main()
