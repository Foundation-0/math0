#!/usr/bin/env python3
"""Independent exact verifier. Uses no search, catalog or constructor modules."""

import csv
import gzip
import hashlib
import json
import math
import re
import sys
from collections import Counter
from copy import deepcopy
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent


class Invalid(ValueError):
    pass


def require(condition, reason):
    if not condition:
        raise Invalid(reason)


def reject(token):
    raise Invalid("forbidden numeric token " + token)


def unique(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate JSON key")
    return obj


def load(path):
    return json.loads(
        gzip.decompress(path.read_bytes()),
        parse_float=reject,
        parse_constant=reject,
        object_pairs_hook=unique,
    )


def parse(row, width, field):
    require(type(row) is list and 0 < len(row) <= width, "empty or overfull factor")
    last = -1
    den = 1
    vals = []
    for pair in row:
        require(type(pair) is list and len(pair) == 2, "entry pair")
        i, x = pair
        require(type(i) is int and last < i < width, "coordinate order or range")
        last = i
        if type(x) is int:
            require(x != 0, "explicit zero")
            if field == "T":
                require(abs(x) == 1, "not ternary")
            if field == "F2":
                require(x == 1, "noncanonical binary value")
        else:
            require(
                field == "Q"
                and type(x) is str
                and re.fullmatch(r"-?[1-9][0-9]*/[1-9][0-9]*", x),
                "coefficient domain",
            )
            x0 = Fraction(x)
            require(str(x0) == x and x0.denominator > 1, "unreduced fraction")
            x = x0
            den = math.lcm(den, x.denominator)
        vals.append((i, x))
    if den > 1:
        vals = [(i, x.numerator * (den // x.denominator)) for i, x in vals]
    return den, vals


def verify(obj):
    require(
        type(obj) is dict and set(obj) == {"rank", "shape", "field", "terms"}, "schema"
    )
    dims, rank, field, terms = (obj[k] for k in ("shape", "rank", "field", "terms"))
    require(
        type(dims) is list
        and len(dims) == 3
        and all(type(x) is int and 1 <= x <= 24 for x in dims),
        "shape",
    )
    n, m, p = dims
    require(
        type(rank) is int
        and 0 < rank <= n * m * p
        and type(terms) is list
        and rank == len(terms),
        "term count",
    )
    require(field in ("Q", "T", "Z", "F2"), "unsupported domain")
    widths = n * m, m * p, n * p
    parsed = []
    D = 1
    nnz = [0, 0, 0]
    fingerprints = set()
    for t in terms:
        require(type(t) is list and len(t) == 3, "triple")
        rows = []
        divisor = 1
        for mode in range(3):
            d, v = parse(t[mode], widths[mode], field)
            nnz[mode] += len(v)
            rows.append(v)
            divisor *= d
        D = math.lcm(D, divisor)
        key = divisor, tuple(tuple(v) for v in rows)
        require(key not in fingerprints, "duplicate summand")
        fingerprints.add(key)
        parsed.append((divisor, *rows))

    # Each (U index, V index) has a vector of n*p coefficients. In characteristic
    # zero evaluate that vector as an integer polynomial at 2^bits. Every residual
    # coefficient has absolute value < 2^bits. Thus the first nonzero coefficient,
    # after factoring out its power of the radix, cannot be 0 modulo the radix.
    # In F2 use one bit per coefficient, and XOR, with no integer carries.
    binary = field == "F2"
    if binary:
        bits = 1
    else:
        bound = D + sum(
            (D // d) * math.prod(max(abs(x) for _, x in row) for row in rows)
            for d, *rows in parsed
        )
        bits = bound.bit_length()
    by_input = [[] for _ in range(n * m)]
    for d, left, right, output in parsed:
        word = sum(x << (bits * o) for o, x in output) * (D // d)
        for u, x in left:
            by_input[u].append((right, word * x))
    for u, factors in enumerate(by_input):
        row = [0] * (m * p)
        if binary:
            for right, code in factors:
                for v, _ in right:
                    row[v] ^= code
        else:
            for right, code in factors:
                for v, x in right:
                    row[v] += x * code
        i, k = divmod(u, m)
        for v, actual in enumerate(row):
            h, j = divmod(v, p)
            expected = (D << (bits * (i * p + j))) if k == h else 0
            if actual != expected:
                raise Invalid(
                    f"tensor mismatch on ordered inputs A[{i},{k}] B[{h},{j}]"
                )
    return (n * m * p) ** 2, D, bits, sum(nnz), sum(nnz) - 2 * rank - n * p


def mutations(seeds):
    """Pass altered objects directly to the algebra checker, bypassing file receipts."""
    cases = []

    def change(label, kind="T"):
        obj = deepcopy(seeds[kind])
        cases.append((label, obj))
        return obj

    obj = change("delete product and relabel")
    obj["terms"].pop()
    obj["rank"] -= 1
    change("false count")["rank"] += 1
    for mode in range(3):
        change(f"negate coefficient on edge {mode}")["terms"][0][mode][0][1] *= -1
    obj = change("duplicate product at fixed count")
    obj["terms"][0] = obj["terms"][1]
    obj = change("wrong W convention")
    n, _, p = obj["shape"]
    for t in obj["terms"]:
        t[2] = sorted([[i % n * p + i // n, x] for i, x in t[2]])
    obj = change("transpose first input")
    n, m, _ = obj["shape"]
    for t in obj["terms"]:
        t[0] = sorted([[i % m * n + i // m, x] for i, x in t[0]])
    obj = change("wrong field F2 to Z", "F2")
    obj["field"] = "Z"
    obj = change("toggle binary bit", "F2")
    next(t[1] for t in obj["terms"] if len(t[1]) > 1).pop()
    obj = change("rational to Z", "Q")
    obj["field"] = "Z"
    obj = change("change denominator", "Q")
    a = next(a for t in obj["terms"] for r in t for a in r if type(a[1]) is str)
    a[1] = str(Fraction(a[1]) / 2)
    change("zero denominator", "Q")["terms"][0][0][0][1] = "1/0"
    change("nonreduced", "Q")["terms"][0][0][0][1] = "2/4"
    change("illegal ternary")["terms"][0][0][0][1] = 2
    change("binary sign", "F2")["terms"][0][0][0][1] = -1
    change("explicit zero")["terms"][0][0][0][1] = 0
    change("boolean")["terms"][0][0][0][1] = True
    change("bad coordinate")["terms"][0][0][0][0] = -1
    change("empty factor")["terms"][0][1] = []
    obj = change("duplicate coordinate")
    obj["terms"][0][1].insert(0, obj["terms"][0][1][0])
    for name, obj in cases:
        try:
            verify(obj)
        except Invalid:
            continue
        raise Invalid("mutation accepted: " + name)
    for text in ['{"rank":2,"rank":1}', '{"rank":1.0}', '{"rank":NaN}']:
        try:
            json.loads(
                text,
                parse_float=reject,
                parse_constant=reject,
                object_pairs_hook=unique,
            )
        except Invalid:
            continue
        raise Invalid("malformed JSON accepted")
    return len(cases) + 3


def main():
    if len(sys.argv) > 1:
        for path in sys.argv[1:]:
            print(path, verify(load(Path(path))))
        return
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(
        [
            "file",
            "domain",
            "rank",
            "entries",
            "scale",
            "bits",
            "nnz",
            "direct_adds",
            "sha256",
        ]
    )
    counts, examples = Counter(), {}
    total = 0
    base = HERE / "schemes"
    files = sorted(base.glob("*.json.gz"))
    require(files, "empty directory")
    control = []
    index = HERE / "results" / "inventory.csv"
    with index.open() as f:
        expected = {r["file"]: r["sha256"] for r in csv.DictReader(f)}
    require(
        {str(p.relative_to(HERE)) for p in files} == set(expected), "inventory mismatch"
    )
    for path in files + [
        HERE / "frontier_a" / f"{kind}.json.gz" for kind in ("before", "after")
    ]:
        obj = load(path)
        result = verify(obj)
        d, r = obj["field"], obj["rank"]
        if path.parent == base:
            fmt = "x".join(map(str, obj["shape"]))
            require(path.name == f"{fmt}_{d}_r{r}.json.gz", "file metadata")
            require(
                hashlib.sha256(path.read_bytes()).hexdigest()
                == expected[str(path.relative_to(HERE))],
                "inventory digest",
            )
            counts[d] += 1
            total += result[0]
        else:
            control.append((obj["shape"], d, r, result[3], result[4]))
        if d not in examples or r < examples[d]["rank"]:
            examples[d] = obj
        writer.writerow(
            [
                path.relative_to(HERE),
                d,
                r,
                *result,
                hashlib.sha256(path.read_bytes()).hexdigest(),
            ]
        )
    require(
        control
        == [([5, 5, 6], "T", 110, 1442, 1192), ([5, 5, 6], "T", 110, 1224, 974)],
        "addition counts",
    )
    rejected = mutations(examples)
    print(
        "PASS",
        len(files),
        "rank files",
        dict(sorted(counts.items())),
        total,
        "rank tensor entries",
        "plus 2 controls with",
        2 * 150**2,
        "entries",
        f"{rejected}/{rejected} rejected",
        file=sys.stderr,
    )


if __name__ == "__main__":
    main()
