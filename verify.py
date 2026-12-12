"""Read canonical JSONL, verify all mathematical witnesses, and test rejection."""

import hashlib
import json
import runpy
from functools import partial
from math import isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parent
DATA = ROOT / "data"
FIELDS = runpy.run_path(str(ROOT / "verify_fields.py"))
FACTORS = runpy.run_path(str(ROOT / "verify_factors.py"))


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def exact_types(value):
    if type(value) is dict:
        return all(exact_types(item) for item in value.values())
    if type(value) is list:
        return all(exact_types(item) for item in value)
    return type(value) in (str, int)


def parse(line):
    row = json.loads(line)
    require(type(row) is dict and exact_types(row), "unexpected JSON type")
    canonical = json.dumps(row, sort_keys=True, separators=(",", ":")) + "\n"
    require(canonical.encode("ascii") == line, "noncanonical JSON line")
    return row


def read_data():
    names = ["factors.jsonl", "fields.jsonl", "obstructions.jsonl"]
    require(sorted(f.name for f in DATA.iterdir()) == ["SHA256SUMS", *names], "data inventory")
    checksums = []
    tables = {}
    for name in names:
        raw = (DATA / name).read_bytes()
        checksums.append(f"{hashlib.sha256(raw).hexdigest()}  data/{name}\n")
        tables[name] = [parse(line) for line in raw.splitlines(keepends=True)]
    require((DATA / "SHA256SUMS").read_bytes() == "".join(checksums).encode("ascii"),
            "data manifest mismatch")
    return tables["fields.jsonl"], tables["factors.jsonl"], tables["obstructions.jsonl"]


def prime(x):
    return x > 1 and all(x % d for d in range(2, isqrt(x) + 1))


def verify_obstructions(rows):
    cases = ([("order", q) for q in (6, 10, 12, 14, 15)]
             + [("composite", m) for m in (4, 6, 8, 9, 10, 15)]
             + [("prime", p) for p in (2, 3, 5, 7)])
    require(len(rows) == len(cases), "obstruction count")
    for row, (kind, n) in zip(rows, cases):
        require(row["kind"] == kind, "obstruction order")
        if kind == "order":
            require(row.keys() == {"kind", "q", "primes", "zero_divisors", "bezout"}
                    and row["q"] == n, "order schema")
            r, s = row["primes"]
            require(r < s and prime(r) and prime(s) and n % r == n % s == 0,
                    "need two different prime divisors")
            # Cauchy gives nonzero elements killed by r and s respectively.
            # Both r and s annihilate their product, hence so does 1.
            u, v = row["bezout"]
            require(u * r + v * s == 1, "coprime annihilators")
            a, b = row["zero_divisors"]
            require(0 < a < n and 0 < b < n and a * b % n == 0, "zero divisors")
        elif kind == "composite":
            require(row.keys() == {"kind", "m", "pair", "lhs", "rhs"} and row["m"] == n
                    and not prime(n), "composite schema")
            a, b = row["pair"]
            require(0 < a <= b < n, "residue range")
            lhs = (a + b)**n % n
            rhs = (pow(a, n, n) + pow(b, n, n)) % n
            require(lhs == row["lhs"] and rhs == row["rhs"] and lhs != rhs, "power defect")
        else:
            require(row.keys() == {"kind", "p", "binomial", "integer_defect"}
                    and row["p"] == n and prime(n), "prime schema")
            pascal = [1]
            for _ in range(n):
                pascal = [a + b for a, b in zip([0] + pascal, pascal + [0])]
            require(row["binomial"] == pascal[1:-1] and all(k % n == 0 for k in pascal[1:-1]),
                    "interior binomial coefficients")
            require(0 < row["integer_defect"] == sum(pascal[1:-1]) == (1 + 1)**n - 1**n - 1**n,
                    "characteristic zero")
    return dict(orders=5, composite_defects=6, prime_rows=4, integer_defects=4)


def reject(function, value, label):
    try:
        function(value)
    except ValueError:
        return
    raise ValueError(f"mutation survived: {label}")


def leaves(container):
    for key in (container if type(container) is dict else range(len(container))):
        if type(container[key]) in (dict, list):
            yield from leaves(container[key])
        else:
            yield container, key


def sweep(row, check, modulus=None):
    """Bypass hashes. Perturb every scalar once and invoke the actual verifier."""
    count = 0
    for container, key in leaves(row):
        old = container[key]
        if type(old) is str:
            new = old + "!"
        elif modulus and container is not row:
            new = (old + 1) % modulus
        else:
            new = old + 1
        try:
            container[key] = new
            reject(check, row, f"leaf {count} ({old} -> {new})")
        finally:
            container[key] = old
        count += 1
    return count


def mutation_tests(fields, factors, obstructions):
    tests = 0
    for line in (b'{"a":true}\n', b'{"a":0.0}\n', b'{"a":1,"a":1}\n',
                 b'{"a":NaN}\n', b'{"a":1}', b'{"a":1}\n\n'):
        reject(parse, line, "encoding")
        tests += 1
    for check, rows in ((FIELDS["verify"], fields), (FACTORS["verify"], factors),
                        (verify_obstructions, obstructions)):
        for altered in (rows[:-1], rows + rows[:1], [rows[1], rows[1], *rows[2:]]):
            reject(check, altered, "coverage")
            tests += 1

    for row in fields:
        check = partial(FIELDS["check_row"], p=row["p"], n=row["n"])
        tests += sweep(row, check)
    for row in factors:
        check = partial(FACTORS["check_row"], p=row["p"], kind=row["kind"], index=row["index"])
        tests += sweep(row, check, row["p"])
    for row in obstructions:
        tests += sweep(row, lambda _: verify_obstructions(obstructions))
    return tests


def main():
    fields, factors, obstructions = read_data()
    print("Field certificates", FIELDS["verify"](fields))
    print("Berlekamp certificates", FACTORS["verify"](factors))
    print("Full Berlekamp grid", FACTORS["verify_grid"](fields))
    print("Obstructions", verify_obstructions(obstructions))
    print("Python mutations rejected", mutation_tests(fields, factors, obstructions))


if __name__ == "__main__":
    main()
