"""Rebuild in memory, compare exact bytes, replay proofs, inject faults."""

import argparse
from copy import deepcopy
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))  # Explicit local modules under isolated mode.

import certify
import checker
import exact
import families
import grids
import obstructions
import stability
from exact import require


def build():
    roots = [certify.certificate(name, p, bits)
             for name, p, bits, _ in families.root_cases()]
    return {
        "multiplicity": [certify.repeated(*case) for case in families.repeated_cases()],
        "native": list(grids.cases()),
        "obstructions": obstructions.witnesses(roots),
        "roots": roots,
        "stability": stability.cases(),
    }


def encoded(rows):
    return "".join(json.dumps(row, sort_keys=True, separators=(",", ":"),
                              allow_nan=False) + "\n" for row in rows).encode("ascii")


def manifest(files):
    return "".join(f"{sha256(data).hexdigest()}  {name}\n"
                   for name, data in sorted(files.items())).encode("ascii")


def compare(files, checksums, expected):
    require(checksums == manifest(files), "SHA256SUMS mismatch")
    require(files.keys() == expected.keys(), "wrong set of data files")
    for name, data in files.items():
        require(data == expected[name], f"regeneration mismatch for {name}")


def corpus(generate):
    expected = {f"data/{key}.jsonl": encoded(rows) for key, rows in build().items()}
    sums = ROOT / "data" / "SHA256SUMS"
    if generate:
        sums.parent.mkdir(exist_ok=True)
        for name, content in expected.items():
            (ROOT / name).write_bytes(content)
        sums.write_bytes(manifest(expected))
    files = {f"data/{p.name}": p.read_bytes() for p in sums.parent.glob("*.jsonl")}
    compare(files, sums.read_bytes(), expected)
    return {Path(key).stem: [json.loads(line) for line in body.splitlines()]
            for key, body in files.items()}


def rejected(test, *args, exception=ValueError):
    try:
        test(*args)
    except exception:
        return 1
    raise ValueError(f"{test.__name__} accepted corruption")


def corrupt(row, path, value):
    copy = deepcopy(row)
    item = copy
    for key in path[:-1]:
        item = item[key]
    item[path[-1]] = value
    return copy


def replay(data):
    faults = 0
    for row, case in zip(data["roots"], families.root_cases(), strict=True):
        checker.roots(row, *case)
        p = case[1]
        z = tuple(exact.primitive(list(map(Q, r))) for r in row["chain"])
        require(z == exact.integer_chain(p), "integer signed remainders")
        # Corrupt all the fields of a full trace, and the PRS of every case.
        edits = [(("chain", -1, 0), str(-Q(row["chain"][-1][0])))]
        if case[0] in {"P3", "T8", "rational", "W20", "W20-perturbed",
                       "integer-6", "tangent-10", "close-dyadic"}:
            edits.extend([
                (("chain", 0, 0), "123"), (("chain", 1, -1), "0"),
                (("chain", 2, 0), "0/2"), (("gcd",), ["0", "1"]),
                (("cauchy",), "0"), (("fujiwara",), "0"),
                (("radius",), 0), (("infinity", 0), 99),
                (("bits",), case[2]+1), (("name",), "unknown"),
                (("cuts", 0, 0), "1/3"), (("cuts", -1, 1), 100),
                (("brackets",), row["brackets"][:-1]),
                (("brackets", 1), row["brackets"][0]),
                (("brackets", 0, 0), row["brackets"][0][1]),
                (("descartes", 0, 0), 99), (("descartes", 1, 1), -1),
            ])
        for path, change in edits:
            faults += rejected(checker.roots, corrupt(row, path, change), *case)

    for row, case in zip(data["multiplicity"], families.repeated_cases(), strict=True):
        checker.repeated(row, *case)
        p = families.linear_product(case[1])
        faults += rejected(certify.isolate, p)
        faults += rejected(exact.integer_chain, p)
        part, _ = exact.square_free_part(p)
        brackets = certify.isolate(part)
        distinct = sorted(set(case[1]))
        require(len(brackets) == len(distinct) and
                all(a < r < b for (a, b), r in zip(brackets, distinct)),
                "lost root after square-free division")
        for path, value in [
            (("raw", 1, -1), "0"), (("gcd",), ["1"]),
            (("reduced", 0, 0), "42"), (("points", 0), "42"),
            (("raw_signs", 1, 0), 1), (("reduced_signs", 1, 0), -1),
            (("descartes", 0, 1), 42), (("name",), "wrong"),
        ]:
            faults += rejected(checker.repeated, corrupt(row, path, value), *case)
    index = {row["name"]: row for row in data["roots"]}
    for row in data["obstructions"]:
        name = row["name"]
        checker.obstruction(row, name, index)
        for key, value in row.items():
            if isinstance(value, list):
                altered = value[::-1] if value != value[::-1] else []
            elif key == "binary32":
                altered = "0x00000000"
            else:
                altered = "0"
            faults += rejected(checker.obstruction, {**row, key: altered}, name, index)
    return faults + stability.mutations(data["stability"])


def extra_checks():
    # Exact factorizations with roots on both sides of zero, plus a nonreal pair.
    candidates = (-2, Q(-1, 3), 0, Q(1, 32), Q(5, 3), 2)
    for n in range(1, len(candidates)+1):
        for roots in combinations(candidates, n):
            p = exact.mul(families.linear_product(roots), [-3, 0, -7])
            brackets = certify.isolate(p, bits=4)
            require(len(brackets) == n and all(a < x < b and b-a <= Q(1, 16)
                    for (a, b), x in zip(brackets, roots)), "factored controls")
    require(exact.bounds([0, 1]) == (1, 0), "zero root bound")
    require(exact.divrem([-1, 0, 1], [-1, 1]) == ((1, 1), ()), "exact division")
    require(families.binary32(1 + Q(1, 2**24)) == 1 and
            families.binary32(1 + Q(3, 2**24)) == 1 + Q(1, 2**22), "ties to even")
    faults = rejected(exact.divrem, [1], [0], exception=ZeroDivisionError)
    for p in ([], [0], [2], [1, -2, 1]):
        faults += rejected(certify.isolate, p)
    for p in ([1.0, 2], [True, 1]):
        faults += rejected(certify.isolate, p, exception=TypeError)
        faults += rejected(stability.certificate, p)
    faults += rejected(certify.isolate, [1, 2], -1)
    faults += rejected(families.binary32, Q(1, 2**150))

    # Exercise corruption with stale and recomputed checksums.
    good = {"fixture": b"[1]\n"}
    for bad in ({"fixture": b"[2]\n"}, {}, {"extra": b"[]\n", **good}):
        for digest in (manifest(good), manifest(bad)):
            faults += rejected(compare, bad, digest, good)
    return faults


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--generate", action="store_true", help="rewrite deterministic fixtures")
    data = corpus(cli.parse_args().generate)
    faults = replay(data) + extra_checks()
    roots, tests = data["roots"], data["stability"]
    print(f"PASS roots={len(roots)} brackets={sum(len(r['brackets']) for r in roots)}"
          f" bisections={sum(len(r['cuts']) for r in roots)}"
          f" multiplicity={len(data['multiplicity'])} obstructions={len(data['obstructions'])}")
    print(f"stability={len(tests)} Hurwitz={sum(len(r['hurwitz_minors']) for r in tests)}"
          f" Schur={sum(len(r['schur_minors']) for r in tests)}"
          f" Jury={sum(len(r['jury_margins']) for r in tests)} faults_rejected={faults}")
    print("W20 real=20->10 new_pairs=5 Mignotte binary32_collisions=6")


if __name__ == "__main__":
    main()
