#!/usr/bin/env python3
"""Reconstruct the tensor certificates from defining formulas. Default is read-only."""

import csv
from fractions import Fraction
import io
import json
import os
from pathlib import Path
import sys

os.environ["CUDA_VISIBLE_DEVICES"] = ""
BASE = Path(__file__).resolve().parent
sys.path.insert(0, str(BASE))
import apolar
import double
import constructions as c
from minor import identity, require
import verify_strong_exact as strong


def canonical(data):
    return (
        json.dumps(data, separators=(",", ":"), sort_keys=True, allow_nan=False) + "\n"
    )


def equal(expected, actual):
    require(expected == actual, "certificate differs from exact reconstruction")


def rejects(label, action):
    try:
        action()
    except ValueError:
        return
    raise RuntimeError("accepted " + label)


def check_witness_changes(W):
    M, N = [[{j: Fraction(x) for j, x in row} for row in W[k]] for k in ("M", "N")]
    identity(M, N, W["p"])
    for X in (M, N):
        j = next(iter(X[0]))
        X[0][j] += 1
        rejects("modified inverse product", lambda: identity(M, N, W["p"]))
        X[0][j] -= 1
    return 2


def mutation(data, path):
    x = data
    for t in path[:-1]:
        x = x[t]
    a = canonical(x)
    k = path[-1]
    old = x[k]
    x[k] = old + 1 if type(old) == int else "tamper"
    try:
        rejects(str(path), lambda: equal(a, canonical(x)))
    finally:
        x[k] = old


def to_csv(rows):
    stream = io.StringIO()
    csv.writer(stream, lineterminator="\n").writerows(rows)
    return stream.getvalue()


def main(emit=False):
    count = 0
    stats = [["artifact", "path", "field", "order", "determinant"]]
    table = [
        [
            "case",
            "base",
            "border_LB_geometric",
            "rank_LB",
            "rank_exact",
            "border_exact",
            "novelty",
            "LO",
            "substitution_K",
            "deleted",
            "unit_cost",
            "worst_block_minor",
            "Young",
            "pair_or_triple",
        ]
    ]

    def record(name, x):
        if not isinstance(x, dict):
            return
        if "det" in x and "size" in x:
            stats.append(
                [name.split("/")[0], name, x.get("p") or "Q", x["size"], x["det"]]
            )
        for k, y in x.items():
            if isinstance(y, dict):
                record(name + "/" + k, y)
            elif isinstance(y, list) and y and isinstance(y[0], dict):
                for j, z in enumerate(y):
                    record(name + "/" + k + "/" + str(j), z)

    def transfer(file, body):
        target = BASE / file
        if emit:
            target.write_bytes(body.encode("ascii"))
        equal(body.encode("ascii"), target.read_bytes())

    def check(name, x, paths):
        nonlocal count
        for path in paths:
            mutation(x, path)
            count += 1
        record(name, x)
        transfer("certificates/" + name + ".json", canonical(x))

    def row(name, field, br, r, exact=False, bexact=False, nov="N0"):
        table.append(
            [name, field, br, r, r if exact else "", br if bexact else "", nov]
            + [""] * 7
        )

    alg = json.loads(
        strong.PATH.read_text(encoding="utf8"), object_pairs_hook=strong.unique
    )
    strong.verify(alg)
    ranks = alg["rank"]
    for key, z in alg["unimodular"].items():
        stats.append(["strong", "strong/" + key, "Z", z["order"], z["det"]])
    bounds, mat = c.matrix_family()
    for u in ("22", "33", "44"):
        count += check_witness_changes(mat[u]["K"])
    check(
        "matrix",
        mat,
        [
            ("33", "K", "det"),
            ("22", "K", "rows", 1),
            ("44", "K11", "M", 0, 0, 1),
            ("34", "K", "N", 3, 0, 1),
            ("23", "Y4", "P", 0, 0),
            ("35", "shift", "size"),
            ("33", "comm", "lb"),
            ("66", "K", "p"),
            ("45", "K2", "cols", 0),
            ("56", "Y5", "proof", "simple", "det"),
        ],
    )
    del mat
    pairs, ap = apolar.certify()
    check(
        "apolar",
        ap,
        [
            ("333", "target"),
            ("222", "next_pair_screen"),
            ("111", 4, "parent", 1),
            ("111", 0, "inverse_support", 12, 0),
            ("220", 0, "size"),
            ("blocks3", "0.0.0.0", "det"),
        ],
    )
    print(
        "PASS 210/120 blocks and 333: 8 survivors, 8 tests at 220, 512 tests at 111, max nullity",
        max(729 - r["size"] for r in ap["111"]),
    )
    del ap
    require(set(bounds) == set(ranks) and len(bounds) == 35, "coverage")
    border = {}
    for key, (lo, sub, h, q, m, y) in bounds.items():
        br = max(sub, y, pairs.get(key, 0))
        border[key] = br
        require(
            lo <= br <= ranks[key] and sub == h + c.ceildiv(m * int(key[2]), q),
            "rank table",
        )
        row("MM" + key, "C", br, ranks[key], key in alg["upper"], key == "222", "N0")
        table[-1][7:] = [lo, sub, h, q, m, y, pairs.get(key, "")]
    print(
        "PASS 35 MM cases and 9 matching schemes, MM333 border >=",
        border["333"],
        "rank >=",
        ranks["333"],
    )
    small = c.explicit()
    check(
        "explicit",
        small,
        [
            ("4", "quartic", 1),
            ("4", "Macaulay", "det"),
            ("5", "K", "size"),
            ("6", "quotients", 3, "N", 0, 0, 1),
            ("6", "weights", 0, 2),
            ("4", "terms", 2, 1, 0),
        ],
    )
    for n in (4, 5, 6):
        row("integer" + str(n), "C", 2 * n - 1, 2 * n - 1, n < 6, n < 6, "N1 witness")
    cw = c.little_cw()
    check("cw", cw, [("3", "P", 0, 0), ("4", "proof", "size")])
    for k, v in cw.items():
        lb = v["proof"]["lb"]
        row("cw" + k + " square", "C", lb, lb)
    al = c.algebras()
    check(
        "algebras",
        al,
        [
            ("O", "K3", "proof", "unit"),
            ("Cl22", "model", "phase_i", 1),
            ("Cl03", "model", "proof", "size"),
            ("H", "comm", "N", 0, 0, 1),
        ],
    )
    row("H", "C", 7, 7, True, True)
    row("H", "Q", 7, 8, True)
    row("O", "C", 14, 14)
    row("O", "Q", 14, 18)
    d = double.certify()
    check(
        "double",
        d,
        [
            ("border12", "triples", 0, "size"),
            ("ordinary13", "restricted", 24, "det"),
            ("ordinary13", "initial", 5, "parent", 1),
        ],
    )
    print("PASS double MM222: 8 border triples and 9680 ordinary triples")
    for k in ("Cl30", "Cl03"):
        row(k, "C", 13, 14, True, False, "N1 witness")
    for k in ("Cl22", "Cl04"):
        row(k, "C", border["444"], ranks["444"])
    del d
    for file, x, paths in [
        (
            "products",
            c.convolution(),
            [
                ("F7_n8_s-1", "crt", "det"),
                ("F0_n4_s0", "eval", "N", 0, 0, 1),
                ("F97_n8_s1", "roots", 2),
            ],
        ),
        (
            "transforms",
            c.large_products(),
            [
                ("F3329_n256_s-1", "transform", "N", 1, 1),
                ("F8380417_n256_s1", "transform", "M", 1, 1),
                ("Z8192_n256_s-1", "rank_lower"),
            ],
        ),
    ]:
        check(file, x, paths)
        for key, z in x.items():
            if "rank" in z:
                row(
                    key,
                    "Q" if key.startswith("F0_") else key.split("_")[0],
                    z["border"],
                    z["rank"],
                    True,
                    True,
                )
            else:
                row(key, "Z/8192", "", z["rank_lower"])
    transfer("results/tensor_lower_bounds.csv", to_csv(table))
    transfer("results/minors.csv", to_csv(stats))
    print(
        "PASS",
        len(table) - 1,
        "rows,",
        len(stats) - 1,
        "minor entries,",
        count,
        "mutations rejected",
    )


if __name__ == "__main__":
    require(sys.argv[1:] in ([], ["--emit"]), "usage: [--emit]")
    main(len(sys.argv) > 1)
