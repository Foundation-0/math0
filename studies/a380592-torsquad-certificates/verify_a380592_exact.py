"""Offline verification, optionally regenerating every cubature bin."""

import argparse
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

BASE = Path(__file__).resolve().parent
os.environ.update(
    CUDA_VISIBLE_DEVICES="", OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1"
)
A = runpy.run_path(str(BASE / "tournament/verify.py"))
B = runpy.run_path(str(BASE / "verify_torsquad_exact.py"))
inventory = runpy.run_path(str(BASE / "inventory/verify_inventory.py"))["verify"]
chart = runpy.run_path(str(BASE / "hunt/families.py"))["row"]
check = A["check"]
targets = {(11,), (13,), (14,), (15,), (16,), (18,), (2, 10), (2, 12), (3, 6), (4, 4)}
files = [
    "curves.json",
    "inventory/inventory_curves.json",
    "targeted/targeted.json",
    "targeted/extra212.json",
    "hunt/hunt_curves.json",
]


def read(path):
    return json.loads((BASE / path).read_text(encoding="utf-8"))


def same(a, b):
    return json.dumps(a, sort_keys=True) == json.dumps(b, sort_keys=True)


def replay(jobs):
    here = BASE / "tournament"
    with tempfile.TemporaryDirectory() as work:
        path = Path(work)
        subprocess.run(
            [
                "gcc",
                "-std=c11",
                "-O3",
                "-Wall",
                "-Wextra",
                here / "backtrack.c",
                "-o",
                path / "backtrack",
            ],
            check=True,
        )
        check(
            subprocess.check_output([path / "backtrack"])
            == (here / "backtrack.txt").read_bytes(),
            "fresh labelled backtrack failed",
        )
        if jobs:
            subprocess.run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    "-W",
                    "error",
                    here / "run_grids.py",
                    path / "new.txt",
                    str(jobs),
                ],
                stdout=sys.stderr,
                check=True,
            )
            check(
                (path / "new.txt").read_bytes() == (here / "grids.txt").read_bytes(),
                "fresh C11 cubature failed",
            )
    check(
        hashlib.sha256((here / "grids.txt").read_bytes()).hexdigest()
        == "b6f622815ee809ec2e905cf03950cd4f73ccce8e9dc56004b9379ab75c99ca53",
        "wrong grid transcript",
    )


def check_chart(item):
    prefix, m, x = item["id"].split("-", 2)
    model = chart(int(m), x)
    check(
        prefix == "hunt"
        and all(same(model[k], item[k]) for k in ("id", "d", "a", "torsion", "orders")),
        "parameter specialization mismatch",
    )


def check_c15(r, axis, parameter):
    """Use the chart equation over the certified quadratic field to check either root."""
    from fractions import Fraction
    from math import isqrt

    f = lambda t: B["field"](t, r["d"])
    z = Fraction(parameter)
    if axis == "x":
        a, b, c = 1, z * z + z + 1, z * z
    else:
        check(axis == "y", "X1(15) projection")
        a, b, c = z + 1, z, z * (z + 1)
    rad = (b * b - 4 * a * c) / r["d"]
    w = Fraction(isqrt(rad.numerator), isqrt(rad.denominator))
    check(w * w == rad, "X1(15) discriminant")
    other = (f([0, str(w)]) - b) / (2 * a)
    x, y = (f(parameter), other) if axis == "x" else (other, f(parameter))
    check(not (y * y + (x * x + x + 1) * y + x * x), "X1(15) equation")
    u = 1 + (x * y + y * y) / (x * x * (x + y + 1))
    v = 1 + y / (x * (x + 1))
    a2 = u * v * (1 - u)
    check(B["parse"](r)[0] == (1 + v - u * v, a2, a2, f(0), f(0)), "X1(15) map")


def curves():
    entries = []
    for path in files:
        rows = read(path)
        if path.startswith("hunt/"):
            check({tuple(r["orders"]) for r in rows} == targets, "missing hunt target")
            for item in rows:
                check_chart(item)
        entries.extend(rows)
    for item in entries:
        name = item["id"]
        if name in ("targeted-210", "direct-16", "direct-2x10"):
            model = chart(210, "210/187") if name != "direct-16" else chart(16, "26/51")
            check(
                all(same(model[k], item[k]) for k in ("d", "a", "orders", "torsion")),
                "extra model mismatch",
            )
        elif name == "targeted-212":
            from fractions import Fraction

            s = Fraction(-8177, 3375)
            u, v = s * s - 1, (2 * s - 1) / (s - 1) ** 2
            check(
                item["d"] == -295935 and item["a"] == [0, str(u + v), 0, str(u * v), 0],
                "C2 x C12 model",
            )
        elif name == "direct-11":
            F = B["field"]
            s = F(["1/2", "1/2"], 12601)
            t = 15
            check(s * s - s == F(t**3 - t * t, 12601), "X1(11) relation")
            b = s * (s - 1) * (s - t) / t
            check(
                B["parse"](item)[0]
                == ((s * t + t - s * s) / t, b, b, F(0, 12601), F(0, 12601)),
                "X1(11) map",
            )
    extra = (BASE / "logs/extra15.txt").read_text().splitlines()
    check(extra[-1].startswith("elapsed_ns "), "truncated C15 search")
    for line in extra:
        if line.startswith("{"):
            r = json.loads(line)
            _, axis, parameter = r["id"].split("-", 2)
            check_c15(r, axis, parameter)
            entries.append(r)
    check(len(set(r["id"] for r in entries)) == len(entries), "repeated ID")
    return entries


def matrix_check(c):
    """Check each archived square matrix again by fraction-free integer elimination."""
    q = c["ell"]
    r = c["rank"]
    a = [row[3][:] for row in c["independence"]]
    check(len(a) == r and all(len(v) == r for v in a), "matrix size")
    divisor = 1
    for k in range(r):
        j = next((i for i in range(k, r) if a[i][k] % q), None)
        check(j is not None, "dependent reduction columns")
        a[k], a[j] = a[j], a[k]
        for i in range(k + 1, r):
            for t in range(k + 1, r):
                a[i][t], rem = divmod(a[k][k] * a[i][t] - a[i][k] * a[k][t], divisor)
                check(rem == 0, "inexact determinant update")
        divisor = a[k][k]
    check(divisor % q, "singular independence matrix")


def verify_curves(entries, certs, records):
    evidence = [B["verify_curve"](r) for r in entries]
    check(same(certs, evidence), "torsion reductions or independence data changed")
    for c in certs:
        matrix_check(c)
    bounds = {tuple(r["group"]): r["lower"] for r in records}
    matched = set()
    for r in entries:
        t = tuple(r["orders"])
        check(t in bounds, "unknown torsion group")
        if r["rank"] >= bounds[t]:
            matched.add(t)
    return matched


def adversarial(inputs, entries, certs, records):
    """Reject semantic corruptions without consulting the package manifest."""
    caught = []

    def reject(name, f, *args):
        try:
            f(*args)
        except ValueError:
            caught.append(name)
        else:
            raise RuntimeError(f"invalid witness accepted: {name}")

    def tournament_fault(name, index, modify):
        args = deepcopy(inputs)
        modify(args[index])
        reject(name, A["verify"], *args)

    tournament_fault(
        "eleven-count", 0, lambda a: a.__setitem__((11, 27), a[11, 27] + 22)
    )
    tournament_fault(
        "shift-residue", 2, lambda a: a["rows"][-1]["mod"].__setitem__(3, 123)
    )
    tournament_fault("false-total", 2, lambda a: a["rows"][9].update(total=11))
    tournament_fault(
        "bad-grid", 1, lambda a: a[A["PRIMES"][0], 2, 11].__setitem__(0, 100)
    )
    tournament_fault("false-backtrack", 3, lambda a: a.__setitem__((8, 16), 0))
    tournament_fault("no-draw", 0, lambda a: a.__setitem__((9, 24), 2))

    def transfer(a):
        a[11, 26] -= 22
        a[11, 27] += 22

    tournament_fault("same-total", 0, transfer)
    row = next(r for r in entries if r["orders"] == [13] and r["rank"] >= 2)

    def fault(name, change, original=row):
        a = deepcopy(original)
        change(a)
        reject(name, B["verify_curve"], a)

    fault("bad-torsion-x", lambda r: r["torsion"][0].__setitem__(0, 42))
    fault("false-order", lambda r: r.update(orders=[12]))
    fault("singular", lambda r: r.update(a=[0] * 5))
    fault("rational-field", lambda r: r.update(d=4))
    fault("bad-point-y", lambda r: r["points"][0].__setitem__(1, 0))
    fault("dependent", lambda r: r["points"].__setitem__(1, r["points"][0]))
    fault("torsion-in-free", lambda r: r["points"].__setitem__(0, r["torsion"][0]))
    fault("inflated-rank", lambda r: r.update(rank=3))
    fault("bad-rational", lambda r: r["a"].__setitem__(1, "2/0"))

    def duplicate_torsion(r):
        r["torsion"][0] = r["torsion"][1]

    fault(
        "dependent-torsion",
        duplicate_torsion,
        next(r for r in entries if r["orders"] == [4, 4]),
    )
    wrong = deepcopy(records)
    wrong[0]["lower"] += 1
    reject("rank-table", inventory, wrong)
    wrong = deepcopy(next(r for r in entries if r["id"].startswith("hunt-")))
    wrong["d"] *= 2
    reject("chart-field", check_chart, wrong)
    bad = deepcopy(certs)
    bad[0]["independence"][0][3][0] += 1
    reject("matrix", verify_curves, entries, bad, records)
    check(len(caught) >= 12, "too few adversarial checks")
    return caught


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--full",
        type=int,
        choices=range(1, 7),
        metavar="JOBS",
        help="also regenerate 24 cubatures on 1..6 CPU workers",
    )
    opt = parser.parse_args()
    replay(opt.full)
    inputs = A["artifacts"]()
    totals = A["verify"](*inputs)
    print(
        "A380592 | full enumeration 1..4 | labelled backtracking 1..8 | two CRT reconstructions 1..11"
    )
    for r in totals["rows"]:
        print("n=%2d  %d" % (r["n"], r["total"]))
    print("a(11) residues checked against six 64-bit primes")
    for p, a in zip(totals["primes"], totals["rows"][-1]["mod"], strict=True):
        print(f"{p}  {a}")
    records = inventory()
    entries = curves()
    certs = read("reductions.json")
    matched = verify_curves(entries, certs, records)
    print(f"Dujella inventory | {len(records)} types | 4 conditional extensions")
    print("Exact torsion and independent point certificates")
    for r, c in zip(entries, certs, strict=True):
        group = "x".join("C" + str(x) for x in r["orders"]) or "0"
        print(f"{r['id']}  d={r['d']}  T={group}  rank>={r['rank']}  ell={c['ell']}")
    print(
        f"{len(entries)} witnesses | {len(matched)} torsion types match a listed bound | {len(matched & targets)} of 10 targets"
    )
    faults = adversarial(inputs, entries, certs, records)
    print(f"{len(faults)} semantic mutations rejected")
    print(" ".join(faults))
    print("PASS")


if __name__ == "__main__":
    main()
