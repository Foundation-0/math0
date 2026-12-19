"""Exercise rejection paths with isolated, reversible changes to valid evidence."""

from collections import Counter
from functools import partial
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

import verify
import verify_actions as actions
import verify_groups as groups


class Trials:
    def __init__(self):
        self.counts = Counter()

    def reject(self, kind, operation):
        try:
            operation()
        except ValueError:
            self.counts[kind] += 1
            return
        raise RuntimeError(f"surviving mutation in {kind} after {self.counts[kind]} rejections")

    def change(self, kind, operation, container, index, replacement=None):
        previous = container[index]
        if replacement is None:
            replacement = previous + 1
        if replacement == previous:
            raise RuntimeError("ineffective mutation")
        container[index] = replacement
        try:
            self.reject(kind, operation)
        finally:
            container[index] = previous


def storage_faults(t):
    for raw in (b"", b"{}", b"[]\n", b"{}\r\n", b'{"a":0,"a":0}\n', b'{"a":false}\n',
                b'{"a":1.0}\n', b'{"a":NaN}\n', b'{"a":[null]}\n', b'{"a":1, "b":2}\n'):
        t.reject("encoding", partial(verify.parse, raw))
    with TemporaryDirectory() as temp:
        root = Path(temp)
        shutil.copytree(ROOT / "data", root / "data")
        manifest = root / "SHA256SUMS"
        shutil.copyfile(ROOT / manifest.name, manifest)
        read = partial(verify.read_data, root)
        read()
        with manifest.open("ab") as stream:
            stream.write(b"\n")
        t.reject("integrity", read)
        shutil.copyfile(ROOT / manifest.name, manifest)
        target = root / "data/precision.jsonl"
        target.write_bytes(target.read_bytes().replace(b'"k":6', b'"k":7'))
        t.reject("integrity", read)
        target.unlink()
        t.reject("integrity", read)


def group_faults(t, data, catalog):
    for name, group in catalog.items():
        rows = [s for s in data["sylow"] if s["name"] == name]
        conjugations = groups.verify_group(group, rows)
        n = len(group["table"])
        axioms = partial(groups.check_axioms, group)
        for container, i in ((group["table"][-1], -1), (group["orders"], 0), (group["inverse"], 0)):
            t.change("axioms", axioms, container, i)
        t.change("axioms", axioms, group, "elements", group["elements"][:-1])
        t.change("axioms", axioms, group, "generators", [0])
        classes = partial(groups.check_classes, group, conjugations)
        t.change("classes", classes, group["center"], 0)
        for c in group["classes"]:
            t.change("classes", classes, c["members"], -1)
            t.change("classes", classes, c["centralizer"], 0)
        partition = partial(groups.lattice, group)
        t.change("Lagrange", partition, group, "partitions", group["partitions"][:-1])
        t.change("Lagrange", partition, group["partitions"][0]["cosets"][-1], 0)
        t.change("Lagrange", partition, group["partitions"][-1]["subgroup"], 0)
        subgroups = [item["subgroup"] for item in group["partitions"]]
        check = partial(groups.check_sylow, name, n, subgroups, conjugations, rows)
        for s in rows:
            for field in ("p", "power", "count"):
                t.change("Sylow", check, s, field)
            t.change("Sylow", check, s, "subgroups", s["subgroups"][:-1])
            for h, normalizer in zip(s["subgroups"], s["normalizers"], strict=True):
                t.change("Sylow", check, h, 0)
                t.change("Sylow", check, normalizer, -1)
            for line in s["witnesses"]:
                for j, value in enumerate(line):
                    t.change("conjugators", check, line, j, (value + 1) % n)


def obstruction_faults(t, data, catalog):
    for row in data["obstructions"]:
        name = row["name"]
        check = partial(groups.OBSTRUCTIONS[name], catalog[name], row)
        if name == "A4":
            for failure in row["failures"]:
                t.change("A4", check, failure, 2)
            t.change("A4", check, row, "odd_order", row["odd_order"][:-1])
        if name == "A5":
            for union in row["candidates"]:
                t.change("A5", check, union, "order")
                t.change("A5", check, union["classes"], 0)
        for h in row.get("derived", []):
            t.change("derived", check, h, 0)
        if name == "Q8":
            for h in row["subgroups"]:
                t.change("Q8", check, h, -1)
            t.change("Q8", check, row["commutators"], 1)
            t.change("Q8", check, row["noncommuting"], 3)
    e, = data["exterior"]
    check = partial(groups.check_exterior, data["exterior"])
    for container, i in ((e, "order"), (e, "product"), (e["cocycle"][7], 10),
                         (e["values"], 0), (e["pairs"][1], 0)):
        t.change("extension", check, container, i)


def action_faults(t, data):
    for row in data["actions"]:
        check = partial(actions.verify_action, row)
        t.change("actions", check, row, "degree")
        t.change("actions", check, row["perms"][-1], 0)
        for term in row["cycle_index"]:
            t.change("index", check, term, "count")
            t.change("index", check, term["lengths"], 0)
        for case in row["counts"]:
            t.change("actions", check, case, "k")
            t.change("actions", check, case, "orbits")
            for j in range(len(case["fixed"])):
                t.change("fixed", check, case["fixed"], j)
    for row in data["precision"]:
        for field, value in row.items():
            if type(value) is int:
                t.change("precision", partial(actions.verify_precision, data["precision"]), row, field)


def main():
    t = Trials()
    storage_faults(t)
    data = verify.read_data(ROOT)
    catalog = {row["name"]: row for row in data["groups"]}
    verify.verify(data)
    group_faults(t, data, catalog)
    obstruction_faults(t, data, catalog)
    action_faults(t, data)
    if data != verify.read_data(ROOT):
        raise RuntimeError("mutation leaked into subsequent trials")
    print("PASS Python mutations", sum(t.counts.values()),
          " ".join(f"{k}={v}" for k, v in t.counts.items()))


if __name__ == "__main__":
    main()
