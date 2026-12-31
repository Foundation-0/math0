"""Rebuild every final gate listing. Invoke using rebuild.sh."""

import csv
import hashlib
import re
import shutil
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import fields
import gadgets
import repair
import reversible
from core import ROOT, cz, read, reference, stats, write
from fold import refine
from tune import improve, windows


def external(name):
    with (ROOT / "prior/files.tsv").open() as f:
        row = next(
            r
            for r in csv.DictReader(f, delimiter="\t")
            if r["name"] == name and r["source"] == "TfP"
        )
    data = (ROOT / f"reference/tfp/{name}.qasm").read_bytes()
    if hashlib.sha256(data).hexdigest() != row["sha256"]:
        raise ValueError("TfP hash")
    g = []
    mapping = dict(cx="CNOT", h="H", s="S", t="T", tdg="T*", sdg="S*", z="Z")
    for line in data.decode("ascii").splitlines()[3:]:
        k = line.split()[0]
        ids = list(map(int, re.findall(r"\[(\d+)\]", line)))
        if k == "cz":
            g.extend(cz(*ids))
        else:
            g.append((mapping[k], *ids))
    w = reference(name)[0]
    if name == "qft_4":
        for _ in range(3):
            g = refine(5, g, 16)
    else:
        g = refine(len(w), g, 5)
    write(name, w, improve(len(w), g, 2))


def short():
    gadgets.direct()
    for k in [3, 4, 5, 10]:
        reversible.tof(k)
    for name in ["qft_4", "mod_adder_1024"]:
        external(name)
    for path in sorted((ROOT / "seeds/previous").glob("*.txt")):
        if path.stem == "ham15-med":
            continue
        w, g = read(path)
        write(path.stem, w, improve(len(w), refine(len(w), g, 10), 7))
    for name, count in [("hwb6", 10), ("ham15-med", 20), ("ham15-high", 5)]:
        w, g = read(ROOT / f"special/out/{name}.qc")
        write(name, w, improve(len(w), refine(len(w), g, count), 7))
    for name in [
        "vbe_adder_3",
        "barenco_tof_4",
        "barenco_tof_5",
        "barenco_tof_10",
        "fprenorm",
        "mod_red_21",
    ]:
        folder = "extras/out" if name in ("fprenorm", "mod_red_21") else "circuits"
        w, g = read(ROOT / f"{folder}/{name}.qc")
        write(name, w, improve(len(w), g, 7))


def long():
    repair.build()
    w, g = read(ROOT / "circuits/hwb8.qc")
    write("hwb8", w, improve(len(w), g, 5, True))
    for name in ["hwb10", "hwb11", "hwb12", "mod_adder_1048576"]:
        if name.startswith("hwb"):
            repair.slices(name)
            root, split = ROOT / "circuits", ROOT / "splits"
        else:
            root, split = ROOT / "special/out", ROOT / "special/splits"
        windows(name, root, split, ROOT / "circuits")
        shutil.move(ROOT / f"circuits/{name}.tsv", ROOT / f"splits/{name}.tsv")


if __name__ == "__main__":
    short()
    long()
    for n in [4, 5, 6, 7, 8, 9, 10, 16, 32, 64, 128, 256]:
        fields.build(n)
    print(
        "Search counters (trials, TODD reductions, neutral TODD moves, RM moves)",
        *stats,
    )
