#!/usr/bin/env python3
"""Compare the gate lists in the Lean sources with the bundle, without using the generator.

Also recomputes the bundle's own hadamards, rotations and wireRows tables from its gates.
"""
import json, pathlib, re, sys
ROOT = pathlib.Path(__file__).resolve().parent.parent
b = json.loads((ROOT / "inputs/lean_handoff_bundle.json").read_bytes())
bad = 0
def report(name, ok):
    global bad
    bad += not ok
    print(("ok   " if ok else "FAIL ") + name)
def lean_ops(mod):
    text = (ROOT / ("CliffordT/Data/%s.lean" % mod)).read_text()
    body = re.search(r"^def ops : List Gate :=\s*\[(.*?)\]\s*$", text, re.S | re.M).group(1)
    out = []
    for tok in body.split(","):
        op, *w = tok.split()
        out.append([op.lstrip(".")] + [int(i) for i in w])
    return out
for mod, i in (("U14Adder", 0), ("U14Comparator", 1), ("Adder10", 2), ("Comparator7", 3), ("GF4", 4)):
    report("gates %s (%d)" % (mod, len(b["candidates"][i]["ops"])), lean_ops(mod) == b["candidates"][i]["ops"])
for mod, k in (("RefAdder10", "qcla_adder_10"), ("RefComparator7", "qcla_com_7"), ("RefGF4", "gf2^4_mult")):
    report("gates %s (%d)" % (mod, len(b["references"][k]["ops"])), lean_ops(mod) == b["references"][k]["ops"])
W = {"t": 1, "tdg": 7, "s": 2, "sdg": 6, "z": 4}
for c in b["candidates"]:
    n, off, rows, k, H, R = c["n"], c["offset"], [1 << i for i in range(c["n"])], c["n"], [], []
    for p, (op, *w) in enumerate(c["ops"][c["entryLength"]:]):
        if op == "h":
            H.append([p, w[0], rows[w[0]], k]); rows[w[0]] = 1 << k; k += 1
        elif op == "x": rows[w[0]] ^= off
        elif op == "cx": rows[w[1]] ^= rows[w[0]]
        else: R.append([p, rows[w[0]], W[op]])
    report("tables %s" % c["file"], (H, R, rows) == (c["hadamards"], c["rotations"], c["wireRows"]))
sys.exit(1 if bad else 0)
