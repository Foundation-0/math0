"""Collapse two pairs of gates, then solve for residual diagonal signs."""

import os
import random
import re
import itertools
import collections
from pathlib import Path

os.environ["CUDA_VISIBLE_DEVICES"] = ""
BASE = Path(__file__).resolve().parent

ops = [
    (l.split()[0], *[int(x) for x in re.findall(r"\[(\d+)\]", l)])
    for l in (BASE / "reference.qasm").read_text().splitlines()
    if l.split()[0] in ["ccx", "cx", "x"]
]
new = []
j = 0
for op, *p in ops:
    if op == "ccx":
        j += 1
        if j == 2:
            new += [("cx", 1, 5), ("ccx", 0, 2, 1), ("cx", 1, 5)]
            continue
        if j == 3 or j == 11:
            continue
        if j == 10:
            new += [
                ("cx", 4, 1),
                ("cx", 3, 1),
                ("ccx", 1, 2, 5),
                ("cx", 3, 1),
                ("cx", 4, 1),
            ]
            continue
    new.append((op, *p))
ops = new


def correction():
    X = [sum((x >> i & 1) << x for x in range(128)) for i in range(7)]
    R = []
    free = {}
    for j, (op, *p) in enumerate(ops + [("end",)]):
        if op == "x":
            X[p[0]] ^= (1 << 128) - 1
        elif op == "cx":
            X[p[1]] ^= X[p[0]]
        else:
            for a, b in itertools.combinations_with_replacement(range(7), 2):
                free.setdefault(X[a] & X[b], (j, a, b))
            if op == "end":
                break
            a, b, t = p
            R.append(X[a] & X[b] & X[t])
            X[t] ^= X[a] & X[b]
    rng = random.Random(23)
    best = None
    order = list(free)

    def reduce(x, m):
        while x and x.bit_length() in K:
            y, q = K[x.bit_length()]
            x ^= y
            m ^= q
        return x, m

    for trial in range(300):
        rng.shuffle(order)
        K = {}
        for i, w in enumerate(order):
            x, m = reduce(w, 1 << i)
            if x:
                K[x.bit_length()] = x, m
        if trial == 0:
            print("Clifford sign rank", len(K))
            for mask in sorted(range(1 << len(R)), key=int.bit_count):
                target = 0
                for i, w in enumerate(R):
                    if not mask >> i & 1:
                        target ^= w
                if not reduce(target, 0)[0]:
                    print("minimum number of exact CCX in this family",mask.bit_count())
                    break
        x, m = reduce(target, 0)
        if x:
            raise ValueError("unsolved sign")
        gates = sorted(free[w] for i, w in enumerate(order) if m >> i & 1)
        candidate = (sum(1 if a == b else 4 for _, a, b in gates), gates)
        if best is None or candidate < best:
            best = candidate
    return mask, best[1]


mask, corr = correction()
print("exact", [i for i in range(13) if mask >> i & 1], "signs", corr)
G = []
i = 0
for j, (op, *p) in enumerate(ops + [("end",)]):
    for k, a, b in corr:
        if k == j:
            if a == b:
                G.append(("z", a))
            else:
                G.extend([("h", b), ("cx", a, b), ("h", b)])
    if op == "end":
        break
    if op != "ccx":
        G.append((op, *p))
        continue
    a, b, t = p
    exact = mask >> i & 1
    i += 1
    if exact:
        G.extend([("t", a), ("t", b), ("cx", a, b), ("tdg", b), ("cx", a, b)])
    else:
        G.append(("sdg", t))
    G.extend(
        [
            ("h", t),
            ("t", t),
            ("cx", a, t),
            ("tdg", t),
            ("cx", b, t),
            ("t", t),
            ("cx", a, t),
            ("tdg", t),
            ("cx", b, t),
            ("h", t),
        ]
    )
    if not exact:
        G.append(("s", t))
w = " ".join("q" + str(j) for j in range(7))
qc = [".v " + w, ".i " + w, "", "BEGIN"]
qasm = ["OPENQASM 2.0;", 'include "qelib1.inc";', "qreg q[7];"]
for name, *pins in G:
    qc.append(
        " ".join(
            [
                dict(cx="tof", t="T", tdg="T*", x="X", s="P", sdg="P*", z="Z", h="H")[
                    name
                ]
            ]
            + ["q" + str(q) for q in pins]
        )
    )
    qasm.append(name + " " + ",".join(f"q[{q}]" for q in pins) + ";")
(BASE / "hwb6.qc").write_text("\n".join(qc + ["END", ""]))
(BASE / "hwb6.qasm").write_text("\n".join(qasm + [""]))
print(collections.Counter(g[0] for g in G))
