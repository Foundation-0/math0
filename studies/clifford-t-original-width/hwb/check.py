"""Compare each unitary column exactly in the eighth-root cyclotomic ring."""

import os, re, hashlib
from pathlib import Path
from collections import Counter, defaultdict

os.environ["CUDA_VISIBLE_DEVICES"] = ""
BASE = Path(__file__).resolve().parent


def require(x, m):
    if not x:
        raise ValueError(m)


def read(name, reg):
    data = (BASE / name).read_text().splitlines()
    require(
        data[:3] == ["OPENQASM 2.0;", 'include "qelib1.inc";', f"qreg {reg}[7];"],
        "header",
    )
    gates = []
    for line in data[3:]:
        op, args = line[:-1].split()
        pins = tuple(
            int(re.fullmatch(reg + r"\[([0-6])\]", v)[1]) for v in args.split(",")
        )
        require(
            line.endswith(";")
            and len(set(pins)) == len(pins) == {"cx": 2, "ccx": 3}.get(op, 1),
            "args",
        )
        gates.append((op, *pins))
    return gates


def readqc():
    rows = (BASE / "hwb6.qc").read_text().splitlines()
    names = "q0 q1 q2 q3 q4 q5 q6"
    require(
        rows[:4] == [".v " + names, ".i " + names, "", "BEGIN"] and rows[-1] == "END",
        "QC header",
    )
    out = []
    for row in rows[4:-1]:
        g, *labels = row.split()
        out.append(
            (
                {
                    "X": "x",
                    "tof": "cx",
                    "T": "t",
                    "T*": "tdg",
                    "P": "s",
                    "P*": "sdg",
                    "Z": "z",
                    "H": "h",
                }[g],
                *(names.split().index(w) for w in labels),
            )
        )
    return out


def sim(gates, start):
    # Sparse coefficients of |basis> omega^k. Each H increments denominator exponent.
    state = {(start, 0): 1}
    depth = 0
    for g, *pins in gates:
        new = defaultdict(int)
        if g == "h":
            depth += 1
        for (x, k), val in state.items():
            bit = x >> pins[0] & 1
            if g == "h":
                low = x & ~(1 << pins[0])
                new[low, k] += val
                new[low | (1 << pins[0]), k] += val * (1 - 2 * bit)
                continue
            if g in ("x", "cx", "ccx"):
                if all(x >> i & 1 for i in pins[:-1]):
                    x ^= 1 << pins[-1]
            else:
                k += bit * {"t": 1, "tdg": -1, "s": 2, "sdg": -2, "z": 4}[g]
            new[x, k % 4] += val * (-1 if k % 8 >= 4 else 1)
        state = {p: z for p, z in new.items() if z}
    require(depth % 2 == 0, "odd H depth")
    return state, 1 << (depth // 2)


def main():
    hashes = [
        hashlib.sha256((BASE / name).read_bytes()).hexdigest()
        for name in ("reference.qasm", "hwb6.qc", "hwb6.qasm")
    ]
    require(
        hashes[0] == "d25c212f08434476465b0e0534ee541574e6a0595b23914a04f46d9d7901a50d",
        "source mismatch",
    )
    ref = read("reference.qasm", "qubits")
    cand = read("hwb6.qasm", "q")
    require(cand == readqc(), "file mismatch")
    count = Counter(g[0] for g in cand)
    require(count["ccx"] == 0 and count["t"] + count["tdg"] == 67, "T count")
    for i in range(128):
        a, da = sim(ref, i)
        b, db = sim(cand, i)
        require(
            {k: v * db for k, v in a.items()} == {k: v * da for k, v in b.items()},
            f"bad column {i}",
        )
    print(
        f"hwb6 wires=7 T=67 CX={count['cx']} H={count['h']} exact all 128 columns PASS",
        *hashes,
    )


if __name__ == "__main__":
    main()
