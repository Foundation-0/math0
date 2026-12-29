"""Exact standalone checker for both Feynman multiplier benchmark circuits."""
import hashlib
from itertools import combinations
import os
from pathlib import Path
import re

os.environ["CUDA_VISIBLE_DEVICES"] = ""
HERE = Path(__file__).resolve().parent
SOURCE = {
    8: "703761a6de348f373c6ecb0203b0ddc7279f26490a9b27b2728bfe25d2fff7ae",
    16: "96951ac215509c0553f67f7dfa0e978063aff72f6c5d7d92cb65608d5d701ef1",
}
PHASE = {"t": 1, "tdg": 7, "s": 2, "sdg": 6, "z": 4}
ARITY = {"cx": 2, "h": 1, "ccx": 3, **dict.fromkeys(PHASE, 1)}


class Invalid(ValueError):
    """An input falls outside the supported format or fails an exact check."""


def ensure(ok, message):
    if not ok:
        raise Invalid(message)


def gate(op, args, n):
    ensure(op in ARITY and len(args) == ARITY[op], "gate or arity")
    ensure(len(set(args)) == len(args) and all(0 <= w < n for w in args), "invalid wire")
    return (op, *args)


def dotqc(text, m):
    names = [f"{register}{i}" for register in "abc" for i in range(m)]
    declaration = " ".join(names)
    rows = text.splitlines()
    ensure(rows[:4] == [".v " + declaration, ".i " + declaration, "", "BEGIN"]
           and rows[-1] == "END", "QC must expose all original wires in order")
    translation = {"tof": "cx", "H": "h", "T": "t", "T*": "tdg",
                   "P": "s", "P*": "sdg", "Z": "z"}
    result = []
    for line in rows[4:-1]:
        code, *pins = line.split(" ")
        ensure(code in translation and all(pin in names for pin in pins), "QC gate or wire")
        result.append(gate(translation[code], [names.index(pin) for pin in pins], 3 * m))
    return result


def qasm(text, m, reference):
    register = "qubits" if reference else "q"
    rows = text.splitlines()
    ensure(rows[:3] == ["OPENQASM 2.0;", 'include "qelib1.inc";',
                        f"qreg {register}[{3*m}];"], "QASM header or width")
    pin = re.compile(register + r"\[(0|[1-9][0-9]*)\]")
    allowed = {"h", "cx", "ccx"} if reference else {"h", "cx", *PHASE}
    result = []
    for line in rows[3:]:
        code, _, operands = line.partition(" ")
        ensure(code in allowed and operands.endswith(";"), "QASM instruction")
        indices = []
        for item in operands[:-1].split(","):
            match = pin.fullmatch(item)
            ensure(match is not None, "QASM wire syntax")
            indices.append(int(match[1]))
        result.append(gate(code, indices, 3 * m))
    return result


def test_vectors(n):
    # Bit j of every wire word holds its value at the jth interpolation point.
    points = [s for degree in range(4) for s in combinations(range(n), degree)]
    wires = [sum(1 << j for j, s in enumerate(points) if i in s) for i in range(n)]
    return points, wires


def execute(ops, inputs):
    """Simulate H_C U H_C as a monomial unitary with three phase bit planes."""
    wires = inputs.copy()
    target = set(range(2 * len(wires) // 3, len(wires)))
    frame = set(target)
    p0 = p1 = p2 = 0
    for code, *args in ops:
        w = args[-1]
        if code == "h":
            frame.symmetric_difference_update([w])
        elif code == "cx":
            a, b = args
            ensure((a in frame) == (b in frame), "mixed-basis CNOT")
            if a in frame:
                a, b = b, a
            wires[b] ^= wires[a]
        elif code == "ccx":
            ensure(frame.intersection(args) == {w}, "unexpected Toffoli frame")
            p2 ^= wires[args[0]] & wires[args[1]] & wires[w]
        else:
            ensure(w not in frame and code in PHASE, "unsupported diagonal phase")
            x = wires[w]
            amount = PHASE[code]
            if amount & 1:
                carry = p0 & x
                p0 ^= x
                p2 ^= p1 & carry
                p1 ^= carry
            if amount & 2:
                p2 ^= p1 & x
                p1 ^= x
            if amount & 4:
                p2 ^= x
    ensure(frame == target, "residual Hadamard frame")
    return wires, (p0, p1, p2)


def compare(expected, observed, points):
    for labels, left, right in zip(("wire", "phase bit"), expected, observed, strict=True):
        for index, (a, b) in enumerate(zip(left, right, strict=True)):
            if a != b:
                j = (a ^ b).bit_length() - 1
                raise Invalid(f"{labels} {index} mismatch on Fourier input {points[j]}")


def challenge(expected, candidate, inputs, points):
    i = next(i for i, g in enumerate(candidate) if g[0] in ("t", "tdg"))
    j = next(i for i, g in enumerate(candidate) if g[0] == "cx")
    sign = "tdg" if candidate[i][0] == "t" else "t"
    mutations = {
        "dropped T": candidate[:i] + candidate[i+1:],
        "reversed T sign": candidate[:i] + [(sign, candidate[i][1])] + candidate[i+1:],
        "dropped CX": candidate[:j] + candidate[j+1:],
    }
    for label, broken in mutations.items():
        observed = execute(broken, inputs)
        try:
            compare(expected, observed, points)
        except Invalid:
            continue
        raise Invalid(f"accepted {label}")


def verify(m):
    name = f"gf2^{m}_mult"
    ref = (HERE.parent / "reference" / "qasm" / (name + ".qasm")).read_bytes()
    ensure(hashlib.sha256(ref).hexdigest() == SOURCE[m], "reference digest")
    original = qasm(ref.decode("ascii"), m, True)
    qc, asm = [(HERE / "circuits" / (name + ext)).read_bytes() for ext in (".qc", ".qasm")]
    candidate = dotqc(qc.decode("ascii"), m)
    ensure(candidate == qasm(asm.decode("ascii"), m, False), "QC and QASM differ")
    points, inputs = test_vectors(3 * m)
    expected = execute(original, inputs)
    compare(expected, execute(candidate, inputs), points)
    challenge(expected, candidate, inputs, points)
    t = sum(g[0] in ("t", "tdg") for g in candidate)
    cx = sum(g[0] == "cx" for g in candidate)
    h = sum(g[0] == "h" for g in candidate)
    print(f"{name} PASS wires={3*m} T={t} CX={cx} H={h} points={len(points)} "
          f"exact=2^{3*m} inputs including phase, rejected=3/3")
    print("QC   SHA256", hashlib.sha256(qc).hexdigest())
    print("QASM SHA256", hashlib.sha256(asm).hexdigest())


if __name__ == "__main__":
    for degree in SOURCE:
        verify(degree)
