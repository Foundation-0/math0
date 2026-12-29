"""Collapse the dirty-wire ladders at each size in the two modular adders."""

import sys
from collections import Counter
from pathlib import Path

BASE = Path(__file__).resolve().parent
sys.path.insert(0, str(BASE.parent / "engine"))
from core import metrics, phase, reference, write
from fold import extract, schedule, simplify
from gadgets import cube


def stage(n, i, cycle=False):
    # Wire indices start at zero. Digits start after both input registers.
    size = 3 * n - 2
    a, b = i, n + i
    d = 2 * n
    L = n - i - 1
    if cycle:
        a, b, d, L, size, control = i, i + 1, 20, 16 - i, 35, 17 + i
    if L == 0:
        return [("CNOT", a, b)]
    active = set()
    circuit = []

    def frame(t, open):
        if (t in active) != open:
            circuit.append(("H", t))
            active.symmetric_difference_update([t])

    def rel(u, v, tt, sign=1):
        frame(u, False)
        frame(v, False)
        w = 0
        for t in tt:
            frame(t, True)
            w ^= 1 << t
        circuit.append(
            {
                w: sign,
                w ^ (1 << u): -sign,
                w ^ (1 << v): -sign,
                w ^ (1 << u) ^ (1 << v): sign,
            }
        )

    def cx(u, t):
        frame(u, False)
        frame(t, False)
        circuit.append(("CNOT", u, t))

    carry = 0
    for j in range(L, 1, -1):
        r = j - 2
        if r <= 8:
            # The previous product is undone while the new one is made.
            rel(
                a,
                b,
                [d + r] + ([d + r + 1] if j < L and r < 8 else []),
                1 if r % 2 else -1,
            )
        else:
            cx(b + r - 8, d + 8)
        for t in reversed(range(min(r, 8))):
            rel(d + t + 1, b + j - 2 - t, [d + t])
        frame(d, False)
        ctrl, target = (control, b + j - 1) if cycle else (b + j - 1, b + j)
        frame(ctrl, False)
        frame(target, True)
        p = Counter()
        cube(p, 1 << d, 1 << ctrl, 1 << target, carry)
        carry ^= 1 << target
        circuit.append(p)
        for t in range(min(r, 8)):
            rel(d + t + 1, b + j - 2 - t, [d + t], -1)
        if r > 8:
            cx(b + r - 8, d + 8)
    last = [b + 1] + ([d] if L > 1 else [])
    if cycle:
        rel(a, b, [d])
        frame(b, True)
        p = Counter()
        cube(p, 1 << a, 1 << control, 1 << b, carry)
        circuit.append(p)
    elif min(L, 10) % 2:
        # The other copies of this product have opposite orientations
        # in pairs. Attach its exact cube to the current output chain.
        for t in last:
            frame(t, True)
        p = Counter()
        cube(p, 1 << a, 1 << b, sum(1 << t for t in last), carry)
        circuit.append(p)
    else:
        rel(a, b, last)
    for t in sorted(active):
        frame(t, False)
    cx(control, a) if cycle else cx(a, b)
    # Exact parity cancellation on the open intervals.
    angles = {}
    runs = [Counter()]
    gates = []
    names = [1 << j for j in range(size)]
    serial = size
    for op in circuit:
        if isinstance(op, dict):
            for mask, value in op.items():
                if not mask:
                    continue
                key = 0
                for j in range(size):
                    if mask >> j & 1:
                        key ^= names[j]
                k, w, c = angles.get(key, (len(runs) - 1, mask, 0))
                angles[key] = k, w, c + value
        else:
            gates.append(op)
            runs.append(Counter())
            if op[0] == "H":
                names[op[1]] = 1 << serial
                serial += 1
            else:
                names[op[2]] ^= names[op[1]]
    for k, w, c in angles.values():
        runs[k][w] += c
    out = []
    for j, p in enumerate(runs):
        if p:
            out.extend(phase(size, p, 0))
        if j < len(gates):
            out.append(gates[j])
    return simplify(out)


def main(n):
    name = f"mod_adder_{1 << n}"
    w, g = reference(name)
    size = len(w)
    steps = []
    out = []
    for i in reversed(range(n)):
        raw = stage(n, i)
        data = extract(size, raw)
        candidate = min(
            [raw] + [schedule(size, data, k, 256) for k in range(3)],
            key=lambda x: metrics(size, x),
        )
        print(i, metrics(size, raw), metrics(size, candidate), flush=True)
        out.extend(candidate)
        steps.append((3 * (n - i - 1) ** 2 + 1, len(candidate)))
    if sum(a for a, b in steps) != len(g):
        raise ValueError("unexpected input shape")
    (BASE / "splits").mkdir(exist_ok=True)
    (BASE / "out").mkdir(exist_ok=True)
    (BASE / "splits" / (name + ".tsv")).write_text(
        "".join(f"{a}\t{b}\n" for a, b in steps)
    )
    write(name, w, out, BASE / "out" / (name + ".qc"))


def cycle_program():
    name = "cycle_17_3"
    w, raw = reference(name)
    blocks = []
    out = []
    for i in (2, 1, 0):
        stage_gates = stage(0, i, True)
        data = extract(len(w), stage_gates)
        block = min(
            [stage_gates] + [schedule(len(w), data, k, 48) for k in (0, 1, 3)],
            key=lambda g: metrics(len(w), g),
        )
        blocks.append((3 * (16 - i) ** 2 + 1, len(block)))
        out.extend(block)
    (BASE.parent / "splits" / f"{name}.tsv").write_text(
        "".join(f"{k}\t{r}\n" for k, r in blocks)
    )
    write(name, w, out)


if __name__ == "__main__":
    main(10)
    main(20)
    cycle_program()
