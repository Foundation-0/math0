"""Synthesize Hamming medium using six-bit Boolean coordinates and Fourier outputs.

All masks are in little-endian order. A stage number counts nonlinear
steps in PROGRAM. Capture the frame immediately after the numbered step.
"""

from collections import Counter, defaultdict
from itertools import combinations_with_replacement
from pathlib import Path

BASE = Path(__file__).resolve().parent
DATA = "lmno01"
OUT = "abcdefghijk"
ONE = (1 << 64) - 1
SOURCE = (BASE.parent / "reference/qc/ham15-med.qc").read_text().splitlines()
WIRES = next(x.split()[1:] for x in SOURCE if x.startswith(".v "))
PROGRAM = (
    "no lm1 1n0 1n0 ol mo1 mno lon 1n0 lm1 10 0no 10 lm1 1n0 lm1 om 0n nl "
    "lmn nl lon nol nl lmn nl 0n ln0 0om ln0 lm1 1n0 lmo 1n0 lm1 on"
).split()
# Two factors are linear in the current frame except for the extra product
# at step 13. Compute and uncompute that product on the m wire.
PRODUCTS = [
    (0, 4, 9),
    (2, 16, 8),
    (7, 16, 8),
    (9, 3, 8),
    (9, 5, 8),
    (9, 48, 8),
    (13, 31, 8),
    (16, 20, 33),
    (22, 48, 8),
]


def start():
    return {w: sum(1 << j for j in range(64) if j >> i & 1) for i, w in enumerate(DATA)}


def act(x, w):
    if len(w) == 1:
        x[w] ^= ONE
    elif len(w) == 2:
        x[w[1]] ^= x[w[0]]
    else:
        x[w[2]] ^= x[w[0]] & x[w[1]]


def read():
    words = [
        "".join(line.split()[1:]) for line in SOURCE if line.startswith(("tof", "Z"))
    ]
    end = words.index("mn")
    x = start()
    for j, w in enumerate(OUT):
        x[w] = 1 << (64 + j)
    for w in words[:end]:
        act(x, w)
    for j, w in enumerate(OUT):
        if x[w] >> 64 != 1 << j:
            raise ValueError("unexpected payload matrix")
        x[w] &= ONE
    return x, words[end:]


def bits(n):
    return [i for i in range(n.bit_length()) if n >> i & 1]


def val(x, mask):
    r = 0
    for i in bits(mask):
        r ^= x[DATA[i]]
    return r


def reduce(z, m, k):
    while z and z.bit_length() in k:
        y, s = k[z.bit_length()]
        z ^= y
        m ^= s
    return z, m


def basis(cols):
    k = {}
    for i, (z, _) in enumerate(cols):
        v, s = reduce(z, 1 << i, k)
        if v:
            k[v.bit_length()] = v, s
    return k


def solve():
    target, tail = read()
    x = start()
    error = 0
    frames = [x.copy()]
    lengths = [0]
    for i, w in enumerate(PROGRAM):
        if len(w) == 3:
            error ^= x[w[0]] & x[w[1]] & x[w[2]]
        act(x, w)
        if len(w) == 3:
            frames.append(x.copy())
            lengths.append(i + 1)
    if any(target[w] != x[w] for w in DATA):
        raise ValueError("wrong final control state")
    cols = [(ONE, (0, ""))]
    signs = [(ONE, (0, ""))]
    for s, x in enumerate(frames):
        for a in DATA:
            cols.append((x[a], (s, a)))
        for a, b in combinations_with_replacement(DATA, 2):
            signs.append((x[a] & x[b], (s, a if a == b else a + b)))
    sign_basis = basis(signs)
    residue, repair = reduce(error, 0, sign_basis)
    if residue:
        raise ValueError("unrepaired sign")
    rank = len(basis(cols))
    product_frames = []
    for i, (s, u, v) in enumerate(PRODUCTS):
        y = frames[s].copy()
        if s == 13:
            y["m"] ^= val(y, 21) & y["1"]
        cols.append((val(y, u) & val(y, v), (s, i)))
        product_frames.append(y)
    k = basis(cols)
    print("linear rank", rank, "with products", len(k), "sign rank", len(sign_basis))
    taps = defaultdict(int)
    for i, w in enumerate(OUT):
        r, m = reduce(target[w], 0, k)
        if r:
            raise ValueError("missing output " + w)
        for j in bits(m):
            taps[cols[j][1]] ^= 1 << i
    return tail, lengths, [signs[i][1] for i in bits(repair)], taps, product_frames


def masks(src, basis):
    return "".join(basis[i] for i in bits(src))


def phases(taps, frames):
    # Move a common Fourier parity to the next cube. Merge identical
    # Boolean functions of the controls and the unmeasured Fourier outputs.
    offset = 0
    terms = {}
    for i, (s, a, b) in enumerate(PRODUCTS):
        w = taps[s, i]
        for j in range(8):
            d = (a if j & 1 else 0) ^ (b if j & 2 else 0)
            h = offset ^ (w if j & 4 else 0)
            z = val(frames[i], d)
            if not (z or h):
                continue
            key = (h, z)
            r, g, k = terms.get(key, (i, masks(d, DATA) + masks(h, OUT), 0))
            terms[key] = r, g, k + (1 if j.bit_count() % 2 else -1)
        offset ^= w
    return [(i, g, k % 8) for i, g, k in terms.values() if k % 8]


def build():
    tail, lengths, repair, taps, frames = solve()
    polys = phases(taps, frames)
    out = []

    def add(name, *pins):
        out.append(" ".join((name, *pins)))

    def cz(a, b):
        add("S", a)
        add("S", b)
        add("CNOT", a, b)
        add("S*", b)
        add("CNOT", a, b)

    def relative(a, b, t, adjoint=False):
        add("H", t)
        for j, w in enumerate([a, b, a, b]):
            add("T*" if j % 2 != adjoint else "T", t)
            for r in w:
                add("CNOT", r, t)
        add("H", t)

    for t in OUT:
        add("H", t)
    for i in range(len(PROGRAM) + 1):
        if i in lengths:
            s = lengths.index(i)
            for pos, q in repair:
                if s != pos:
                    continue
                if not q:
                    add("X", "a")
                    add("Z", "a")
                    add("X", "a")
                    add("Z", "a")
                elif len(q) == 1:
                    add("Z", q)
                else:
                    cz(*q)
            for c in ["", *DATA]:
                for j in bits(taps[s, c]):
                    if c:
                        cz(c, OUT[j])
                    else:
                        add("Z", OUT[j])
            if s == 13:
                relative("ln0", "1", "m")
            for idx, (pos, a, b) in enumerate(PRODUCTS):
                if pos != s:
                    continue
                for k, g, v in polys:
                    if k != idx:
                        continue
                    for q in g[1:]:
                        add("CNOT", q, g[0])
                    for name in ["", "T", "S", "S T", "Z", "Z T", "S*", "T*"][
                        v
                    ].split():
                        add(name, g[0])
                    for q in g[:0:-1]:
                        add("CNOT", q, g[0])
            if s == 13:
                relative("ln0", "1", "m", True)
        if i == len(PROGRAM):
            break
        w = PROGRAM[i]
        if len(w) == 3:
            add("S*", w[2])
            relative(*w)
            add("S", w[2])
        elif len(w) == 2:
            add("CNOT", *w)
        else:
            add("X", w)
    for t in OUT:
        add("H", t)
    for w in tail:
        add("CNOT", *w)
    return out


if __name__ == "__main__":
    gates = build()
    header = [".v " + " ".join(WIRES), ".i " + " ".join(WIRES), "BEGIN"]
    (BASE / "out").mkdir(exist_ok=True)
    (BASE / "out/ham15-med.qc").write_text("\n".join(header + gates + ["END", ""]))
    print("ham15-med", dict(Counter(g.split()[0] for g in gates)))
