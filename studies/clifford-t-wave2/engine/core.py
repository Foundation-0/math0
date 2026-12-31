"""Parity optimization, exact matroid partition and circuit emission."""

import ctypes as ct
import os
import random
import subprocess
import tempfile
from collections import Counter, deque
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
U, I = ct.c_uint64, ct.c_int
with tempfile.TemporaryDirectory() as t:
    so = Path(t) / "flip.so"
    subprocess.run(
        [
            os.environ.get("CC", "cc"),
            "-std=c11",
            "-shared",
            "-fPIC",
            "-O3",
            "-Wall",
            "-Wextra",
            "-Werror",
            str(ROOT / "engine/flip.c"),
            "-o",
            str(so),
        ],
        check=True,
    )
    lib = ct.CDLL(str(so))
lib.flip.argtypes = [ct.POINTER(U), I, I, I, U, ct.POINTER(I)]
lib.lempel.argtypes = [ct.POINTER(U), I, ct.POINTER(U)]
stats = (I * 4)()


def optimize(labels, steps=256, seed=73):
    a = sorted(labels)
    n = max(a, default=0).bit_length()
    if len(a) < 7 or not steps:
        return a
    if n > 96 or len(a) > 636:
        raise ValueError("use a smaller window")
    v = (U * (2 * len(a)))(*(w for x in a for w in (x, x >> 64)))
    m = lib.flip(v, len(a), n, steps, seed, stats)
    if m < 0:
        raise ValueError("optimizer capacity")
    return [v[2 * i] + (v[2 * i + 1] << 64) for i in range(m)]


def lempel(gram):
    n = len(gram)
    out = (U * (n + 1))()
    m = lib.lempel((U * n)(*gram), n, out)
    if m < 0:
        raise ValueError("Lempel capacity")
    return out[:m]


def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b


def transform(rows, mask):
    r = 0
    for i in bits(mask):
        r ^= rows[i]
    return r


def read(path):
    tokens = [
        s.split()
        for s in path.read_text().splitlines()
        if s.strip() and not s.startswith("#")
    ]
    names = tokens[0][1:]
    ids = {x: i for i, x in enumerate(names)}
    rename = {"P": "S", "P*": "S*"}
    g = []
    for name, *args in tokens[tokens.index(["BEGIN"]) + 1 : -1]:
        if name == "tof":
            name = "CNOT" if len(args) == 2 else "CCX"
        elif name in ("Z", "Zd") and len(args) == 3:
            name = "CCZ"
        g.append((rename.get(name, name), *(ids[a] for a in args)))
    return names, g


def reference(name):
    return read(ROOT / "reference/qc" / (name + ".qc"))


def metrics(n, ops):
    times = [0] * n
    t = cx = 0
    for op, i, *q in ops:
        if op == "CNOT":
            times[i] = times[q[0]] = max(times[i], times[q[0]])
            cx += 1
        elif op in ("T", "T*"):
            t += 1
            times[i] += 1
    return t, max(times), cx


def write(name, wires, gates, path=None):
    dest = path or ROOT / "circuits" / (name + ".qc")
    words = " ".join(wires)
    with dest.open("w") as f:
        f.write(f".v {words}\n.i {words}\nBEGIN\n")
        for op, i, *q in gates:
            f.write(op + " " + wires[i] + ((" " + wires[q[0]]) if q else "") + "\n")
        f.write("END\n")
    print(name, *metrics(len(wires), gates), flush=True)


class Independent:
    """Keep pivot rows and the unique expansion in original elements."""

    def __init__(self, group=()):
        self.rows = {}
        self.items = []
        for v in group:
            z, mask = self.reduce(v)
            self.push(v, z, mask)

    def reduce(self, v):
        m = 0
        while v:
            pair = self.rows.get(v.bit_length())
            if pair is None:
                break
            x, u = pair
            v ^= x
            m ^= u
        return v, m

    def push(self, v, z, m):
        if not z:
            raise ValueError("dependent layer")
        self.rows[z.bit_length()] = z, m | (1 << len(self.items))
        self.items.append(v)


def partition(data, seed=0):
    """Minimum number of independent classes via Edmonds' shortest augmenting path."""
    src = list(data)
    if not src:
        return []
    if seed:
        random.Random(seed).shuffle(src)
    r = Independent()
    for v in src:
        z, m = r.reduce(v)
        if z:
            r.push(v, z, m)
    rank = len(r.items)
    groups = [Independent() for _ in range((len(src) + rank - 1) // rank)]
    for ix, new in enumerate(src):
        for j in range(len(groups)):
            b = groups[(ix + j) % len(groups)]
            if len(b.items) < rank:
                z, m = b.reduce(new)
                if z:
                    b.push(new, z, m)
                    break
        else:
            queue = deque([new])
            pred = {new: None}
            found = False
            while queue and not found:
                v = queue.popleft()
                for k, b in enumerate(groups):
                    z, m = b.reduce(v)
                    if z:
                        b.push(v, z, m)
                        changed = set()
                        while pred[v]:
                            parent, cls, pos = pred[v]
                            groups[cls].items[pos] = parent
                            changed.add(cls)
                            v = parent
                        for cls in changed:
                            groups[cls] = Independent(groups[cls].items)
                        found = True
                        break
                    for pos in bits(m):
                        w = b.items[pos]
                        if w not in pred:
                            pred[w] = v, k, pos
                            queue.append(w)
            if not found:
                groups.append(Independent([new]))
    return [g.items for g in groups]


def prepare(layer, n):
    """Reduce independent rows to unit rows. Unused pivots are free wires.
    Return parity wire numbers and operations from the basis to those rows."""
    work = list(layer)
    active = list(range(len(layer)))
    pivot = [None] * len(layer)
    ops = []
    order = []
    panel = 1 if n < 50 else max(2, n.bit_length() - 3)
    for start in range(0, n, panel):
        if not active:
            break
        if panel > 1:
            # Cancel duplicate panel patterns before pivoting.
            existing = {}
            for i in active:
                u = (work[i] >> start) & ((1 << panel) - 1)
                if u in existing:
                    k = existing[u]
                    work[i] ^= work[k]
                    ops.append((k, i))
                elif u:
                    existing[u] = i
        for col in range(start, min(n, start + panel)):
            use = [i for i in active if work[i] >> col & 1]
            if not use:
                continue
            k = min(use, key=lambda i: work[i].bit_count())
            pivot[k] = col
            order.append(k)
            active.remove(k)
            for i in use:
                if i != k:
                    work[i] ^= work[k]
                    ops.append((k, i))
    if active:
        raise ValueError("matroid failure")
    build = [
        ("CNOT", q, pivot[i]) for i in order for q in bits(work[i] ^ (1 << pivot[i]))
    ]
    if n >= 96:
        # Fill unused rows with coordinate vectors. Reduce the transpose
        # of the resulting unit upper triangular matrix by row panels.
        # Reversing transposed elimination gives the same gate order
        # with exchanged controls and targets.
        transposed = [1 << j for j in range(n)]
        for i in order:
            for j in bits(work[i] ^ (1 << pivot[i])):
                transposed[j] |= 1 << pivot[i]
        alt = []
        for start in range(0, n, panel):
            stop = min(start + panel, n)
            existing = {}
            for j in range(start, n):
                part = (transposed[j] >> start) & ((1 << panel) - 1)
                if not part:
                    continue
                if part in existing:
                    k = existing[part]
                    transposed[j] ^= transposed[k]
                    alt.append(("CNOT", j, k))
                else:
                    existing[part] = j
            for i in range(start, stop):
                for j in range(i + 1, n):
                    if transposed[j] >> i & 1:
                        transposed[j] ^= transposed[i]
                        alt.append(("CNOT", j, i))
        if any(x != 1 << i for i, x in enumerate(transposed)):
            raise ValueError("panel elimination")
        if len(alt) < len(build):
            build = alt
    build.extend(("CNOT", pivot[a], pivot[b]) for a, b in reversed(ops))
    return pivot, build


def layers(odd, n, signs=None, seed=0):
    result = []
    for layer in partition(odd, seed):
        wires, cx = prepare(layer, n)
        result.extend(cx)
        result.extend(
            ("T*" if signs and signs[x] == -1 else "T", i) for i, x in zip(wires, layer)
        )
        result.extend(reversed(cx))
    return result


def cz(a, b):
    return [("S", a), ("S", b), ("CNOT", a, b), ("S*", b), ("CNOT", a, b)]


def correction(n, terms):
    """Linear/quadratic residual supplied by weighted parity masks.
    For dense inputs transpose the supports before taking intersections."""
    pos = []
    neg = []
    for p, c in terms.items():
        c = (c + 4) % 8 - 4
        (pos if c > 0 else neg).extend([p] * abs(c))

    def transpose(label):
        row = [0] * n
        for k, v in enumerate(label):
            for i in bits(v):
                row[i] |= 1 << k
        return row

    a, b = transpose(pos), transpose(neg)
    ops = []
    for i in range(n):
        v = (a[i].bit_count() - b[i].bit_count()) % 8
        if v & 1:
            raise ValueError("linear residue")
        if v:
            ops.append(({2: "S", 4: "Z", 6: "S*"}[v], i))
        star = []
        for j in range(i + 1, n):
            w = ((a[i] & a[j]).bit_count() - (b[i] & b[j]).bit_count()) % 4
            if w & 1:
                raise ValueError("quadratic residue")
            if w:
                star.append(j)
        if star:
            gather = [("CNOT", j, star[0]) for j in star[1:]]
            ops.extend(gather)
            ops.extend(cz(i, star[0]))
            ops.extend(reversed(gather))
    return ops


def phase(n, terms, steps=128, seed=73):
    terms = Counter(terms)
    odd = [p for p, x in terms.items() if p and x % 2]
    support = optimize(odd, steps, seed)
    signs = {p: (-1 if terms[p] % 8 in (3, 7) else 1) for p in support}
    terms.subtract(signs)
    return layers(support, n, signs) + correction(n, terms)
