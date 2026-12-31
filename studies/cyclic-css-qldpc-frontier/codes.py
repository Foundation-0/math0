"""Binary CSS matrices as lists of zero-based data indices."""


class VerificationError(Exception):
    """Raised when an exact verification check fails."""

import json
from pathlib import Path
from collections import Counter

ROOT = Path(__file__).resolve().parent
BASE = json.loads((ROOT / "bases.json").read_text())
# lift, coefficient vector, target distance, template coloring
A = "110101000101111100100110000011111100000011110110011010001010"
B = "100101011011101101010010101001101010100110010100111100001001"
C = "000010101112212222210201000010101112212222210201"
LIFTS = {
    "P14": (14, [1, 12, 7, 7], 9, A),
    "P17": (17, [9, 7, 4, 4], 10, B),
    "P24": (24, [15, 1, 7, 13], 11, B),
    "Q20": (20, [13, 8, 17, 5, 6, 15], 10, C),
}
# Times per edge of the base, X first in row-major order, then Z.
ORDERS = {
    12: "230145453021032541523014315042314052125430541203204135034521",
    8: "624710530563247137016524241537605176034246325107",
}
IBM = {
    "BB72": (6, 6, 12, 6),
    "BB90": (15, 3, 8, 10),
    "BB108": (9, 6, 8, 10),
    "Gross": (12, 6, 12, 12),
    "BB288": (12, 12, 12, 18),
}


def bits(v):
    while v:
        b = v & -v
        yield b.bit_length() - 1
        v ^= b


def mask(row):
    return sum(1 << j for j in row)


def reduce_row(v, basis):
    while v and (p := v.bit_length() - 1) in basis:
        v ^= basis[p]
    return v


def echelon(rows):
    basis = {}
    for row in rows:
        v = reduce_row(row, basis)
        if v:
            basis[v.bit_length() - 1] = v
    return basis


def kernel(rows, n):
    b = echelon(rows)
    for j in range(n):
        if j not in b:
            v = 1 << j
            for p in sorted(b):
                if (b[p] & v).bit_count() % 2:
                    v |= 1 << p
            yield v


def quotient(h, g, n):
    """Basis of ker(h)/row(g)."""
    b = echelon(g)
    for v in kernel(h, n):
        u = reduce_row(v, b)
        if u:
            b[u.bit_length() - 1] = u
            yield v


def shift_space(l):
    # Gauge away the shifts of a spanning forest. Solve the remaining
    # integer equations by unit-pivot elimination before reduction mod P.
    template = BASE[str(l)]
    cols = template["columns"]
    t = len(cols)
    w = t // (l - 2)
    eq = []
    for a, b, c, d in template["pairs"]:
        v = [0] * t
        v[a] = v[d] = 1
        v[b] = v[c] = -1
        eq.append(v)
    up = {}

    def root(s):
        while s in up:
            s = up[s]
        return s

    for i, c in enumerate(cols):
        a, b = root(l + i // w), root(c)
        if a != b:
            up[a] = b
            v = [0] * t
            v[i] = 1
            eq.append(v)
    piv = []
    for j in range(t):
        k = len(piv)
        x = next((h for h in range(k, len(eq)) if abs(eq[h][j]) == 1), None)
        if x is None:
            continue
        piv.append(j)
        eq[k], eq[x] = eq[x], eq[k]
        if eq[k][j] < 0:
            eq[k] = [-a for a in eq[k]]
        for h, z in enumerate(eq):
            if h != k and z[j]:
                eq[h] = [a - z[j] * b for a, b in zip(z, eq[k])]
    if not (not any(any(r) for r in eq[len(piv) :])):
        raise VerificationError("codes.py:120: not any(any(r) for r in eq[len(piv) :])")
    for i in sorted(set(range(t)) - set(piv)):
        v = [0] * t
        v[i] = 1
        for j, r in zip(piv, eq):
            v[j] = -r[i]
        yield v


def lift(p, coeff, color):
    l = 12 if len(coeff) == 4 else 8
    space = list(shift_space(l))
    if not (len(coeff) == len(space)): raise VerificationError("codes.py:132: len(coeff) == len(space)")
    shift = [sum(a * b for a, b in zip(coeff, v)) % p for v in zip(*space)]
    template = BASE[str(l)]
    cols = template["columns"]
    w = len(cols) // (l - 2)
    for a, b, c, d in template["pairs"]:
        if not (cols[a] == cols[c] and cols[b] == cols[d]):
            raise VerificationError("codes.py:138: cols[a] == cols[c] and cols[b] == cols[d]")
        if not ((shift[a] - shift[b] - shift[c] + shift[d]) % p == 0):
            raise VerificationError("codes.py:139: (shift[a] - shift[b] - shift[c] + shift[d]) % p == 0")
    rows, times, layers = [], [], []
    for i in range(0, len(cols), w):
        for j in range(p):
            rows.append([cols[h] * p + (j + shift[h]) % p for h in range(i, i + w)])
            times.append(list(map(int, ORDERS[l][i : i + w])))
            layers.append(list(map(int, color[i : i + w])))
    m = len(rows) // 2
    return dict(
        n=l * p,
        X=rows[:m],
        Z=rows[m:],
        times=times,
        layers=layers,
        orbits=[p] * l,
        shifts=shift,
        coefficients=coeff,
    )


def bb(name):
    l, m, k, d = IBM[name]
    a = [(3, 0), (0, 1), (0, 2)]
    b = [(0, 3), (1, 0), (2, 0)]
    if name == "BB90":
        a[0] = (9, 0)
        b = [(0, 0), (2, 0), (7, 0)]
    if name == "BB288":
        a = [(3, 0), (0, 2), (0, 7)]
    t = l * m

    def row(i, u, v, sign):
        return [
            h * t + (i // m + sign * x) % l * m + (i % m + sign * y) % m
            for h, terms in enumerate((u, v))
            for x, y in terms
        ]

    return dict(
        n=2 * t,
        X=[row(i, a, b, 1) for i in range(t)],
        Z=[row(i, b, a, -1) for i in range(t)],
        times=[[5, 1, 6, 3, 2, 4]] * t + [[2, 3, 4, 0, 5, 1]] * t,
        layers=[[1, 0, 0, 1, 1, 0]] * t + [[1, 1, 0, 1, 0, 0]] * t,
        orbits=[t, t],
        target=d,
        k=k,
    )


def surface(d):
    rows = [[], []]
    times = [[], []]
    for i in range(-1, d):
        for j in range(-1, d):
            s = (i + j) % 2
            if (i in (-1, d - 1) and s == 0) or (j in (-1, d - 1) and s == 1):
                continue
            cells = [(i + a, j + b) for a in range(2) for b in range(2)]
            present = [h for h, (r, c) in enumerate(cells) if 0 <= r < d and 0 <= c < d]
            if len(present) >= 2:
                rows[s].append([cells[h][0] * d + cells[h][1] for h in present])
                times[s].append(
                    [([0, 2, 1, 3] if s == 0 else [0, 1, 2, 3])[h] for h in present]
                )
    return dict(
        n=d * d,
        X=rows[0],
        Z=rows[1],
        times=times[0] + times[1],
        layers=[[0] * len(row) for row in rows[0] + rows[1]],
        target=d,
        k=1,
    )


def make(name):
    if name in IBM:
        return bb(name)
    if name in LIFTS:
        p, coeff, d, c = LIFTS[name]
        a = lift(p, coeff, c)
        a.update(target=d, k=2 * p + (4 if name.startswith("Q") else 0))
        return a
    if not (name.startswith("S")): raise VerificationError("codes.py:223: name.startswith(\"S\")")
    return surface(int(name[1:]))


def audit(a):
    n = a["n"]
    x, z = a["X"], a["Z"]
    if not (all(len(set(r)) == len(r) and 0 <= min(r) <= max(r) < n for r in x + z)):
        raise VerificationError("codes.py:230: all(len(set(r)) == len(r) and 0 <= min(r) <= max(r) < n for r in x + z)")
    X, Z = list(map(mask, x)), list(map(mask, z))
    if not (all((r & s).bit_count() % 2 == 0 for r in X for s in Z)):
        raise VerificationError("codes.py:232: all((r & s).bit_count() % 2 == 0 for r in X for s in Z)")
    rx, rz = len(echelon(X)), len(echelon(Z))
    if not (n - rx - rz == a["k"]): raise VerificationError("codes.py:234: n - rx - rz == a[\"k\"]")
    if not (len(a["times"]) == len(a["layers"]) == len(x + z)):
        raise VerificationError("codes.py:235: len(a[\"times\"]) == len(a[\"layers\"]) == len(x + z)")
    used = set()
    maps = []
    for i, (r, t, c) in enumerate(zip(x + z, a["times"], a["layers"])):
        if not (len(r) == len(t) == len(set(t)) == len(c) and min(t) >= 0):
            raise VerificationError("codes.py:239: len(r) == len(t) == len(set(t)) == len(c) and min(t) >= 0")
        for q, j in zip(r, t):
            if not ((q, j) not in used): raise VerificationError("codes.py:241: (q, j) not in used")
            used.add((q, j))
        maps.append(dict(zip(r, t)))
    for u in maps[: len(x)]:
        for v in maps[len(x) :]:
            if not (sum(u[q] < v[q] for q in u.keys() & v.keys()) % 2 == 0):
                raise VerificationError("codes.py:246: sum(u[q] < v[q] for q in u.keys() & v.keys()) % 2 == 0")
    w = max(map(len, x + z))
    depth = max(t for q, t in used) + 1
    if not (w <= 8 and depth <= w + 2): raise VerificationError("codes.py:249: w <= 8 and depth <= w + 2")

    def degree(rows):
        count = Counter(q for r in rows for q in r)
        return dict(sorted(Counter(count[i] for i in range(n)).items()))

    return dict(
        ranks=[rx, rz],
        weights=dict(Counter(map(len, x + z))),
        w=w,
        degree=degree(x + z),
        degree_X=degree(x),
        degree_Z=degree(z),
        depth=depth,
    )
