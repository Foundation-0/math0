"""Exact changes of basis, CRT and interpolation for the pinned multipliers."""

import json
from collections import Counter

from core import (
    ROOT,
    bits,
    correction,
    layers,
    optimize,
    reference,
    stats,
    transform,
    write,
)

# Source polynomial of each licensed parity list (low coefficients).
MOD = {2: 3, 3: 3, 4: 3, 5: 5, 6: 3, 7: 3, 8: 27, 9: 17, 10: 9, 16: 43}


def product(x, y):
    return transform([x << i for i in range(y.bit_length())], y)


def divide(x, y):
    q = 0
    while x.bit_length() >= y.bit_length():
        t = x.bit_length() - y.bit_length()
        x ^= y << t
        q ^= 1 << t
    return q, x


def inverse(a):
    rows = {}
    for i, v in enumerate(a):
        c = 1 << i
        while v and v.bit_length() in rows:
            x, y = rows[v.bit_length()]
            v ^= x
            c ^= y
        if not v:
            raise ValueError("singular")
        rows[v.bit_length()] = v, c
    out = []
    for i in range(len(a)):
        v, c = 1 << i, 0
        while v:
            x, y = rows[v.bit_length()]
            v ^= x
            c ^= y
        out.append(c)
    return out


def transpose(a, m):
    return [sum((v >> k & 1) << i for i, v in enumerate(a)) for k in range(m)]


class Field:
    def __init__(self, f):
        self.f = f
        self.n = f.bit_length() - 1
        self.size = 1 << self.n

    def mul(self, x, y):
        # Operate on small operands when one argument is sparse.
        if x.bit_count() < y.bit_count():
            x, y = y, x
        z = 0
        for i in bits(y):
            z ^= x << i
        return divide(z, self.f)[1]

    def power(self, x, k):
        y = 1
        while k:
            if k & 1:
                y = self.mul(y, x)
            x = self.mul(x, x)
            k >>= 1
        return y

    def sub(self, d):
        # Deterministically find an embedding of the d-bit seed field.
        g = (self.size - 1) // ((1 << d) - 1)
        poly = MOD[d] | (1 << d)
        for i in range(2, self.size):
            a = self.power(i, g)
            if a in (0, 1):
                continue
            b = [1]
            for _ in range(d):
                b.append(self.mul(a, b[-1]))
            if not transform(b, poly):
                return b[:-1]
            # Try powers in the small subgroup before the next lift.
            if d != self.n:
                v = a
                for _ in range((1 << d) - 2):
                    v = self.mul(v, a)
                    if v == 1:
                        break
                    b = [1]
                    for j in range(d):
                        b.append(self.mul(v, b[-1]))
                    if not transform(b, poly):
                        return b[:-1]
        raise ValueError("no embedding")


def seed(d):
    s = json.loads((ROOT / f"seeds/m{d}.json").read_bytes())
    return [int(p[::-1], 2) for p in s["columns"]]


def change(cols, n, input_rows, output_cols):
    coord = (
        input_rows + [x << n for x in input_rows] + [x << (2 * n) for x in output_cols]
    )
    return [transform(coord, x) for x in cols]


def small(field):
    n = field.n
    basis = [1 << i for i in range(n)] if field.f == (1 << n) | MOD[n] else field.sub(n)
    steps = {
        4: 256,
        5: 25000,
        6: 12000,
        7: 12000,
        8: 9000,
        9: 6000,
        10: 4000,
        16: 300,
    }.get(n, 0)
    raw = seed(n)
    best = optimize(raw, steps)
    if len(best) == len(raw):
        best = raw
    return change(best, n, transpose(inverse(basis), n), basis)


def join(groups, chain=False):
    """Translate each even zero-padded group to overlap the preceding one."""
    s = set()
    last = 0
    for group in groups:
        if len(group) % 2 == 0:
            raise ValueError("expected odd support")
        offset = (
            (last if chain else min(s - {0}, key=lambda x: (x.bit_count(), x)))
            if s
            else 0
        )
        last = offset ^ min(group, key=lambda x: (x.bit_count(), x))
        s.symmetric_difference_update([offset] + [p ^ offset for p in group])
    return sorted(s - {0})


def tower(F, split=False):
    # For m/4 coefficients over K=GF(16), take the leading coefficient
    # at infinity, then K points and conjugate pairs in its quadratic extension.
    n = F.n
    base = F.sub(4)
    k = n // 4
    tower_basis = [F.mul(1 << (i // 4), base[i % 4]) for i in range(n)]
    coords = inverse(tower_basis)
    points = [transform(base, i) for i in range(min(16, 2 * k - 2))]
    extra = []
    if 2 * k - 2 > 16:
        quad = F.sub(8)
        for i in range(256):
            u = transform(quad, i)
            v = F.power(u, 16)
            if u < v:
                extra.append((u, v))
                points.extend((u, v))
            if len(points) == 2 * k - 2:
                break
    if len(points) != 2 * k - 2:
        raise ValueError("interpolation")
    inv_cache = {}

    def reciprocal(x):
        if x not in inv_cache:
            # Differences of points lie in the subfield.
            inv_cache[x] = F.power(x, 254 if extra else 14)
        return inv_cache[x]

    def lagrange(z):
        factor = 1
        for p in points:
            if p != z:
                factor = F.mul(factor, 2 ^ p)
                if z is not None:
                    factor = F.mul(factor, reciprocal(p ^ z))
        return factor

    def lift(z, other=None):
        b = base if other is None else quad
        d = len(b)
        dictionary = {transform(b, i): i for i in range(1 << d)}
        if z is None:
            evaluation = [0] * (n - 4) + base
        else:
            evaluation = [F.mul(F.power(z, i // 4), base[i % 4]) for i in range(n)]
        images = [dictionary[transform(evaluation, c)] for c in coords]
        factor = lagrange(z)
        post = [F.mul(factor, v) for v in b]
        if other is not None:
            factor2 = lagrange(other)
            post = [x ^ F.mul(factor2, F.power(v, 16)) for x, v in zip(post, b)]
        return change(seed(d), n, transpose(images, d), post)

    groups = [lift(None)] + [lift(z) for z in points[:16]]
    groups.extend(lift(a, b) for a, b in extra)
    return groups if split else join(groups)


def truncated():
    # High terms above degree 5 vanish in F2[t]/t^6.
    a = set()
    for i in range(6):
        for j in range(6 - i):
            u, v, w = 1 << i, 1 << (6 + j), 1 << (12 + i + j)
            a.symmetric_difference_update([u, v, w, u ^ v, v ^ w, w ^ u, u ^ v ^ w])
    best = min((optimize(a, 2400, s) for s in range(1, 18, 2)), key=len)
    # t = x+1 on input and x = t+1 on output.
    basis = [1]
    for _ in range(5):
        basis.append(product(basis[-1], 3))
    return change(best, 6, transpose(basis, 6), basis)


def crt32(p):
    # (x+1)^6, then four irreducible factors.
    factors = [0x55, 7, 11, 0x3D5, 0x154B]
    basis, reductions = [], []
    for f in factors:
        m = f.bit_length() - 1
        rows = transpose([divide(1 << i, f)[1] for i in range(32)], m)
        reductions.append(rows)
        basis.extend(rows)
    if len(basis) != 32 or any(divide(p, f)[1] for f in factors):
        raise ValueError("CRT factorization")
    reconstruct = transpose(inverse(basis), 32)
    start = 0
    groups = []
    for f, rows in zip(factors, reductions):
        m = len(rows)

        def lifted(points):
            return change(points, 32, rows, reconstruct[start : start + m])

        if m == 12:
            # Interleave this tower with the other factors. A translated
            # copy can occupy one additional dimension per independent
            # offset, so no single dense component dictates layer count.
            components = [lifted(part) for part in tower(Field(f), True)]
            break
        groups.append(lifted(truncated() if m == 6 else small(Field(f))))
        start += m
    pieces = []
    for i, block in enumerate(components):
        pieces.append(block)
        if i < len(groups):
            pieces.append(groups[i])
    return join(pieces, chain=True)


def build(n):
    name = f"gf2^{n}_mult"
    wires, raw = reference(name)
    linear = [g for g in raw if g[0] == "CNOT"]
    p = 1
    for _, a, b in linear:
        p ^= ((p >> (a - 2 * n)) & 1) << (b - 2 * n)
    F = Field((1 << n) | p)
    support = crt32(F.f) if n == 32 else tower(F) if n > 32 else small(F)
    h = [("H", i) for i in range(2 * n, 3 * n)]
    program = linear + h
    program.extend(layers(support, 3 * n, seed=11))
    program.extend(correction(3 * n, Counter({x: -1 for x in support})))
    program.extend(h)
    write(name, wires, program)


if __name__ == "__main__":
    import sys

    for n in list(map(int, sys.argv[1:])) or [
        4,
        5,
        6,
        7,
        8,
        9,
        10,
        16,
        32,
        64,
        128,
        256,
    ]:
        build(n)
    print("search counters", *stats)
