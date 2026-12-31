"""Exact Fourier-target gadgets on unrestricted wires."""

from collections import Counter

from core import lempel, phase, reference, transform, write


def inverse(gates):
    adj = {"T": "T*", "T*": "T", "S": "S*", "S*": "S"}
    return [(adj.get(g, g), *q) for g, *q in reversed(gates)]


def relative(n, u, v, t):
    a, b, c = 1 << u, 1 << v, 1 << t
    return (
        [("H", t)] + phase(n, {c: 1, a ^ c: -1, b ^ c: -1, a ^ b ^ c: 1}) + [("H", t)]
    )


def mct(n, k):
    # R_k toggles k-2 auxiliary wires and its target by successive
    # prefix ANDs. Uncontrolled phases and auxiliary writes are undone
    # by R_k dagger, even on nonzero initial states.
    t = k - 2 + (n + 1) // 2
    if k == 2:
        return relative(n, 0, 1, t)
    p = (1 << t) ^ (1 << (t - 1))
    half = phase(n, {p: -1, p ^ (1 << (k - 1)): 1})
    return [("H", t)] + half + mct(n, k - 1) + inverse(half) + [("H", t)]


def barenco(k):
    n = 2 * k - 1
    r = mct(n, k - 1)
    a, b, c = 1 << (n - 2), 1 << (k - 1), 1 << (n - 1)
    kick = phase(n, {a: 1, a ^ b: -1, a ^ c: -1, a ^ b ^ c: 1})
    h = [("H", n - 1)]
    return h + kick + r + inverse(kick) + inverse(r) + h


def cube(s, x, y, z, t=0):
    for p, w in [
        (t, -1),
        (x ^ t, 1),
        (y ^ t, 1),
        (z ^ t, 1),
        (x ^ y ^ t, -1),
        (x ^ z ^ t, -1),
        (y ^ z ^ t, -1),
        (x ^ y ^ z ^ t, 1),
    ]:
        s[p] += w


def csum():
    # Each selector pair uses common control (right0 xor right1).
    # Advance a parity of the read-only inputs to overlap neighboring cubes.
    out = []
    stages = [
        [(0, 2, 4), (6, 8, 10), (14, 16, 18), (20, 22, 24)],
        [(4, 10, 12), (18, 24, 26)],
        [(12, 26, 28)],
    ]
    anchor = 0
    carry = Counter()
    for stage in stages:
        vals = Counter()
        h = []
        for x, y, t in stage:
            out.extend([("CNOT", y, t), ("CNOT", y, t + 1)])
            h.extend([("H", t), ("H", t + 1)])
            a, b, c = 1 << x, 1 << (x + 1), 3 << y
            # Lempel factor of x*u + y*v. The extended binary Gram
            # factor, translated by the first target, supplies the
            # parity labels. Finite differences choose signs with no
            # extra Clifford correction.
            local = Counter()
            cube(local, c, a, 1 << t, anchor)
            cube(local, c, b, 1 << (t + 1), anchor ^ a)
            basis = [b, 1 << (t + 1), a, 1 << t]
            columns = lempel([2, 1, 8, 4]) + [0]
            for col in columns:
                p = transform(basis, col) ^ anchor ^ (1 << t)
                for label in (p, p ^ c):
                    if abs(local[label]) != 1:
                        raise ValueError("Lempel sign")
                    vals[label] += local[label]
            anchor ^= a ^ b
        vals.update(carry)
        if len(stage) > 1:
            carry = Counter({anchor: vals.pop(anchor)})
        out.extend(h + phase(30, vals, 100) + h)
    return out


def vbe():
    # Majority(a,b,c) = b xor (a xor b)(b xor c).
    # Incoming work values remain unrestricted.
    out = []
    for i in (0, 3, 6):
        out.extend([("CNOT", i + 1, i + 2), ("CNOT", i + 1, i), ("CNOT", i + 1, i + 3)])
        if i != 6:
            out.extend(relative(10, i, i + 2, i + 3))
        else:
            terms = Counter()
            cube(terms, 1 << i, 1 << (i + 2), 1 << (i + 3))
            out.extend([("H", i + 3)] + phase(10, terms) + [("H", i + 3)])
        out.append(("CNOT", i + 1, i))
    out.append(("CNOT", 6, 8))
    for i in (3, 0):
        out.append(("CNOT", i + 1, i))
        out.extend(inverse(relative(10, i, i + 2, i + 3)))
        out.extend([("CNOT", i + 1, i), ("CNOT", i + 1, i + 3), ("CNOT", i, i + 2)])
    return out


def mod5():
    # (b+d)(e+c) + b+c+d+e+1
    out = [("X", 4)] + [("CNOT", i, 4) for i in range(4)]
    p = Counter()
    cube(p, 5, 10, 16)
    return out + [("H", 4)] + phase(5, p) + [("H", 4)]


def direct():
    for k in [3, 4, 5, 10]:
        name = f"barenco_tof_{k}"
        write(name, reference(name)[0], barenco(k))
    for name, gates in [
        ("csum_mux_9", csum()),
        ("mod5_4", mod5()),
        ("vbe_adder_3", vbe()),
        ("grover_5", [("X", 5)] + [("H", j) for j in range(6)]),
    ]:
        write(name, reference(name)[0], gates)


if __name__ == "__main__":
    direct()
