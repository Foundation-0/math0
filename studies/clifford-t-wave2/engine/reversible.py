"""Compile mirrored product ladders, hidden-weight cycles and simple gates."""

from collections import Counter
from functools import lru_cache

from core import metrics, phase, reference, write
from fold import extract, refine, reorder, schedule, simplify
from gadgets import cube, inverse, mct, relative


# A local reversible op is (controls...,target), in positive polarity.
def ladder(word):
    x = word[:2] + str(len(word) - 4)
    gates = [x]
    for i in range(2, len(word) - 2):
        gates.append(x[-1] + word[i] + str(len(word) - 3 - i))
        x = gates[-1]
    return gates + [x[-1] + word[-2:]] + gates[::-1]


def templates():
    # First family. A change on a is propagated through a dirty ladder
    # twice. Only its Boolean derivative contributes.
    for bridge, main, j, k, l in [
        ("", "bcdea", "f", "g", "h"),
        ("g", "bcdefa", "h", "i", "j"),
        ("gh", "bcdefa", "i", "j", "k"),
        ("hi", "bcdefga", "j", "k", "l"),
    ]:

        def side(target):
            w = "a" + bridge + j + target
            return [w] if len(w) == 3 else ladder(w)

        J = [l + k + j if bridge else k + l + j]
        a, b, q = side(l), side(k), ladder(main)
        yield (
            J + a + q + a + J + b + q + b,
            (q[: len(q) // 2], "0" + main[-2] + bridge, j + k + l),
        )
    # Third family. Controlled four-cycle on (b,c).
    for bridge, main in [("d", "efgha"), ("def", "ghijkla")]:
        a, b, q = "a" + bridge + "c", "ac" + bridge + "b", ladder(main)
        a = [a] if len(a) == 3 else ladder(a)
        b = ladder(b)
        yield a + q + a + b + q + b, (q[: len(q) // 2], "0" + main[-2] + bridge, "cb")


def permute(gates, indices):
    return [(op, *(indices[i] for i in args)) for op, *args in gates]


@lru_cache(None)
def full(n, a, b, t):
    coeff = Counter()
    cube(coeff, 1 << a, 1 << b, 1 << t)
    return [("H", t)] + phase(n, coeff, 0) + [("H", t)]


def kick(n, t, a, b):
    # Four terms retaining t. The omitted -2ab cancels across the echo.
    u, v, w = 1 << t, 1 << a, 1 << b
    return phase(n, {u: 1, u ^ v: -1, u ^ w: -1, u ^ v ^ w: 1}, 0)


def echo(n, prep, ctrl, payload):
    before = sum((relative(n, *g) for g in prep), [])
    k = len(ctrl)
    dirty = [i for i in range(n) if i not in ctrl + payload][: k - 1]
    if len(dirty) != k - 1:
        raise ValueError("dirty budget")
    r = permute(mct(2 * k - 1, k), ctrl + dirty)
    t = dirty[-1]
    if len(payload) == 3:
        j, b, a = payload
        J = full(n, a, b, j)
        ha, hb = [("H", a)], [("H", b)]
        A, B = kick(n, t, j, a), kick(n, t, j, b)
        mid = (
            J + ha + A + r + inverse(A) + ha + J + hb + B + inverse(r) + inverse(B) + hb
        )
    else:
        a, b = payload
        A = [("CNOT", t, a)]
        hb = [("H", b)]
        B = kick(n, t, a, b)
        mid = A + r + A + hb + B + inverse(r) + inverse(B) + hb
    return before + mid + inverse(before)


def classical(raw):
    result = []
    i = 0
    while i < len(raw):
        g, *q = raw[i]
        if g == "H":
            _, x, y, t = raw[i + 1]
            if raw[i + 1][0] != "CCZ" or q != [t] or raw[i] != raw[i + 2]:
                raise ValueError("unrecognized Fourier sandwich")
            if x == t or y == t or x == y:
                result.append(((y if x == t else x, t), 3))
            else:
                result.append(((x, y, t), 3))
            i += 3
        else:
            if g not in ("X", "CNOT", "CCX"):
                raise ValueError(g)
            result.append((tuple(q), 1))
            i += 1
    return result


def combine(ops):
    # Cancellation through commuting gates. A shared control pair on
    # distinct targets costs one product between linear fanout gates.
    result = []
    for q in ops:
        for j in reversed(range(len(result))):
            p = result[j]
            if p[-1] in q[:-1] or q[-1] in p[:-1]:
                break
            if p[-1] == q[-1] and set(p[:-1]) == set(q[:-1]):
                del result[j]
                break
        else:
            result.append(q)
            continue
        if p[-1] in q[:-1] or q[-1] in p[:-1]:
            result.append(q)
    fused = []
    for q in result:
        if len(q) == 3 and fused and len(fused[-1]) == 3:
            a, b, t = fused[-1]
            if set(q[:2]) == {a, b}:
                fused.pop()
                fused.extend([(t, q[-1]), (a, b, t), (t, q[-1])])
                continue
            if q[-1] == t and len({a, b, *q[:2]}) == 3:
                common = next(iter({a, b} & set(q[:2])))
                x, y = sorted({a, b, *q[:2]} - {common})
                fused.pop()
                fused.extend([(x, y), (common, y, t), (x, y)])
                continue
        fused.append(q)
    return fused


def sandwich(n, ops):
    # Exact free algebra on the wire values. Products can be hash-consed:
    # identical argument expressions imply identical Boolean functions.
    ops = combine(ops)
    wires = [2 << i for i in range(n)]
    cache = {}
    signs = {}
    terms = {}
    for j, q in enumerate(ops):
        if len(q) == 3:
            a, b, t = q
            u, v = wires[a], wires[b]
            pair = tuple(sorted([u, v]))
            value = cache.setdefault(pair, 2 << (n + len(cache)))
            sign = signs.get(pair, 1)
            signs[pair] = -sign
            for p, z, w in [
                (u, 1 << a, sign),
                (v, 1 << b, sign),
                (u ^ v, (1 << a) | (1 << b), -sign),
            ]:
                mask = p >> 1
                s = -1 if p & 1 else 1
                i, x, h, c = terms.get(mask, (j, z, s, 0))
                terms[mask] = i, x, h, c + w * s
            wires[t] ^= value
        elif len(q) == 2:
            wires[q[1]] ^= wires[q[0]]
        else:
            wires[q[0]] ^= 1
    phases = [Counter() for _ in ops]
    for j, x, h, c in terms.values():
        if c % 8:
            phases[j][x] += c * h
    result = []
    signs.clear()
    wires = [2 << i for i in range(n)]
    for q, p in zip(ops, phases):
        t = q[-1]
        if len(q) == 3:
            a, b, _ = q
            pair = tuple(sorted([wires[a], wires[b]]))
            sign = signs.get(pair, 1)
            signs[pair] = -sign
            u, v, w = 1 << a, 1 << b, 1 << t
            for z, c in [(w, 1), (w ^ u, -1), (w ^ v, -1), (w ^ u ^ v, 1)]:
                p[z] += sign * c
            result.append(("H", t))
            result.extend(phase(n, p, 0))
            result.append(("H", t))
            wires[t] ^= cache[pair]
        elif len(q) == 2:
            result.append(("CNOT", *q))
            wires[t] ^= wires[q[0]]
        else:
            result.append(("X", t))
            wires[t] ^= 1
    return result


def pipeline(ops, n):
    # Reorder commuting H on distinct cleanly separated target intervals.
    out = simplify(ops)
    for v in [ops, reorder(reorder(ops), True)]:
        data = extract(n, v)
        for ix in [0, 1, 3]:
            z = schedule(n, data, ix, 0)
            if metrics(n, z) < metrics(n, out):
                out = z
    return out


def tof(k):
    name = f"tof_{k}"
    w, g = reference(name)
    n = len(w)
    cc = [x[1:] for x in g if x[0] == "CCZ"]
    early, late = [], []
    for a, b, t in cc[: len(cc) // 2]:
        a, b = sorted((a, b))
        early += [("H", t)] + phase(n, {1 << t: 1, (1 << a) ^ (1 << t): -1})
        p = (1 << b) ^ (1 << t)
        late += phase(n, {p: -1, p ^ (1 << a): 1}) + [("H", t)]
    a, b, t = cc[len(cc) // 2]
    a, b = sorted((a, b))
    u, v, z = 1 << a, 1 << b, 1 << t
    early += [("H", t)] + phase(n, {z: 1, z ^ u: -1})
    center = phase(n, {v: 1, v ^ z: -1, v ^ u: -1, v ^ u ^ z: 1})
    g = early + late + center + inverse(late)
    # Opening gates in early must be inverted except for their center pair.
    # The center has an independent leftover T on a.
    pre = []
    for x in early[::-1]:
        if x == ("H", t):
            break
        pre.append(x)
    uncompute = inverse(early[: len(early) - len(pre) - 1])
    g += [("T", a), ("H", t)] + uncompute
    write(name, w, refine(n, g, 4))
