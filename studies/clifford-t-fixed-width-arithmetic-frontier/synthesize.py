"""Deterministic constructor. Consumes only inputs/data, no verification code."""

import json
import re
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path

proc = None
search = {}


def engine(cmd, *values):
    print(cmd, *values, file=proc.stdin, flush=True)
    s = proc.stdout.readline()
    if not s:
        raise RuntimeError("engine stopped")
    return list(map(int, s.split()))


def read(name):
    lines = Path("door32", name + ".qasm").read_text().splitlines()
    return int(re.search(r"\d+", lines[2])[0]), [
        (s.split()[0], *map(int, re.findall(r"\[(\d+)\]", s))) for s in lines[3:]
    ]


def source(name):
    src = Path("refs", name + ".qc").read_text()
    wires = src.splitlines()[0].split()[1:]
    gates = []
    for s in src.split("BEGIN")[1].split("END")[0].splitlines():
        if not s.strip():
            continue
        op, *q = s.split()
        gates.append(
            (
                {"tof": "cx", "X": "x", "H": "h", "Z": "ccx", "Zd": "ccx"}[op],
                *(wires.index(w) for w in q),
            )
        )
    return wires, gates


def save(name, n, g):
    src = 'OPENQASM 2.0;\ninclude "qelib1.inc";\nqreg q[%d];\n' % n
    src += "".join(k + " " + ",".join("q[%d]" % v for v in idx) + ";\n" for k, *idx in g)
    Path("circuits", name + ".qasm").write_text(src)
    print(name, n, score(g), flush=True)


def clocks(ops):
    depth = Counter()
    for k, *q in ops:
        t = max(depth[i] for i in q) + (k in ("t", "tdg"))
        for i in q:
            depth[i] = t
    return depth


def score(ops):
    return (
        sum(o[0] in ("t", "tdg") for o in ops),
        max(clocks(ops).values(), default=0),
        sum(o[0] == "cx" for o in ops),
    )


def dagger(g):
    return [
        ({"t": "tdg", "tdg": "t", "s": "sdg", "sdg": "s"}.get(k, k), *q) for k, *q in reversed(g)
    ]


def B(i):
    return 1 << i


def bits(x):
    while x:
        i = (x & -x).bit_length() - 1
        yield i
        x ^= 1 << i


def xor(seq):
    v = 0
    for a in seq:
        v ^= a
    return v


def put(t, u, a, b, c, s=1):
    for i in range(8):
        v = u ^ (a if i & 1 else 0) ^ (b if i & 2 else 0) ^ (c if i & 4 else 0)
        if v:
            t[v] += s if i.bit_count() % 2 else -s


def rot(i, a):
    return [
        (k, i)
        for k in [(), ("t",), ("s",), ("s", "t"), ("z",), ("sdg", "tdg"), ("sdg",), ("tdg",)][a % 8]
    ]


@lru_cache(None)
def routes(n, terms, levels, trials):
    flat = iter(engine("route", n, len(terms), trials, *terms, *levels))
    options = []
    while (d := next(flat)) >= 0:
        c = next(flat)
        ops = [(next(flat), next(flat)) for _ in range(next(flat))]
        options.append((d, c, ops))
    return options


def route(p, arrival=None, weight=4, trials=240, allnets=False):
    p = {k: v for k, v in p.items() if v % 8}
    if not p:
        return []
    qs = sorted(set(i for k in p for i in bits(k)))
    masks = {sum(B(qs.index(i)) for i in bits(k)): v for k, v in p.items()}
    if any(v % 2 == 0 for v in masks.values()):
        raise ValueError(p)
    start = [arrival[i] if arrival is not None else 0 for i in qs]
    origin = min(start)
    options = routes(len(qs), tuple(sorted(masks)), tuple(i - origin for i in start), trials)

    def expand(path):
        labels = [B(j) for j in range(len(qs))]
        seq = []
        seen = set()
        for a, b in path:
            if a < 0:
                v = labels[b]
                seq += rot(qs[b], masks[v])
                seen.add(v)
            else:
                seq.append(("cx", qs[a], qs[b]))
                labels[b] ^= labels[a]
        if seen != set(masks) or labels != [B(i) for i in range(len(qs))]:
            raise ValueError("routing")
        return seq

    if allnets:
        return [expand(x[2]) for x in options]
    return expand(min(options, key=lambda a: (a[0] * weight + a[1], a[0]))[2])


def todd(n, x):
    ans = engine("todd", n, len(x), 0, *x)
    if ans[0] != len(ans) - 1:
        raise RuntimeError("todd")
    return ans[1:]


def mul(a, b, mod):
    n = mod.bit_length() - 1
    c = 0
    while b:
        if b & 1:
            c ^= a
        a <<= 1
        if a >> n:
            a ^= mod
        b >>= 1
    return c


def transform(m, cols, seedmod, mod):
    if seedmod == mod:
        return cols
    # Isomorphism from the seed polynomial basis into the QC field.
    for r in range(1, 1 << m):
        powers = [1]
        for j in range(m):
            powers.append(mul(powers[-1], r, mod))
        if not xor(powers[j] for j in bits(seedmod)):
            break
    else:
        raise ValueError("field")
    val = [xor(powers[j] for j in bits(i)) for i in range(1 << m)]
    inverse = [val.index(B(i)) for i in range(m)]

    def compose(x):
        return sum(B(i) for i, u in enumerate(inverse) if (u & x).bit_count() % 2)

    mask = B(m) - 1
    return [
        compose(x & mask) | (compose(x >> m & mask) << m) | (val[x >> (2 * m)] << (2 * m))
        for x in cols
    ]


def insert_clifford(n, net):
    # Every intermediate row permits a free S without a new CX. Solve for
    # quadratic terms over F2, completing the basis with explicit CZ if needed.
    pairs = list(combinations(range(n), 2))

    def gram(v):
        return sum(B(k) for k, (i, j) in enumerate(pairs) if v >> i & v >> j & 1)

    def reduce(v, code):
        while v:
            pivot = v & -v
            if pivot not in piv:
                break
            a, b = piv[pivot]
            v ^= a
            code ^= b
        return v, code

    piv = {}
    labels = [B(i) for i in range(n)]
    odd = []
    seen = {}
    for step, (kind, *w) in enumerate(net):
        if kind == "cx":
            i, j = w
            labels[j] ^= labels[i]
            v = labels[j]
            if v in seen:
                continue
            seen[v] = (step, j)
            u, c = reduce(gram(v), B(step))
            if u:
                piv[u & -u] = (u, c)
        else:
            odd.append(labels[w[0]])
    linear = [sum(v >> i & 1 for v in odd) for i in range(n)]
    target = 0
    for k, (i, j) in enumerate(pairs):
        count = sum(v >> i & v >> j & 1 for v in odd)
        if count % 2:
            raise ValueError("odd pair")
        if count % 4:
            target |= B(k)
    # Eliminate even for deficient spans (do not stop on a missing pivot).
    code = 0
    for b in sorted(piv):
        if target & b:
            target ^= piv[b][0]
            code ^= piv[b][1]
    changes = {}
    for v, (step, j) in seen.items():
        if code >> step & 1:
            changes[step] = ("sdg", j)
            for i in bits(v):
                linear[i] -= 2
    result = []
    for k, op in enumerate(net):
        result.append(op)
        if k in changes:
            result.append(changes[k])
    for i, a in enumerate(linear):
        if a % 2:
            raise ValueError("odd row")
        result += rot(i, -a)
    for k in bits(target):
        i, j = pairs[k]
        result.extend([("s", i), ("s", j), ("cx", i, j), ("sdg", j), ("cx", i, j)])
    return result


def field(m):
    name = f"gf2^{m}_mult"
    n = 3 * m
    _, src = source(name)
    linear = [o for o in src if o[0] == "cx"]
    mod = B(m) | 1 | sum(B(b - 2 * m) for k, a, b in linear if a == 2 * m)
    cols = [int(s[::-1], 2) for s in json.loads(Path(f"seeds/{m}.json").read_text())["columns"]]
    seedmod = B(m) | sum(
        B(j)
        for j in range(m)
        if sum(v >> 1 & v >> (2 * m - 1) & v >> (2 * m + j) & 1 for v in cols) % 2
    )
    cols = transform(m, cols, seedmod, mod)
    reduced = todd(n, cols)
    fallback = karatsuba(m, mod)
    if len(fallback) < len(reduced):
        reduced = fallback
    # Polynomial-basis bilinear products, checked against the signature chosen for routing.
    for colset in (fallback, reduced):
        for i in range(n):
            for j in range(i, n):
                for k in range(j, n):
                    goal = int(
                        i < m <= j < 2 * m <= k and mul(B(i), B(j - m), mod) >> (k - 2 * m) & 1
                    )
                    if sum(v >> i & v >> j & v >> k & 1 for v in colset) % 2 != goal:
                        raise ValueError((name, i, j, k))
    p = dict.fromkeys(reduced, 1)
    print("field", m, hex(mod), hex(seedmod), len(cols), len(reduced), flush=True)
    h = [("h", i) for i in range(m * 2, n)]
    options = route(p, trials=130, allnets=True)
    frontier(name, n, [linear + h + insert_clifford(n, g) + h for g in options])


def frontier(name, n, options):
    # Full vector dominance, fixed declared width, all candidates unitary.
    vectors = {}
    unique = {}
    for g in options:
        g = prune(g)
        key = score(g)
        unique[tuple(g)] = key
        vectors.setdefault(key, g)
    search[name] = [[n, k, g] for g, k in unique.items()]
    keep = [
        k
        for k in sorted(vectors)
        if not any(j != k and all(u <= v for u, v in zip(j, k)) for j in vectors)
    ]
    # Keep one physical listing for every distinct nondominated resource vector.
    for old in Path("circuits").glob(name + "__p*.qasm"):
        old.unlink()
    for j, k in enumerate(keep):
        save(name + ("" if not j else f"__p{j}"), n, vectors[k])


def cchain(products, order, incoming, mode):
    # Chain translated CCZ differences. The right endpoint of one cube
    # is the left endpoint of the next. Store ALL endpoints simultaneously.
    # Each tuple is (step, prefix increment wire, control, Fourier target).
    prefix = [("cx", left[1], right[1]) for left, right in zip(products, products[1:])]
    pre = prefix.copy()
    bystep = {j: [] for j in order}
    for i, (step, p, a, z) in enumerate(products):
        prev = incoming.get(a)
        setup = [("cx", prev, a)] if prev is not None and prev != a else []
        # Local variables are the cumulative prefix wires, indexed by i.
        part = Counter()
        for k, s in [(i - 1, 1), (i, -1)]:
            w = B(products[k][1]) if k >= 0 else 0
            neighbor = k if k < i else i + 1
            adj = products[neighbor] if 0 <= neighbor < len(products) else None
            if not adj and w:
                part[w] -= s
            if not adj or a != adj[2] or setup or incoming.get(adj[2]) is not None:
                part[w ^ B(a)] += s
            if not adj or z != adj[3]:
                part[w ^ B(z)] += s
            part[w ^ B(a) ^ B(z)] -= s
        # All terms independent of carry bits may run before carry propagation.
        if mode in (1, 2, 7, 8) and setup:
            for v in list(part):
                if v & B(a):
                    continue
                pre += simple_phase(v, part.pop(v), z)
        bystep[step].append((a, z, setup, part))
    seq = pre
    # Start independent dirty-wire corrections as soon as their controls exist.
    targets = [bystep[t][0][1] for t in order]
    ahead = {t: [] for t in order}
    for t in order:
        for item in bystep[t]:
            a, z, setup, part = item
            time = t
            if mode >= 2 and not setup and a in targets:
                time = targets.index(a) + 1
            ahead[time].append((t, item))
    for step in order:
        if mode >= 2:
            for t, (_, _, setup, _) in ahead[step]:
                seq += setup
        for t, (a, z, setup, part) in sorted(ahead[step], key=lambda x: -x[0]):
            if mode >= 5 and setup:
                # Two prefix wires receive the same late parity. Each traverses
                # a rectangle using two CNOTs with Z and two with the carry.
                wires = sorted({j for v in part for j in bits(v)} - {a, z})
                if len(wires) != 2:
                    raise ValueError("end of chain")
                if mode < 7:
                    for w in wires:
                        seq.append(("cx", z, w))
                        seq += rot(w, part.get(B(w) ^ B(z), 0))
                for w in wires:
                    seq.append(("cx", a, w))
                for w in wires:
                    seq += rot(w, part[B(w) ^ B(a) ^ (B(z) if mode < 7 else 0)])
                    seq.append(("cx", z, w))
                for w in wires:
                    seq += rot(w, part[B(w) ^ B(a) ^ (B(z) if mode >= 7 else 0)])
                for w in wires:
                    seq.append(("cx", a, w))
                if mode >= 7:
                    for w in wires:
                        seq.append(("cx", z, w))
                seq += setup
                continue
            if mode < 2:
                seq += setup
            level = clocks(seq)
            seq += route(
                part,
                level,
                weight={0: 1, 1: 3, 2: 10, 3: 30, 4: 1, 5: 10, 6: 1, 7: 10, 8: 1}[mode],
                trials=420,
            )
            seq += setup
        seq.append(("h", targets[step]))
    return seq + dagger(prefix)


def simple_phase(v, s, control):
    if v.bit_count() == 1:
        return rot(next(bits(v)), s)
    (target,) = bits(v ^ B(control))
    edge = ("cx", control, target)
    return [edge] + rot(target, s) + [edge]


def qadder(mode, kind):
    a = [0, 3, 6, 10, 13, 17, 21, 25, 28, 32]
    p = [j + 1 for j in a]
    z = [2, 5, 9, 12, 16, 20, 24, 27, 31, 34]
    head = [("cx", a[i], p[i]) for i in range(1, 10)]
    seq = head + [("cx", a[i], z[i]) for i in range(1, 10)] + [("h", j) for j in z]
    seq0 = [(i, p[i], a[i], z[i]) for i in range(10)]
    extra = [
        (13, 8, z[1], z[3]),
        (15, 15, z[3], z[5]),
        (17, 19, z[3], z[7]),
        (27, 23, z[5], z[7]),
        (19, 30, z[7], z[9]),
    ]
    if kind == 0:
        tour = [0, 1, 2, 3, 13, 4, 5, 15, 17, 27, 7, 6, 8, 9, 19]
    else:
        tour = [0, 1, 2, 3, 13, 4, 5, 15, 17, 27, 7, 6, 8, 19, 9]
    table = {r[0]: r for r in seq0 + extra}
    # Closing order differs from the order of parity cancellation.
    prods = [(t % 10 if t >= 10 else t, b, c, d) for t, b, c, d in (table[j] for j in tour)]
    seq += cchain(prods, list(range(10)), {a[i]: z[i - 1] for i in range(1, 10)}, mode)
    tail = [("cx", p[0], 35)] + [("cx", p[i], z[i - 1] if i < 9 else 30) for i in range(1, 10)]
    return seq + tail + [("cx", a[0], 35)] + head


def block(pairs, z, relative=False):
    # Chain on a shared target. Relative version keeps only selector terms.
    p = Counter()
    w = 0
    for a, b in pairs:
        put(p, w, B(a), B(b), B(z))
        w ^= B(b)
    return {k: v for k, v in p.items() if v and (not relative or k & B(z))}


def relnet(a, b, z, more, fast):
    # Leave the XOR by a on z before its closing H. The extra sign
    # is reversed by the adjoint and controls are unchanged.
    if not fast:
        path = [("t", z), ("cx", b, z)]
        if more:
            c, d = more
            path += [
                ("cx", c, z),
                ("tdg", z),
                ("cx", d, z),
                ("t", z),
                ("cx", c, z),
                ("tdg", z),
                ("cx", d, z),
            ]
        else:
            path += [("tdg", z)]
        return path + [("cx", a, z), ("t", z), ("cx", b, z), ("tdg", z)]
    seq = [("cx", z, b), ("t", z)]
    if more:
        c, d = more
        if fast == 2:
            seq += [
                ("cx", d, b),
                ("tdg", b),
                ("cx", c, b),
                ("t", b),
                ("cx", d, b),
                ("tdg", b),
                ("cx", c, b),
            ]
        else:
            seq += [
                ("cx", b, d),
                ("tdg", d),
                ("cx", c, d),
                ("t", d),
                ("cx", b, c),
                ("tdg", c),
                ("cx", c, d),
                ("cx", b, c),
            ]
    else:
        seq += [("tdg", b)]
    return seq + [("cx", a, b), ("cx", a, z), ("t", b), ("tdg", z), ("cx", z, b)]


def comparator(mask):
    a = [0, 3, 6, 10, 13, 17, 21]
    z = [2, 5, 9, 12, 16, 20, 23]
    x = [("x", j) for j in a]
    head = [("cx", j, j + 1) for j in a[1:]] + [("cx", a[i], z[i]) for i in range(1, 6)]
    g = head.copy()
    for i in range(6):
        h = [("h", z[i])]
        c = [("cx", z[i - 1], a[i])] if i else []
        more = {3: (5, 8), 5: (12, 15)}.get(i)
        net = relnet(a[i], a[i] + 1, z[i], more, 2 if more and mask >= 64 else mask >> i & 1)
        g += h + c + net + c + h
    prep = [("cx", 21, 23), ("h", 23), ("cx", 20, 21)]
    options = []
    for pair in [
        [(21, 22), (12, 19)],
        [(22, 21), (12, 19)],
        [(12, 19), (21, 22)],
        [(19, 12), (21, 22)],
    ]:
        options += route(block(pair, 23), clocks(g + prep), trials=640, allnets=True)
    return [
        [("h", 19)] + x + g + prep + net + [("cx", 20, 21), ("h", 23)] + dagger(g) + x + [("x", 23)]
        for net in options
    ]


def pass_blocks(n, ops, weight):
    # Exact re-routing of any closed linear CNOT/phase interval between Hs.
    seq = []
    i = 0
    while i < len(ops):
        if ops[i][0] != "h":
            seq.append(ops[i])
            i += 1
            continue
        seq.append(ops[i])
        i += 1
        j = i
        labels = [B(w) for w in range(n)]
        p = Counter()
        while j < len(ops) and ops[j][0] in ("cx", "t", "tdg"):
            k, *w = ops[j]
            if k == "cx":
                labels[w[1]] ^= labels[w[0]]
            else:
                p[labels[w[0]]] += 1 if k == "t" else -1
            j += 1
        if p and labels == [B(w) for w in range(n)] and all(c % 2 for c in p.values()):
            level = clocks(seq)
            nets = (
                [ops[i:j]]
                + cheap_relative(dict(p), ops[i - 1][1])
                + route(p, level, trials=320, allnets=True)
            )

            def price(net, level=level):
                end = level.copy()
                for k, *q in net:
                    value = max(end[j] for j in q) + (k != "cx")
                    for v in q:
                        end[v] = value
                return weight * (2 * max(end.values()) + sum(end.values())) + 3 * sum(
                    k[0] == "cx" for k in net
                )

            seq += min(nets, key=price)
        else:
            seq += ops[i:j]
        i = j
    return seq


def ripple(vbe, fast):
    if vbe:
        # Contract both majority terms per digit and their inverses.
        g = []
        for i in (0, 3, 6):
            a, b, z = i + 1, i + 2, i + 3
            g += [("cx", a, b), ("cx", a, z), ("cx", i, a), ("h", z)]
            g += relnet(a, b, z, None, fast) if i != 6 else route(block([(a, b)], z), clocks(g))
            g += [("h", z), ("cx", i, a)]
        for i in (6, 3, 0):
            a, b, z = i + 1, i + 2, i + 3
            if i != 6:
                g += (
                    [("cx", i, a), ("h", z)]
                    + dagger(relnet(a, b, z, None, fast))
                    + [("h", z), ("cx", i, a), ("cx", a, z)]
                )
            g += [("cx", i, b)]
        return g
    _, ops = source("rc_adder_6")
    g = []
    for k, *q in ops:
        if k == "h":
            continue
        if k != "ccx":
            g.append((k, *q))
            continue
        a, b, z = q
        h = [("h", z)]
        if z == 13:
            net = route(block([(a, b)], z), clocks(g))
        else:
            net = relnet(a, b, z, None, fast)
            if sum(o == h[0] for o in g):
                net = dagger(net)
        g += h + net + h
    return g


def mux(join, weight):
    nodes_to_undo = []
    # x*b1+(1+x)*b0 = b0+x*(b0+b1), twice per node.
    nodes = [
        (0, 1, 2, 3, 4, 5),
        (6, 7, 8, 9, 10, 11),
        (14, 15, 16, 17, 18, 19),
        (20, 21, 22, 23, 24, 25),
        (4, 5, 10, 11, 12, 13),
        (18, 19, 24, 25, 26, 27),
        (12, 13, 26, 27, 28, 29),
    ]
    g = []
    f = []
    for r, (x, y, a, b, u, v) in enumerate(nodes):
        g += [("cx", a, u), ("cx", a, v), ("cx", a, b), ("h", u), ("h", v)]
        poly = Counter()
        prev = nodes[r - 1][1] if r else None
        w = B(prev) if prev is not None and r % join else 0
        put(poly, w, B(x), B(b), B(u))
        put(poly, w ^ B(x), B(y), B(b), B(v))
        if w:
            poly[w] += 1
        hold = (r + 1) % join and r < 6
        end = w ^ B(x) ^ B(y)
        if hold:
            poly[end] -= 1
        # Both cubes have the same orientation.
        phase = {k: c for k, c in poly.items() if c}
        g += route(phase, clocks(g), weight)
        g += [("h", u), ("h", v), ("cx", a, b)]
        if hold:
            f = [("cx", x, y)] + ([("cx", prev, y)] if w else [])
            g += f
            # Each node consumes x,y only once. Prefixes can stay until the very end.
            nodes_to_undo.extend(f)
    return g + dagger(nodes_to_undo)


def other():
    frontier(
        "qcla_adder_10",
        36,
        [qadder(mode, kind) for kind in range(2) for mode in range(9) if mode < 5 or kind == 0],
    )
    frontier("qcla_com_7", 24, [g for m in range(128) for g in comparator(m)])
    frontier("mod5_4", 5, [mod5(w) for w in (0, 10)])
    for name in ("qcla_mod_7", "adder_8", "ham15-low", "ham15-med", "rc_adder_6", "mod_mult_55"):
        n, g = read(name)
        options = [pass_blocks(n, g, w) for w in (1, 2, 4, 7, 20)]
        if name == "qcla_mod_7":
            options.extend(outer_pairs(g, f) for f in (0, 1, 2))
        if name == "adder_8":
            options.extend(adder8(g, f) for f in (0, 1, 2))
        if name == "rc_adder_6":
            options.extend(ripple(False, f) for f in (False, True))
        frontier(name, n, options)
    frontier("vbe_adder_3", 10, [ripple(True, f) for f in (False, True)])
    frontier("csum_mux_9", 30, [mux(j, w) for j in (1, 2, 4, 7) for w in (1, 5, 50)])
    frontier("mod_red_21", 11, [modred(w, j) for w in (0, 1, 3, 8) for j in (1, 2, 4)])


def modred(weight, join):
    # Reference indices in .v order. Name the wires explicitly.
    x0, x1, c1, x2, c2, x3, c3, x4, r, d, z = range(11)
    g = []

    def prod(a, b, t, how=1):
        h = [("h", t)]
        p = block([(a, b)], t, how != 0)
        net = route(p, clocks(g), weight)
        g.extend(h + (dagger(net) if how < 0 else net) + h)

    def flip(*w):
        g.extend(("x", v) for v in w)

    def cx(a, b):
        g.append(("cx", a, b))

    def cz(a, b):
        g.extend([("s", a), ("s", b), ("cx", a, b), ("sdg", b), ("cx", a, b)])

    prod(x1, x2, c2)
    flip(c2, x3)
    prod(c2, x3, c3)
    flip(c3)
    prod(c3, x4, d, 0)
    flip(c3)
    prod(c2, x3, c3, -1)
    flip(c2, x3)
    prod(z, d, r)
    cx(r, x0)
    cx(r, x1)
    prod(x0, x1, c1)
    cx(r, x1)
    flip(c1)
    # Merge undo(A), do(B) into C=A+B and compensate by x1*C.
    cz(x1, c2)
    cx(x1, c1)
    prod(c1, x2, c2)
    cx(x1, c1)
    cz(x1, c2)
    cx(r, x1)
    cx(r, x3)
    flip(c2)
    prod(c2, x3, c3)
    hold = []
    last = None

    def update(a, t, k):
        nonlocal last
        h = ("h", t)
        g.append(h)
        p = Counter()
        w = B(last) if last is not None else 0
        put(p, w, B(t), B(a), B(r))
        if w:
            p[w] += 1
            p[w ^ B(r)] -= 1
        more = k < 3 and (k + 1) % join
        if more:
            p[w ^ B(t)] -= 1
            p[w ^ B(t) ^ B(r)] += 1
        g.extend(route(p, clocks(g), weight))
        hold.append(h)
        if more and last is not None:
            cx(last, t)
            hold.append(("cx", last, t))
        last = t if more else None

    flip(c3)
    update(c3, x4, 0)
    flip(c3)
    prod(c2, x3, c3, -1)
    flip(c2)
    update(c2, x3, 1)
    prod(c1, x2, c2, -1)
    update(c1, x2, 2)
    flip(c1)
    prod(x0, x1, c1, -1)
    flip(x0)
    update(x0, x1, 3)
    flip(x0)
    g += dagger(hold)
    prod(z, d, r, -1)
    return g


def mod5(weight):
    h = [("h", 4)]
    prep = [("cx", 2, 0), ("cx", 3, 1)]
    return (
        [("x", 4)]
        + prep
        + h
        + route(block([(0, 1)], 4), weight=weight)
        + h
        + [("cx", 0, 4), ("cx", 1, 4)]
        + dagger(prep)
    )


def adder8(ops, fast):
    spec = {
        3: (1, 0, None, None),
        4: (3, 2, None, None),
        8: (6, 5, 4, None),
        9: (8, 7, None, (4, 10)),
        14: (12, 11, 9, None),
        15: (14, 13, None, (9, 16)),
        21: (19, 18, 15, None),
    }
    seen = set()
    i = 0
    g = []
    while i < len(ops):
        if ops[i][0] != "h":
            g.append(ops[i])
            i += 1
            continue
        h = ops[i]
        z = h[1]
        j = ops.index(h, i + 1)
        if z == 22:
            sub = (
                route(block([(21, 20), (15, 23), (9, 17)], 22), clocks(g), 8)
                if fast
                else ops[i + 1 : j]
            )
        else:
            a, b, prev, more = spec[z]
            setup = [("cx", prev, a)] if prev is not None else []
            sub = setup + relnet(a, b, z, more, fast) + setup
            if z in seen:
                sub = dagger(sub)
            seen.add(z)
        g += [h] + sub + [h]
        i = j + 1
    return g


def karatsuba(m, mod):
    # Recursively split the two coefficient vectors, propagating output
    # weights backwards through the three Karatsuba subproducts.
    def rec(a, b, c):
        if len(a) == 1:
            if a[0] and b[0] and c[0]:
                yield (a[0], b[0], c[0])
            return
        k = (len(a) + 1) // 2

        def split(v):
            return v[:k], v[k:] + [0] * (2 * k - len(v))

        x, y = split(a)
        u, v = split(b)
        c = c + [0] * (4 * k - 1 - len(c))
        plus = lambda l, r: [i ^ j for i, j in zip(l, r)]
        mid = c[k : 3 * k - 1]
        yield from rec(x, u, plus(c[: 2 * k - 1], mid))
        yield from rec(y, v, plus(c[2 * k :], mid))
        yield from rec(plus(x, y), plus(u, v), mid)

    c = [1]
    for i in range(2 * m - 2):
        c.append(mul(c[-1], 2, mod))
    triples = list(
        rec([B(i) for i in range(m)], [B(i + m) for i in range(m)], [v << (2 * m) for v in c])
    )
    p = Counter()
    for a, b, t in triples:
        put(p, 0, a, b, t)
    original = [x for x, v in p.items() if v % 2]
    # Bound large searches by partitioning, with exact tensor additivity.
    result = set()
    for j in range(0, len(original), 65):
        result.symmetric_difference_update(todd(3 * m, original[j : j + 65]))
    print(
        "Karatsuba",
        m,
        "products",
        len(triples),
        "odd columns",
        len(original),
        "after shift",
        len(result),
        flush=True,
    )
    return sorted(result)


def cheap_relative(p, z):
    # A four-T identity-frame parity diamond. A nontrivial linear control
    # needs only one extra CNOT on each side, and its sign can be reversed.
    if len(p) != 4 or B(z) not in p:
        return []
    units = [v ^ B(z) for v, c in p.items() if c == -p[B(z)] and v & B(z)]
    if len(units) != 2 or not (units[0] & units[1] == 0) or max(v.bit_count() for v in units) > 2:
        return []
    result = []
    for l, r in [units, units[::-1]]:
        a, b = next(bits(l)), next(bits(r))
        prep = [("cx", j, i) for i, u in [(a, l), (b, r)] for j in bits(u ^ B(i))]
        if p != {B(z): p[B(z)], B(z) ^ l: -p[B(z)], B(z) ^ r: -p[B(z)], B(z) ^ l ^ r: p[B(z)]}:
            continue
        net = prep + relnet(a, b, z, None, True) + [("cx", a, z)] + dagger(prep)
        result.append(net if p[B(z)] > 0 else dagger(net))
    return result


def outer_pairs(ops, speed):
    table = {
        8: (5, 6, 4, None),
        12: (9, 10, 8, None),
        15: (13, 14, 12, (8, 11)),
        19: (16, 17, 15, None),
        23: (20, 21, 19, (15, 18)),
    }
    h = [j for j, gate in enumerate(ops) if gate[0] == "h"]
    result = ops.copy()
    for idx in reversed(range(35)):
        i = idx % 22
        if i not in (1, 2, 3, 4, 5, 7, 8, 9, 10, 11):
            continue
        lo, hi = h[2 * idx : 2 * idx + 2]
        z = ops[lo][1]
        a, b, r, extra = table[z]
        setup = [("cx", r, a)]
        net = setup + relnet(a, b, z, extra, speed) + setup
        result[lo + 1 : hi] = net if i < 6 else dagger(net)
    return result


def prune(g):
    # Delete inverse CNOT pairs through commuting controls, diagonal gates
    # on the control, and X on the target. Preserve wire order otherwise.
    out = []
    for gate in g:
        if gate[0] == "cx":
            _, a, b = gate
            found = False
            for i in range(len(out) - 1, -1, -1):
                prev = out[i]
                if prev == gate:
                    del out[i]
                    found = True
                    break
                kind, *q = prev
                if kind == "cx":
                    if b == q[0] or a == q[1]:
                        break
                elif kind == "h":
                    if q[0] in (a, b):
                        break
                elif q[0] == (a if kind == "x" else b):
                    break
            if found:
                continue
        out.append(gate)
    return out
