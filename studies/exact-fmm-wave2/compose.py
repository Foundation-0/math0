"""Materialize sparse U,V,W in row-major AB output convention."""

from itertools import permutations, combinations
from collections import defaultdict, Counter
from pathlib import Path
from fractions import Fraction as F
from functools import cache
import gzip, json, runpy

ROOT = Path(__file__).resolve().parent
api = runpy.run_path(str(ROOT / "wave.py"))
cmp = runpy.run_path(str(ROOT / "comparison.py"))
G, BLOCK, eye, frames, matmul, seed_key, dump = (
    api[k] for k in ("G", "BLOCK", "eye", "frames", "matmul", "seed_key", "dump")
)


@cache
def layers(n, d, p):
    q, r = divmod(n, d)
    dual = frames(d, p)
    return [
        [(d * i, eye(d)) for i in range(q)] + ([(d * q, tail)] if r else [])
        for tail in dual
    ]


def sparse(row):
    return tuple((i, x) for i, x in enumerate(row) if x)


@cache
def edge(row, m, n, tailA, tailB, stride):
    A = [row[i : i + n] for i in range(0, len(row), n)]
    X = eye(m) if not tailA else [list(v) for v in tailA]
    Y = eye(n) if not tailB else [list(v) for v in tailB]
    if tailA:
        A = matmul(X, A)
    if tailB:
        A = matmul(A, list(zip(*Y)))
    return tuple((i * stride + j, w) for i, a in enumerate(A) for j, w in sparse(a))


def embed(v, d, e, left, right, stride):
    a, X = left
    b, Y = right

    def key(H, n):
        return () if len(H) == n else tuple(map(tuple, H))

    return [
        (a * stride + b + i, x)
        for i, x in edge(tuple(v), d, e, key(X, d), key(Y, e), stride)
    ]


def group_maps(shape, frameset):
    n, m, p = shape
    (A, C), (B, D), (E, H) = [
        layers(x, d, tuple(map(tuple, s)))
        for x, d, s in zip(shape, (3, 4, 8), frameset)
    ]
    for u, V, W in G:
        U = [[embed(u, 3, 4, i, j, m) for j in B] for i in A]
        # Each layer times each member of the group is one shared slot.
        Y = [[embed(v, 4, 8, j, k, p) for v in V for k in E] for j in D]
        Z = [[embed(w, 8, 3, k, i, n) for i in C] for w in W for k in H]
        I = [i for i, row in enumerate(U) if any(row) and any(z[i] for z in Z)]
        J = [j for j, row in enumerate(Y) if any(row) and any(z[j] for z in U)]
        K = [k for k, row in enumerate(Z) if any(row) and any(z[k] for z in Y)]
        yield (
            (len(I), len(J), len(K)),
            (
                [U[i][j] for i in I for j in J],
                [Y[j][k] for j in J for k in K],
                [Z[k][i] for k in K for i in I],
            ),
        )


def orders(s, t):
    for q in permutations(range(3)):
        if tuple(s[i] for i in q) == t:
            yield q


def index_map(s, q):
    # For each target trace edge give its source edge and old -> new map.
    out = []
    for a, b in zip(q, q[1:] + q[:1]):
        if (a + 1) % 3 == b:
            out.append((a, range(s[a] * s[b])))
        else:
            out.append((b, [j * s[b] + i for i in range(s[b]) for j in range(s[a])]))
    return out


@cache
def local(key, q):
    m = index_map(tuple(map(int, key[:3])), q)
    return tuple(
        tuple(
            tuple(
                sorted(
                    (mp[i], F(x) if isinstance(x, str) else x) for i, x in sparse(t[e])
                )
            )
            for e, mp in m
        )
        for t in BLOCK[key]
    )


def act(t, maps, binary):
    out = []
    for row, mp in zip(t, maps):
        vals = {}
        for i, x in row:
            for j, y in mp[i]:
                vals[j] = vals.get(j, 0) + x * y
        v = (
            [(i, 1) for i, x in vals.items() if x % 2]
            if binary
            else [(i, x) for i, x in vals.items() if x]
        )
        if not v:
            return None
        out.append(v)
    return out


def number(x):
    return x.numerator if x.denominator == 1 else str(x)


def finalize(shape, terms):
    s = tuple(sorted(shape))
    q = next(orders(shape, s))
    m = index_map(shape, q)
    # Turn the closing trace edge into the usual output.
    e, mp = m[2]
    m[2] = e, [j % s[0] * s[2] + j // s[0] for j in mp]
    return [
        [[list(z) for z in sorted((mp[i], number(x)) for i, x in t[e])] for e, mp in m]
        for t in terms
    ]


def overlaps(s, maps):
    found = defaultdict(list)
    for j, v in enumerate(maps[1]):
        for i, x in v:
            found[i].append((j % s[2], x))
    return tuple(
        sorted(
            set(
                (u, v, x * y)
                for a in found.values()
                if len(a) == 2
                for (u, x), (v, y) in [a]
            )
        )
    )


@cache
def assign(key, s, pairs):
    """For each overlapping pair try signed slot permutations that avoid ±2."""
    best = None
    a, b, c = s
    for q in orders(tuple(map(int, key[:3])), s):
        B = local(key, q)
        if not pairs:
            return q, tuple(range(c)), (1,) * c
        V = [dict(t[1]) for t in B]
        pen = {}
        for i, j in combinations(range(c), 2):
            w, d = min(
                (
                    sum(
                        abs(row.get(k * c + i, 0) + e * row.get(k * c + j, 0)) > 1
                        for row in V
                        for k in range(b)
                    ),
                    e,
                )
                for e in (-1, 1)
            )
            pen[i, j] = pen[j, i] = w, d
        for p in permutations(range(c)):
            signs = [1] * c
            total = 0
            for i, j, e in pairs:
                w, d = pen[p[i], p[j]]
                signs[j] = e * d
                total += w
            if best is None or total < best[0]:
                best = (total, q, p, tuple(signs))
            if not total:
                return best[1:]
    return best[1:]


def signed_maps(s, maps, p, sg):
    a, b, c = s
    v = [None] * (b * c)
    w = [None] * (c * a)
    for i, j in enumerate(p):
        for k in range(b):
            v[k * c + j] = [(l, x * sg[i]) for l, x in maps[1][k * c + i]]
        for k in range(a):
            w[j * a + k] = [(l, x * sg[i]) for l, x in maps[2][i * a + k]]
    return maps[0], v, w


def gauge(block, s, e, i, j, x, mod):
    """On axis e shear row i by x times row j, and dual column j by -x times i."""
    out = []
    for t in block:
        u = list(t)
        for r, a, b, y, row in [(e, i, j, x, True), ((e + 2) % 3, j, i, -x, False)]:
            n = s[(r + 1) % 3]
            h = dict(t[r])
            for k, z in t[r]:
                if (k // n if row else k % n) != b:
                    continue
                l = k + (a - b) * (n if row else 1)
                v = h.get(l, 0) + z * y
                if mod:
                    v %= 2
                if v:
                    h[l] = v
                else:
                    h.pop(l, None)
            u[r] = tuple(sorted(h.items()))
        out.append(tuple(u))
    return tuple(out)


@cache
def annihilate(key, s, e, hole, field):
    """Map an inner rank-one matrix factor onto a missing coordinate."""
    a, b = s[e], s[(e + 1) % 3]
    mod = field == "F2"
    target = divmod(hole, b)
    best = (0, 0, None)
    for q in orders(tuple(map(int, key[:3])), s):
        B = local(key, q)
        lines = Counter()
        for t in B:
            v = dict(t[e])
            h = next(iter(v))
            i, j = divmod(h, b)
            if field == "T" and len(v) > 1:
                continue
            if any(
                v.get(r * b + c, 0) * v[h] != v.get(r * b + j, 0) * v.get(i * b + c, 0)
                for r in range(a)
                for c in range(b)
            ):
                continue
            ops = []
            for r in range(a):
                if r != i and v.get(r * b + j):
                    ops.append((e, r, i, -F(v[r * b + j], v[h])))
            for c in range(b):
                if c != j and v.get(i * b + c):
                    ops.append(((e + 1) % 3, j, c, F(v[i * b + c], v[h])))
            lines[i, j, tuple(ops)] += 1
        if not lines:
            continue
        for (i, j, ops), n in lines.items():
            if n > best[0] or (n == best[0] and len(ops) < best[1]):
                best = n, len(ops), (i, j, ops, q)
    if not best[0]:
        return None
    i, j, ops, q = best[-1]
    B = local(key, q)
    for a0, i0, j0, z in ops:
        B = gauge(B, s, a0, i0, j0, int(z) if z.denominator == 1 else z, mod)
    pp = [list(range(d)) for d in s]
    for side, x, y in [(e, i, target[0]), ((e + 1) % 3, j, target[1])]:
        pp[side][y], pp[side][x] = x, y

    def remap(r, h):
        t = (r + 1) % 3
        return pp[r][h // s[t]] * s[t] + pp[t][h % s[t]]

    B = tuple(
        tuple(tuple((remap(r, h), x) for h, x in v) for r, v in enumerate(t)) for t in B
    )
    return B, len(ops)


def build(row):
    shape = row["order"]
    field = row["field"]
    terms = []
    plan = []
    for g, (s, maps) in enumerate(group_maps(shape, row["frames"])):
        key = seed_key(s, field)
        if row["format"] == "8x11x12" and field == "T":
            key = key[:3] + "L"
        pairs = overlaps(s, maps) if field == "T" else ()
        q, p, sg = assign(key, s, pairs)
        B = local(key, q)
        if pairs:
            maps = signed_maps(s, maps, p, sg)
        ops = 0
        if not pairs:
            holes = [
                (r, i) for r, m in enumerate(maps) for i, w in enumerate(m) if not w
            ]
            if holes:
                result = annihilate(key, s, *holes[0], field)
                if result:
                    B, ops = result
        start = len(terms)
        for t in B:
            term = act(t, maps, field == "F2")
            if term:
                terms.append(term)
        plan.append([key, len(terms) - start, ops])
    if sum(len(BLOCK[h]) for h, _, _ in plan) != row["rank"]:
        raise ValueError(("sizes", row, plan))
    if field != "F2":
        nums = {x for t in terms for v in t for _, x in v}
        field = (
            "Q"
            if any(x.denominator > 1 for x in nums)
            else "Z"
            if max(map(abs, nums)) > 1
            else "T"
        )
    return dict(
        terms=finalize(shape, terms), shape=sorted(shape), rank=len(terms), field=field
    ), plan


def main():
    # For the 8x11x12 coefficient-restricted comparison use fresh signs from
    # the mod-4 lift, with full integer checks at both scales.
    lifted = json.loads(gzip.decompress((ROOT / "results/lifted.json.gz").read_bytes()))
    BLOCK.update(
        {k[:3] + "L": v for k, v in lifted.items() if k in ("224T", "234T", "244T")}
    )
    b = cmp["thresholds"]()
    rows = json.loads(gzip.decompress((ROOT / "results/refined.json.gz").read_bytes()))
    archive = []
    grouped = defaultdict(list)
    for r in rows:
        n, f = r["format"], r["field"]
        if r["estimate"] < b[n][f]:
            grouped[n].append(r)
    for n, plans in grouped.items():
        candidates = []
        for r in sorted(plans, key=lambda t: ["T", "Q", "F2"].index(t["field"])):
            obj, p = build(r)
            candidates.append((obj, p, r))
        # Keep a concrete witness for each new best compatible field.
        chosen = set()
        for d in cmp["IMPLIES"]:
            costs = [
                (o["rank"], i)
                for i, (o, _, _) in enumerate(candidates)
                if d in cmp["IMPLIES"][o["field"]].split() and o["rank"] < b[n][d]
            ]
            if costs:
                chosen.add(min(costs)[1])
        for i in sorted(chosen):
            o, p, r = candidates[i]
            f = o["field"]
            v = o["rank"]
            path = f"schemes/{n}_{f}_r{v}.json.gz"
            dump(ROOT / path, o)
            archive.append(dict(file=path, rank=v, domain=f, plan=r, groups=p))
            print(n, f, v, b[n][f] - v, "trim", r["rank"] - v, flush=True)
    dump(ROOT / "results/plans.json.gz", archive)
    print("certificates", len(archive))


if __name__ == "__main__":
    main()
