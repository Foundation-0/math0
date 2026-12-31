#!/usr/bin/env python3
"""Rebuild exact grouped matrix products from the pinned seeds."""

import gzip
import json
import os
import re
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from hashlib import sha256
from itertools import accumulate, permutations, product
from pathlib import Path

os.environ["CUDA_VISIBLE_DEVICES"] = ""
ROOT = Path(__file__).resolve().parent
SEEDS = ROOT / "seeds"
RESULTS = ROOT / "results"
SCHEMES = ROOT / "schemes"
BASE = "3x4x8_m75_f414"


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def seed(prefix):
    files = json.loads((SEEDS / "sources.json").read_text())
    (name,) = [s for s in files if s.startswith(prefix)]
    raw = (SEEDS / name).read_bytes()
    require(sha256(raw).hexdigest() == files[name]["sha256"], name)
    return raw.decode()


def signed(v):
    x = next(a for a in v if a)
    require(abs(x) == 1, "expected a signed unit")
    return tuple(a * x for a in v), x


def groups():
    """The three edge orientations are (i,j), (j,k), (k,i) throughout."""
    s = json.loads(seed(BASE))
    out = defaultdict(list)
    for r, (u, v, w) in enumerate(zip(s["u"], s["v"], s["w"]), 1):
        form, sign = signed(u)
        out[form].append((r, tuple(sign * x for x in v), tuple(w)))
    require(Counter(map(len, out.values())) == {2: 15, 3: 15}, "bad grouping")
    return out


def decode(prefix):
    s = json.loads(seed(prefix), parse_float=F)
    m, n, p = s.get("n", s.get("dimension"))
    if "u_fresh" not in s:
        return [tuple(tuple(map(F, row)) for row in t) for t in zip(s["u"], s["v"], s["w"])]

    def rows(field, width):
        pool = [[int(i == j) for j in range(width)] for i in range(width)]

        def linear(expr):
            return [sum(t["value"] * pool[t["index"]][i] for t in expr) for i in range(width)]

        for expr in s[field + "_fresh"]:
            pool.append(linear(expr))
        return [linear(e) for e in s[field]]

    return list(zip(rows("u", m * n), rows("v", n * p), zip(*rows("w", s["m"]))))


def num(x):
    return int(x) if x.denominator == 1 else str(x)


def write_json(path, obj):
    data = (json.dumps(obj, sort_keys=True, separators=(",", ":")) + "\n").encode()
    if path.suffix == ".gz":
        data = gzip.compress(data, compresslevel=9, mtime=0)
    path.write_bytes(data)


B3 = [[1, 1, 1], [1, -1, 1], [1, 1, -1]]
C6 = [
    [0, 0, 0, 1, 1, 1],
    [1, 1, 1, 0, 0, 0],
    [-1, -1, 0, -1, 0, 0],
    [-1, 0, -1, 0, 0, 1],
    [0, 0, 1, 0, -1, -1],
    [-1, 0, 0, -1, 0, -1],
]
# For each group in ascending first-product order (0-based), code[j]-1
# indexes the corresponding position of the transformed Smirnov factor.
SMIRNOV_POS = {
    0: 341625,
    2: 162345,
    4: 251634,
    6: 162534,
    7: 234516,
    10: 251634,
    12: 251634,
    14: 234516,
    15: 162345,
    18: 342516,
    19: 253416,
    20: 162534,
    25: 231645,
    28: 132546,
    29: 234516,
}


def matmul(a, b):
    return [[sum(x * y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def inverse(a):
    n = len(a)
    rows = [list(map(F, row)) + [F(j == i) for j in range(n)] for i, row in enumerate(a)]
    for j in range(n):
        k = next(i for i in range(j, n) if rows[i][j])
        rows[j], rows[k] = rows[k], rows[j]
        rows[j] = [x / rows[j][j] for x in rows[j]]
        for i in range(n):
            if i != j:
                rows[i] = [x - rows[i][j] * y for x, y in zip(rows[i], rows[j])]
    return [r[n:] for r in rows]


def normalize_blocks(group):
    # group = [(source ordinal, signed v, w), ...]
    ids, v, w = zip(*group)
    h = list(
        dict.fromkeys(
            tuple(c * next(x for x in col if x) for c in col) for col in zip(*w) if any(col)
        )
    )
    require(len(h) == len(ids), "non-square outer group")
    v1 = matmul(h, v)
    w1 = matmul(list(zip(*inverse(h))), w)
    require(all(x in (-1, 0, 1) for row in v1 + w1 for x in row), "basis")
    return list(zip(ids, map(tuple, v1), [tuple(map(int, row)) for row in w1]))


def transform_smirnov(tris):
    # Starting with balanced u/2, v/2, w/2, as in crt40().
    def reshape(v, l):
        return [v[i : i + l] for i in range(0, len(v), l)]

    def flatten(m):
        return [x for row in m for x in row]

    bi, ci = inverse(B3), inverse(C6)
    out = []
    for u, v, w in tris:
        a = flatten(matmul(reshape(u, 3), B3))
        b = flatten(matmul(matmul(bi, reshape(v, 6)), C6))
        c = flatten(matmul(ci, reshape(w, 3)))
        require(all(x in (-1, F(-1, 2), 0, F(1, 2), 1) for x in a + b + c), "height")
        out.append((a, b, c))
    return out


def permute_smirnov(tris, group_no):
    p = [int(s) - 1 for s in str(SMIRNOV_POS[group_no])]
    return [
        (
            u,
            [v[6 * j + k] for j in range(3) for k in p],
            [w[3 * k + i] for k in p for i in range(3)],
        )
        for u, v, w in tris
    ]


def crt40():
    """Ten products in Q[x,y]/(x^2-1,y^2-1), with four CRT fibers each."""
    data = seed("3x3x6_tensor")
    tris = data.split("Triad([")[1:]
    require(len(tris) == 40, "wrong Smirnov source")
    balanced = []
    for tri in tris:
        matrices = re.findall(r"Matrix\(\d+, \d+, (\[.*?\])\)", tri)
        u, v, w = [[F(a) for a in re.findall(r"[-0-9/]+", r)] for r in matrices]
        v = [x * (1 if j % 6 in (0, 4) else 8) for j, x in enumerate(v)]
        w = [x * (8 if j // 3 in (0, 4) else 1) for j, x in enumerate(w)]
        require(all(x in (-1, 0, 1) for x in u + v + w), "failed diagonal normalization")
        balanced.append((u, v, w))

    # e=0,1,2,3 indexes 1,x,y,xy. h indexes (++),(-+),(+-),(--).
    def chi(e, h):
        return (-1) ** ((e & h).bit_count())

    packets, expanded = [], []
    for start in range(0, 40, 4):
        packet = balanced[start : start + 4]
        # Sign-gauge the fourth fiber so every edge is a character times its sign.
        parity = []
        for rows in zip(*packet):
            support = {a * b * c * d for a, b, c, d in zip(*rows) if a or b or c or d}
            require(support in ({1}, {-1}), "not a character packet")
            parity.append(int(support.pop()))
        require(parity[0] * parity[1] * parity[2] == 1, "inconsistent sign gauge")
        polys = []
        for sign, rows in zip(parity, zip(*packet)):
            terms = []
            for j, (a, b, c, d) in enumerate(zip(*rows)):
                if a:
                    e = int(a != b) + 2 * int(a != c)
                    require(a * chi(e, 3) == sign * d, "bad monomial")
                    terms.append([j, e, int(a)])
            polys.append(terms)
        packets.append(polys)
        # Reconstruct the actual factors from sparse polynomials alone.
        for h in range(4):
            term = []
            for size, poly in zip((9, 18, 18), polys):
                v = [0] * size
                for j, e, a in poly:
                    v[j] = F(a * chi(e, h), 2)
                term.append(v)
            expanded.append(term)
    write_json(
        RESULTS / "crt40.json",
        dict(
            shape=[3, 3, 6],
            packets=packets,
            monomials=["1", "x", "y", "xy"],
            relation=["x^2=1", "y^2=1"],
            constant_coefficient_multiplier="1/2",
            edges=["ij", "jk", "ki"],
        ),
    )
    return transform_smirnov(expanded)


def maple(prefix):
    tris = seed(prefix).split("Triad([")[1:]

    def matrices(tri):
        return [
            [F(a) for a in re.findall(r"[-0-9/]+", r)]
            for r in re.findall(r"Matrix\(\d+, \d+, (\[.*?\])\)", tri)
        ]

    return list(map(matrices, tris))


@cache
def base_inner(s, field):
    name = "x".join(map(str, s))
    if field == "Q":
        if s == (3, 3, 6):
            return crt40()
        if s in ((2, 4, 5), (4, 4, 4)):
            return maple(name + "_tensor")
        if s == (4, 4, 6):
            return decode("4x4x6_m72")
    (prefix,) = [
        k
        for k in json.loads((SEEDS / "sources.json").read_text())
        if k.startswith(name + "_m") and k.endswith("ZT_reduced.json")
    ]
    return decode(prefix)


def reorient(tris, shape, order):
    """Target axis i corresponds to source axis order[i]. Reverse edges as needed."""
    maps = []
    for i in range(3):
        a, b = order[i], order[(i + 1) % 3]
        if (a + 1) % 3 == b:
            maps.append((a, range(shape[a] * shape[b])))
        else:
            maps.append((b, [j * shape[a] + i for i in range(shape[a]) for j in range(shape[b])]))
    return tuple(tuple(tuple(t[e][k] for k in indices) for e, indices in maps) for t in tris)


@cache
def inner(a, b, c, field):
    s = tuple(sorted((a, b, c)))
    order = next(p for p in permutations(range(3)) if tuple(s[i] for i in p) == (a, b, c))
    return reorient(base_inner(s, field), s, order)


def sparse(vec):
    return [(j, x) for j, x in enumerate(vec) if x]


def apply(v, maps):
    d = defaultdict(int)
    for j, x in sparse(v):
        for offset, y in maps[j]:
            d[offset] += x * y
    return [(j, x) for j, x in sorted(d.items()) if x]


@cache
def balance_scales(stats):
    # The coefficients here are signed powers of two. Limit the maximal
    # numerator and denominator, then prefer as many signed units as possible.
    options = []
    for i, j in product(range(-4, 5), repeat=2):
        shifts = (i, j, -i - j)
        height = max(abs(e + d) for r, d in zip(stats, shifts) for e, n in r)
        cost = sum(n for r, d in zip(stats, shifts) for e, n in r if e + d)
        options.append(((height, cost, sum(map(abs, shifts))), shifts))
    return tuple(F(2) ** d for d in min(options)[1])


def balance(term):
    if all(abs(x) in (1, F(1, 2)) for v in term for _, x in v):
        return term

    def stats(v):
        count = Counter()
        for _, x in v:
            e = abs(x.numerator).bit_length() - x.denominator.bit_length()
            if abs(x) != F(2) ** e:
                return None
            count[e] += 1
        return tuple(sorted(count.items()))

    key = tuple(map(stats, term))
    if None in key:
        return term
    scales = balance_scales(key)
    return [[(i, x * c) for i, x in v] for v, c in zip(term, scales)]


def tune_overlap(block, a, b, c, slots):
    # Only one coordinate of one outer group meets two v forms.
    # Give these slots opposite signs if that avoids a coefficient of size two.
    pairs = [
        (i, j)
        for i, (l, k, _, _) in enumerate(slots)
        if l == 0
        for j, (r, h, _, _) in enumerate(slots)
        if r == 1 and k == h
    ]

    @cache
    def best(i, j):
        return min(
            (
                sum(
                    abs(v[t * c + i] - s * v[t * c + j]) > 1 for _, v, _ in block for t in range(b)
                ),
                s,
            )
            for s in (1, -1)
        )

    def penalty(q):
        return sum(best(q[i], q[j])[0] for i, j in pairs)

    perm = min(permutations(range(c)), key=penalty)
    signs = [1] * c
    for i, j in pairs:
        signs[j] = best(perm[i], perm[j])[1]
    return [
        (
            u,
            [v[t * c + perm[h]] * signs[h] for t in range(b) for h in range(c)],
            [w[perm[h] * a + i] * signs[h] for h in range(c) for i in range(a)],
        )
        for u, v, w in block
    ]


def tune_holes(block, shape, maps):
    # A missing local coordinate can annihilate a whole term. Search
    # pairs of permutations along each edge with missing coordinates.
    if all(all(side) for side in maps):
        return block
    full = (1 << len(block)) - 1
    choices = []
    for edge, side in enumerate(maps):
        if all(side):
            continue
        m, n = shape[edge], shape[(edge + 1) % 3]
        masks = [sum(1 << i for i, t in enumerate(block) if t[edge][j]) for j in range(m * n)]
        visible = [divmod(i, n) for i, u in enumerate(side) if u]
        combos = []
        for x, y in product(permutations(range(m)), permutations(range(n))):
            live = 0
            for i, j in visible:
                live |= masks[x[i] * n + y[j]]
            if live != full:
                combos.append((x, y, live))
        if combos:
            choices.append((edge, combos))
    if not choices:
        return block
    # Choose the single edge that eliminates the most terms.
    _, e, x, y = min((mask.bit_count(), e, x, y) for e, opts in choices for x, y, mask in opts)
    pp = [range(n) for n in shape]
    pp[e], pp[(e + 1) % 3] = x, y
    return [
        [
            [t[e][i * shape[(e + 1) % 3] + j] for i in pp[e] for j in pp[(e + 1) % 3]]
            for e in range(3)
        ]
        for t in block
    ]


def move_axes(shape, terms):
    """Convert sparse factors from build order to sorted order. Output C is m by p."""
    edges = [(0, 1), (1, 2), (0, 2)]
    order = sorted(range(3), key=shape.__getitem__)
    maps = []
    for i, j in edges:
        a, b = order[i], order[j]
        side = edges.index(tuple(sorted((a, b))))
        offsets = (
            list(range(shape[a] * shape[b]))
            if a < b
            else [y * shape[b] + x for x in range(shape[b]) for y in range(shape[a])]
        )
        maps.append((side, offsets))
    return [[sorted([[mp[t], x] for t, x in tri[s]]) for s, mp in maps] for tri in terms]


def build(rows, cols, columns, field):
    shape = sum(rows), sum(cols), sum(columns)
    _, n, p = shape
    ro, co, po = [tuple(accumulate((0, *z))) for z in (rows, cols, columns)]
    terms, plan = [], []
    for group_no, (u, group) in enumerate(groups().items()):
        group = normalize_blocks(group)
        a = min(
            max(rows[t // 4] for t, _ in sparse(u)),
            max(rows[t % 3] for _, _, w in group for t, _ in sparse(w)),
        )
        b = min(
            max(cols[t % 4] for t, _ in sparse(u)),
            max(cols[t // 8] for _, v, _ in group for t, _ in sparse(v)),
        )
        # Slice the column axis one layer at a time. An empty side kills its slot.
        slots = []
        for l, (_, v, w) in enumerate(group):
            for k in range(max(columns)):
                left = [(t, x) for t, x in sparse(v) if k < columns[t % 8]]
                right = [(t, x) for t, x in sparse(w) if k < columns[t // 3]]
                if left and right:
                    slots.append((l, k, left, right))
        c = len(slots)
        A = [
            [
                [(ro[t // 4] + i) * n + co[t % 4] + j, x]
                for t, x in sparse(u)
                if i < rows[t // 4] and j < cols[t % 4]
            ]
            for i in range(a)
            for j in range(b)
        ]
        B = [
            [[(co[t // 8] + j) * p + po[t % 8] + k, x] for t, x in left if j < cols[t // 8]]
            for j in range(b)
            for _, k, left, _ in slots
        ]
        W = [
            [[(ro[t % 3] + i) * p + po[t // 3] + k, x] for t, x in right if i < rows[t % 3]]
            for _, k, _, right in slots
            for i in range(a)
        ]
        block = inner(a, b, c, field)
        if (a, b, c) == (3, 3, 6) and field == "Q":
            block = permute_smirnov(block, group_no)
        elif group_no == 19:
            if (a, b, c) == (5, 4, 5):
                block = reorient(base_inner((4, 5, 5), field), (4, 5, 5), (2, 0, 1))
            block = tune_overlap(block, a, b, c, slots)
        else:
            block = tune_holes(block, (a, b, c), (A, B, W))
        start = len(terms)
        for tri in block:
            term = [apply(v, maps) for v, maps in zip(tri, (A, B, W))]
            if not all(term):
                continue
            if field == "Q":
                term = balance(term)
            terms.append([[[i, num(x)] for i, x in vec] for vec in term])
        plan.append(
            dict(
                outer=[r for r, _, _ in group],
                start=start,
                slots=[[l, k] for l, k, _, _ in slots],
                shape=[a, b, c],
                budget=len(block),
                products=len(terms) - start,
            )
        )
    terms = move_axes(shape, terms)
    return dict(shape=sorted(shape), rank=len(terms), terms=terms), dict(
        row_blocks=rows, inner_blocks=cols, column_blocks=columns, groups=plan, field=field
    )


def main():
    RESULTS.mkdir(exist_ok=True)
    SCHEMES.mkdir(exist_ok=True)
    plans = RESULTS / "plans"
    plans.mkdir(exist_ok=True)
    files = []
    candidates = json.loads((RESULTS / "winners.json").read_text())
    # Retain one comparison case that a later external witness superseded.
    candidates.append(
        dict(
            shape=[13, 16, 16],
            rank=1999,
            field="Q",
            layout=([4, 5, 4], [4, 4, 4, 4], [2] * 8),
            control=True,
        )
    )
    for win in candidates:
        result, plan = build(*win["layout"], win["field"])
        require(result["rank"] <= win["rank"] and result["shape"] == win["shape"], win)
        key = "x".join(map(str, result["shape"])) + "_r" + str(result["rank"])
        if win.get("control"):
            plan["control"] = True
        path = SCHEMES / (key + ".json.gz")
        write_json(path, result)
        write_json(plans / (key + ".json"), plan)
        files.append(path)
        print(key, win["field"], Counter(tuple(r["shape"]) for r in plan["groups"]))
    (SCHEMES / "SHA256SUMS").write_text(
        "".join(f"{sha256(p.read_bytes()).hexdigest()}  {p.name}\n" for p in sorted(files))
    )


if __name__ == "__main__":
    main()
