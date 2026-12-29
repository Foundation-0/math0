"""Grouped substitution on rectangular subspaces, in trace convention."""

from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from pathlib import Path
import gzip, json, math, subprocess, tempfile

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "results"
BLOCK = json.loads(gzip.decompress((ROOT / "data/blocks.json.gz").read_bytes()))
DOMAINS = ("Q", "T", "F2")


def filename(shape):
    return "x".join(map(str, shape))


def dump(path, obj):
    b = (json.dumps(obj, sort_keys=True, separators=(",", ":")) + "\n").encode()
    path.write_bytes(
        gzip.compress(b, compresslevel=3, mtime=0) if path.suffix == ".gz" else b
    )


def matmul(A, B):
    return [[sum(x * y for x, y in zip(r, c)) for c in zip(*B)] for r in A]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def inverse(A):
    n = len(A)
    X = [list(map(F, row)) + z for row, z in zip(A, eye(n))]
    for j in range(n):
        i = next(i for i in range(j, n) if X[i][j])
        X[i], X[j] = X[j], X[i]
        X[j] = [x / X[j][j] for x in X[j]]
        for i in range(n):
            if i != j:
                X[i] = [x - X[i][j] * y for x, y in zip(X[i], X[j])]
    if any(x.denominator != 1 for row in X for x in row):
        raise ValueError("nonunit pivot")
    return [list(map(int, row[n:])) for row in X]


def canon(x):
    s = next(c for c in x if c)
    return tuple(c * s for c in x)


def groups():
    """Use W's projective column representatives for a unimodular stack basis."""
    pool = defaultdict(list)
    for u, v, w in BLOCK["348G"]:
        sig = next(c for c in u if c)
        pool[canon(u)].append(([sig * x for x in v], w))
    out = []
    for u, g in pool.items():
        v, w = zip(*g)
        h = list(dict.fromkeys(canon(col) for col in zip(*w) if any(col)))
        if len(h) != len(g):
            raise ValueError("basis size")
        out.append((u, matmul(h, v), matmul(list(zip(*inverse(h))), w)))
    return out


G = groups()


def projections(d, r):
    """Dual frames X,Y with X Y^t=I. A shear can land on either edge."""
    for s in combinations(range(d), r):
        yield (s, ())
    for s in combinations(range(d), r):
        for i, j in product(range(r), range(d)):
            if j not in s:
                for edge, sign in product((0, 1), (1, -1)):
                    yield (s, (edge, i, j, sign))


def frames(d, p):
    s, change = p
    f = [[eye(d)[i] for i in s] for _ in range(2)]
    if change:
        e, i, j, k = change
        f[e][i][j] = k
    if matmul(f[0], list(zip(*f[1]))) != eye(len(s)):
        raise ValueError("dual frames")
    return f


def support(axis, p):
    s, ch = p
    if not s:
        return (0,) * 30

    def live(z, j):
        if any(z[i] and (not ch or j != ch[0] or k != ch[1]) for k, i in enumerate(s)):
            return True
        return bool(ch and j == ch[0] and z[s[ch[1]]] + ch[3] * z[ch[2]])

    a = []
    for u, V, W in G:
        if axis == 0:
            present = any(live(u[j::4], 0) for j in range(4)) and any(
                live(w[i : i + 3], 1) for w in W for i in range(0, 24, 3)
            )
        elif axis == 1:
            present = any(live(u[i : i + 4], 0) for i in range(0, 12, 4)) and any(
                live(v[i::8], 1) for v in V for i in range(8)
            )
        else:
            present = sum(
                any(live(v[i : i + 8], 0) for i in range(0, 32, 8))
                and any(live(w[i::3], 1) for i in range(3))
                for v, w in zip(V, W)
            )
        a.append(int(present))
    return tuple(a)


def profiles(axis, r, oblique=True):
    d = (3, 4, 8)[axis]
    seen = {}
    for p in projections(d, r):
        if p[1] and not oblique:
            continue
        seen.setdefault(support(axis, p), p)
    keep = []
    for v in sorted(seen, key=sum):
        if not any(all(i <= j for i, j in zip(x, v)) for x in keep):
            keep.append(v)
    return [(v, seen[v]) for v in keep]


@cache
def seed_key(s, field):
    prefix = "".join(map(str, sorted(s)))
    return next((prefix + k for k in (field[0], "T") if prefix + k in BLOCK), None)


def scan():
    profiles_all = [
        {r: profiles(i, r) for r in range(d)} for i, d in enumerate((3, 4, 8))
    ]
    sizes = [(6, 18), (8, 24), (8, 24)]
    tables = []
    payload = []
    for a, b, c in product(range(7), range(7), range(10)):
        cost = []
        for f in DOMAINS:
            key = seed_key((a, b, c), f)
            cost.append(len(BLOCK[key]) if key else 10000)
        payload.append(" ".join(map(str, cost)))
    for axis, (start, end) in enumerate(sizes):
        d = (3, 4, 8)[axis]
        t = {}
        for n in range(start, end + 1):
            q, r = divmod(n, d)
            t[n] = profiles_all[axis][r]
            payload.append(str(len(t[n])))
            for v, p in t[n]:
                payload.append(
                    " ".join(
                        str(y + q * (len(g[1]) if axis == 2 else 1))
                        for y, g in zip(v, G)
                    )
                )
        tables.append(t)
    with tempfile.TemporaryDirectory() as tmp:
        prog = tmp + "/scan"
        subprocess.run(
            ["cc", "-std=c11", "-O3", str(ROOT / "rank.c"), "-o", prog], check=True
        )
        log = subprocess.check_output(
            [prog], input="\n".join(payload) + "\n", text=True
        )
    print("layouts", math.prod(sum(len(g) for g in t.values()) for t in tables))
    winners = {}
    for row in log.splitlines():
        a, b, c, k, r, *ix = map(int, row.split())
        shape = a, b, c
        field = DOMAINS[k]
        key = (tuple(sorted(shape)), field)
        pp = [t[n][i][1] for t, n, i in zip(tables, shape, ix)]
        item = (r, sum(bool(z[1]) for z in pp), shape, pp)
        if key not in winners or item < winners[key]:
            winners[key] = item
    rows = [
        dict(
            format=filename(s), field=f, rank=v[0], shears=v[1], order=v[2], frames=v[3]
        )
        for (s, f), v in sorted(winners.items())
        if v[0] < 10000
    ]
    dump(OUT / "scan.json.gz", rows)
    return rows


if __name__ == "__main__":
    scan()
