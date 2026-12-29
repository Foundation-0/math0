"""Re-score the product grid using the costs of actual missing coordinates."""

import runpy, subprocess, tempfile
from pathlib import Path
from itertools import product
from functools import cache
from collections import Counter

ROOT = Path(__file__).resolve().parent
c = runpy.run_path(str(ROOT / "compose.py"))
w = c["api"]
G = c["G"]
domains = w["DOMAINS"]


@cache
def gain(shape, f, e, local_gl=True):
    key = c["seed_key"](shape, f)
    if not key:
        return 0
    a, b = shape[e], shape[(e + 1) % 3]
    best = 0
    for q in c["orders"](tuple(map(int, key[:3])), shape):
        cnt = Counter()
        for t in c["local"](key, q):
            if (not local_gl or f == "T") and len(t[e]) != 1:
                continue
            v = dict(t[e])
            i, j = divmod(t[e][0][0], b)
            if len(v) == 1 or all(
                v.get(k * b + l, 0) * v[i * b + j]
                == v.get(i * b + l, 0) * v.get(k * b + j, 0)
                for k in range(a)
                for l in range(b)
            ):
                first = t[e][0][1]
                cnt[tuple((x, c["F"](y, first)) for x, y in t[e])] += 1
        best = max(best, max(cnt.values(), default=0))
    return best


def masks(axis, frame):
    d = (3, 4, 8)[axis]
    X, Y = w["frames"](d, frame)

    def image(M, b, L, trans=False):
        R = [M[i : i + b] for i in range(0, len(M), b)]
        if not trans:
            R = list(zip(*R))
        return tuple(tuple(sum(i * j for i, j in zip(v, x)) for v in R) for x in L)

    if axis == 0:
        return [image(u, 4, X) for u, V, W in G]
    if axis == 1:
        return []
    out = []
    for u, V, W in G:
        live = []
        for v, h in zip(V, W):
            left, right = image(v, 8, X, True), image(h, 3, Y)
            if any(map(any, left)) and any(map(any, right)):
                live.append((left, right))
        out.append(live)
    return out


@cache
def zero(A, X):
    return not any(sum(i * j for i, j in zip(v, x)) for v in A for x in X)


def search(oblique=True, local_gl=True):
    payload = []
    for s in product(range(7), range(7), range(10)):
        for f in domains:
            key = c["seed_key"](s, f)
            if key:
                payload.append(
                    " ".join(
                        map(
                            str,
                            [len(c["BLOCK"][key])]
                            + [gain(s, f, e, local_gl) for e in range(3)],
                        )
                    )
                )
            else:
                payload.append("10000 0 0 0")
    P = []
    for i, d in enumerate((3, 4, 8)):
        part = []
        for r in range(d):
            profiles = w["profiles"](i, r, oblique)
            part.extend(profiles)
            payload.append(str(len(profiles)))
            for v, p in profiles:
                payload.append(" ".join(map(str, v)))
        P.append(part)
    I, J, K = [[masks(axis, p) for v, p in z] for axis, z in enumerate(P)]
    X, Y, Z = [[w["frames"](d, p) for v, p in z] for d, z in zip((3, 4, 8), P)]
    for i, j in product(range(len(I)), range(len(J))):
        payload.append(
            str(
                sum(
                    1 << g
                    for g, (a, b) in enumerate(zip(P[0][i][0], P[1][j][0]))
                    if a and b and zero(I[i][g], tuple(map(tuple, Y[j][0])))
                )
            )
        )
    for e, parts in [(1, Y), (0, X)]:
        for i, (x, y) in enumerate(parts):
            for k in K:
                payload.append(
                    str(
                        sum(
                            1 << g
                            for g, lst in enumerate(k)
                            if P[e][i][0][g]
                            and any(zero(z[1 - e], tuple(map(tuple, y))) for z in lst)
                        )
                    )
                )
    payload.append(" ".join(str(len(g[1])) for g in G))
    with tempfile.TemporaryDirectory() as tmp:
        prog = tmp + "/scan"
        subprocess.run(
            ["cc", "-std=c11", "-O3", str(ROOT / "refine.c"), "-o", prog], check=True
        )
        log = subprocess.check_output(
            [prog], input="\n".join(payload) + "\n", text=True
        )
    wins = {}
    for line in log.splitlines():
        a, b, d, k, val, raw, *idx = map(int, line.split())
        sh = (a, b, d)
        key = w["filename"](sorted(sh)), domains[k]
        frames = [x[i][1] for x, i in zip(P, idx)]
        cost = val, sum(bool(p[1]) for p in frames), raw, sh, frames
        if key not in wins or cost < wins[key]:
            wins[key] = cost
    rows = [
        dict(
            format=n,
            field=f,
            estimate=v[0],
            rank=v[2],
            shears=v[1],
            order=v[3],
            frames=v[4],
        )
        for (n, f), v in sorted(wins.items())
        if v[2] < 10000
    ]
    return rows


if __name__ == "__main__":
    w["dump"](ROOT / "results/refined.json.gz", search())
