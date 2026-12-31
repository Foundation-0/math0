"""Translate cyclic edge orbits to voltage graphs and lift candidate rotations."""

import json
import subprocess
from pathlib import Path

PERIODS = {78: 13, 90: 15, 120: 20, 132: 22, 128: 16, 140: 10, 144: 8, 150: 15, 160: 8}


def read_code(slug):
    path = "results/codes/" + slug + ".json"
    with open(path) as f:
        obj = json.load(f)
    return obj["n"], obj["hx"] + obj["hz"]


def quotient(slug, k):
    n, rows = read_code(slug)
    v = n + len(rows)
    if k is None:
        k = 6 if slug == "144-12-12" else PERIODS.get(n, 1)
    r = (16 if n == 160 else 15 if n == 150 else k) // k if k != 1 else 1
    ns = k * r

    def at(a, i):
        return (a // r) * ns + a % r + i * r

    def label(v):
        return (v // ns * r + v % r, (v // r) % k)

    quots = []
    for j in range(n // k, v // k):
        for vv in rows[at(j, 0) - n]:
            a, s = label(vv)
            for i in range(k):
                if at(a, (s + i) % k) not in rows[at(j, i) - n]:
                    raise ValueError((slug, k, j, vv, i))
            quots.append((j, a, s))
    return v // k, k, quots, at


def lift(slug, k, fn):
    n, k, edges, at = quotient(slug, k)
    rotations = []
    for j, line in enumerate(Path(fn).read_text().splitlines()):
        if j % n == 0:
            rotations.append([None] * (n * k))
        darts = list(map(int, line.split()))
        for i in range(k):
            row = []
            for d in darts:
                a, b, s = edges[d // 2]
                if d % 2:
                    a, b, s = b, a, -s
                if a != j % n:
                    raise ValueError("incidence")
                row.append(at(b, (i + s) % k))
            rotations[-1][at(j % n, i)] = row
    return rotations


def layer_cert(rot):
    v = len(rot)
    parent = list(range(v))

    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i

    succ = {}
    for i, row in enumerate(rot):
        for j, site in enumerate(row):
            parent[root(i)] = root(site)
            succ[site, i] = i, row[(j + 1) % len(row)]
    faces = rot.count([])
    edges = len(succ) // 2
    while succ:
        faces += 1
        e = next(iter(succ))
        while e in succ:
            e = succ.pop(e)
    c = sum(i == j for i, j in enumerate(parent))
    if v - edges + faces != 2 * c:
        raise ValueError("nonplanar rotation")
    return dict(edges=edges, faces=faces, components=c, rotation=rot)


def route(slug, seed, base):
    n, _, edges, _ = quotient(slug, 1)
    if slug == "79-17-7":
        params = ["77", "700000", "10", ".29", "0"]
    else:
        params = ["37", "500000", "6", ".21", ".05"]
    destinations = [target for u, v, _ in edges for target in (v, u)]
    lines = [f"{n} {len(edges)}"] + [f"{a} {b}" for a, b, _ in edges]
    available = set(range(2 * len(edges)))
    for layer in seed["darts"]:
        layer_cert([[destinations[d] for d in row] for row in layer])
        for u, row in enumerate(layer):
            for d in row:
                if destinations[d ^ 1] != u:
                    raise ValueError("reversed dart")
                available.remove(d)
            lines.append(" ".join(map(str, [len(row), *row])))
    unused = seed["unused"]
    for e in unused:
        available.remove(2 * e)
        available.remove(2 * e + 1)
    if available:
        raise ValueError("incomplete seed")
    lines.append(" ".join(map(str, [len(unused), *unused])))
    fn = base / (slug + ".route")
    subprocess.run(
        [base / "route", *params, fn],
        input="\n".join(lines),
        text=True,
        check=True,
        stderr=subprocess.DEVNULL,
    )
    seq = iter(map(int, fn.read_text().split()))
    rots = [
        [[destinations[next(seq)] for _ in range(next(seq))] for _ in range(n)]
        for _ in range(2)
    ]
    count = next(seq)
    if count:
        extra = [[] for _ in range(n)]
        for _ in range(count):
            u, v, _ = edges[next(seq)]
            extra[u].append(v)
            extra[v].append(u)
        rots.append(extra)
    return rots


if __name__ == "__main__":
    base = Path("work/planar")
    base.mkdir(exist_ok=True, parents=True)
    out = Path("results/planar")
    out.mkdir(exist_ok=True, parents=True)
    for src, exe in [("planar_search.cpp", "search"), ("planar_route.cpp", "route")]:
        subprocess.run(["g++", "-O3", "-std=c++17", src, "-o", base / exe], check=True)
    seeds = json.loads(Path("planar_seeds.json").read_text())
    for codefile in sorted(Path("results/codes").glob("*.json")):
        slug = codefile.stem
        if slug in seeds:
            rotations = route(slug, seeds[slug], base)
        else:
            n, k, edges, _ = quotient(slug, None)
            data = [str(x) for x in [n, len(edges), k]]
            data.extend(" ".join(map(str, e)) for e in edges)
            layers = 3 if slug.split("-")[0] in ("63", "118", "136") else 2
            steps = 500000 if k > 1 else 400000
            fn = base / (slug + ".rot")
            subprocess.run(
                [base / "search", "41", str(layers), str(steps), "40", fn],
                input="\n".join(data),
                text=True,
                check=True,
                stderr=subprocess.DEVNULL,
            )
            rotations = lift(slug, k, fn)
        layers = list(map(layer_cert, rotations))
        cert = dict(theta=2 if len(layers) == 2 else [2, 3], layers=layers)
        (out / codefile.name).write_text(json.dumps(cert, separators=(",", ":")) + "\n")
        print(slug, len(layers))
