"""Strict graph schema, exact all-pairs distances, and arithmetic utilities."""
from array import array
from collections import Counter
from fractions import Fraction
from pathlib import Path
import hashlib
import json
import os
import subprocess

os.environ["CUDA_VISIBLE_DEVICES"] = ""
ROOT = Path(__file__).resolve().parent
RES = ROOT / "results"


def need(test, msg):
    if not test:
        raise ValueError(msg)


def fail(x):
    raise ValueError(f"non-integer numeral {x}")


def no_duplicates(pairs):
    out = dict(pairs)
    need(len(out) == len(pairs), "duplicate JSON key")
    return out


def load(path):
    return json.loads(path.read_text(encoding="utf8"), parse_float=fail,
                      parse_constant=fail, object_pairs_hook=no_duplicates)


def dump(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False)


def write(path, obj):
    path.parent.mkdir(exist_ok=True, parents=True)
    path.write_text(dump(obj)+"\n", encoding="utf8")


def digest(obj):
    return hashlib.sha256(dump(obj).encode()).hexdigest()


def ratio(x, y=1):
    t = Fraction(x, y)
    return [t.numerator, t.denominator]


def adjacency(doc):
    n, edges, directed = doc["n"], doc["edges"], doc["directed"]
    need(type(n) is int and 2 <= n <= 16000 and type(directed) is bool, "order or type")
    need(type(edges) is list and 0 < len(edges) <= n*(n-1), "edge list")
    adj = [[] for _ in range(n)]
    prev = [-1, -1]
    for e in edges:
        need(type(e) is list and len(e) == 2 and all(type(t) is int for t in e), "malformed edge")
        u, v = e
        need(0 <= u < n and 0 <= v < n and u != v, "loop or vertex range")
        need(directed or u < v, "undirected orientation")
        need(prev < e, "duplicate or unsorted")
        adj[u].append(v)
        if not directed:
            adj[v].append(u)
        prev = e
    if not directed:
        need(all(u in adj[v] for u in range(n) for v in adj[u]), "asymmetric")
    return adj


def compile_c(src, dest):
    subprocess.run(["gcc", "-std=c11", "-O3", "-march=native", "-Wall", "-Wextra",
                    "-Werror", str(ROOT/src), "-o", str(dest)], check=True)


def c_input(doc):
    return (f"{doc['n']} {len(doc['edges'])} {int(doc['directed'])}\n" +
            "".join(f"{u} {v}\n" for u, v in doc["edges"])).encode()


def oracle(doc, binary):
    data = subprocess.check_output([binary], input=c_input(doc))
    line, payload = data.split(b"\n", 1)
    return list(map(int, line.split())), memoryview(payload).cast("H")


def measures(doc, adj, binary=None):
    """Use shell intersections, never BFS parents, to find the girth."""
    n, direct = len(adj), doc["directed"]
    out = list(map(len, adj))
    ind = Counter(v for a in adj for v in a)
    incoming = [ind[u] for u in range(n)]
    if binary:
        stats, rows = oracle(doc, binary)
        need(len(rows) == n*n, "C matrix size")
    hist = [0] * n
    girth, diameter, bip = 2*n+1, 0, not direct
    eccentricity = []
    for s in range(n):
        dist = [-1] * n
        dist[s] = 0
        q = [s]
        for u in q:
            nxt = dist[u]+1
            for v in adj[u]:
                if dist[v] < 0:
                    q.append(v)
                    dist[v] = nxt
        need(len(q) == n, "not strongly connected")
        if binary:
            need(rows[s*n:(s+1)*n] == memoryview(array("H", dist)), f"C distance row {s}")
        ecc = dist[q[-1]]
        eccentricity.append(ecc)
        diameter = max(diameter, ecc)
        for w in dist:
            hist[w] += 1
        if direct:
            if girth > 2:
                for u in q:
                    if dist[u]+1 >= girth:
                        break
                    if s in adj[u]:
                        girth = dist[u]+1
        else:
            # Two parents close an even walk, a horizontal edge closes an odd one.
            # Restrict to radii capable of improving the bound. Check bipartition once.
            for u in q:
                h = dist[u]
                if s and 2*h >= girth:
                    break
                parents = 0
                for v in adj[u]:
                    if dist[v] == h:
                        bip = False
                        girth = min(girth, 2*h+1)
                    elif dist[v] == h-1:
                        parents += 1
                if parents >= 2:
                    girth = min(girth, 2*h)
    if girth > n:
        girth = 0
    if binary:
        need(stats == [min(out), max(out), min(incoming), max(incoming), diameter, girth],
             "C properties disagree")
    hist[0] = 0
    hist = hist[:diameter+1]
    need(sum(hist) == n*(n-1), "ordered pairs")
    return dict(degree=max(out), min_degree=min(out), min_in=min(incoming), max_in=max(incoming),
                diameter=diameter, girth=girth, radius=min(eccentricity),
                bipartite=bip if not direct else None, hops=hist,
                mean_hops=ratio(sum(i*t for i, t in enumerate(hist)), n*(n-1)))


def claims(metrics):
    return {k: metrics[k] for k in ("degree","diameter","girth")}
