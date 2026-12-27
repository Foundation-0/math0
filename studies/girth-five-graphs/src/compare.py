"""Check the neighbouring orders against the pinned public notebook as data."""
import ast
import hashlib
import json
import sys
import urllib.request
from pathlib import Path


def check_graph(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        if not (0 <= u < n and 0 <= v < n and u != v) or v in adj[u]:
            raise ValueError("bad edge")
        adj[u].add(v)
        adj[v].add(u)
    for i, row in enumerate(adj):
        marked = set(row)
        for v in row:
            other = adj[v] - {i}
            if other & marked:
                raise ValueError("short cycle in comparison")
            marked.update(other)
    return adj


def cap(r):
    # Sum of squared degrees <= r(r-1). At fixed sum, balancing minimises squares.
    if not r:
        return 0
    for e in range(r*(r-1)//2, -1, -1):
        d, rem = divmod(e*2, r)
        if r*d*d + rem*(2*d+1) <= r*(r-1):
            return e
    raise ValueError("edge cap")


def best_deletion(adj, t, known_loss):
    # Each vertex in a branch costs its degree outside the existing cut.
    # Count edges between future deletions just once by subtracting their count.
    best = known_loss
    bounds = [cap(k) for k in range(t+1)]

    def recurse(candidates, remaining, loss):
        nonlocal best
        candidates.sort()
        for j in range(len(candidates)-remaining+1):
            front = candidates[j:j+remaining]
            if loss + sum(d for d, x in front) - bounds[remaining] >= best:
                break
            deg, v = candidates[j]
            if remaining == 1:
                best = loss + deg
                return
            recurse([(d - (x in adj[v]), x) for d, x in candidates[j+1:]],
                    remaining-1, loss+deg)

    recurse([(len(row), v) for v, row in enumerate(adj)], t, 0)
    return best


def main():
    src = json.loads(Path("data/sources.json").read_bytes())["sources"]["notebook"]
    if len(sys.argv) != 2:
        raise SystemExit("supply notebook path or --fetch")
    if sys.argv[1] == "--fetch":
        url = src["url"].replace("github.com/", "raw.githubusercontent.com/").replace("/blob/", "/")
        with urllib.request.urlopen(url, timeout=60) as stream:
            raw = stream.read()
    else:
        raw = Path(sys.argv[1]).read_bytes()
    if hashlib.sha256(raw).hexdigest() != src["sha256"]:
        raise ValueError("wrong notebook bytes")
    cell = "".join(json.loads(raw)["cells"][2]["source"])
    originals = ast.literal_eval(cell.split("ae_graphs = ")[1].strip())
    if {str(k): len(v) for k, v in originals.items()} != src["entries"]:
        raise ValueError("source counts")
    graphs = {n: check_graph(n, es) for n, es in originals.items()}
    claims = {n: e for n, p, e in
              (map(int, s.split()) for s in Path("data/claims.txt").read_text().splitlines())}
    ops = json.loads(Path("data/comparisons.json").read_bytes())
    if set(map(int, ops)) != set(claims):
        raise ValueError("comparison orders")
    for n, target in claims.items():
        op = ops[str(n)]
        k = op["source"]
        edges = originals[k].copy()
        if "delete" in op:
            left = sorted(set(range(k)) - set(op["delete"]))
            labels = {x: i for i, x in enumerate(left)}
            if len(labels) != n:
                raise ValueError("cut size")
            edges = [(labels[x], labels[y]) for x, y in edges if x in labels and y in labels]
        else:
            for v, neighbours in enumerate(op["append"], k):
                if not all(0 <= x < v for x in neighbours):
                    raise ValueError("invalid extension")
                edges.extend((v, x) for x in neighbours)
            if k + len(op["append"]) != n:
                raise ValueError("extension size")
        check_graph(n, edges)
        score = len(edges)
        if n < 145:
            if k != 145 or not score < target:
                raise ValueError("induced comparison")
            m = len(originals[k])
            if m - best_deletion(graphs[k], k-n, m-score) != score:
                raise ValueError("found a larger induced subgraph")
            print(n, "induced maximum from 145", score, "new", target)
        elif score != target:
            raise ValueError("different comparison count")
        else:
            print(n, "also reachable from", k, "with", score, "edges")


if __name__ == "__main__":
    main()
