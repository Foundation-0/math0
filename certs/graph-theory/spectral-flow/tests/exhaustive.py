"""All connected labelled simple graphs of orders two through five.

A small independent dual search can avoid both transport flows and shortest
paths. Anchor vertex zero. Along a spanning tree enumerate increments in
{-1,0,1}, retaining extensions that satisfy the remaining edge constraints.
"""

from itertools import combinations, product
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from spectral_flow.certificate import generate_graph, verify
from spectral_flow.core import require
from spectral_flow.graphs import graph, edges


def tree(g):
    seen = {0}
    order = []
    queue = [0]
    for u in queue:
        for v in g[u]:
            if v not in seen:
                seen.add(v)
                queue.append(v)
                order.append((u, v))
    return order


def check_duals(g, order, text):
    n = len(g)
    pairs = edges(g)
    best = [[0, 0] for _ in pairs]
    deg = list(map(len, g))
    for increments in product((-1, 0, 1), repeat=n-1):
        phi = [0]*n
        for (u, v), inc in zip(order, increments):
            phi[v] = phi[u] + inc
        if any(abs(phi[u]-phi[v]) > 1 for u, v in pairs):
            continue
        score = [sum(phi[j] for j in row) for row in g]
        for (u, v), row in zip(pairs, best):
            delta = deg[v]*score[u] - deg[u]*score[v]
            row[0] = max(row[0], delta)
            row[1] = max(row[1], delta + deg[u]*deg[v]*(phi[u]-phi[v]))
    lines = text.splitlines()
    for i, (u, v) in enumerate(pairs):
        for lazy in range(2):
            w = lines[4+3*i+lazy].split()[0]
            num, _, den = w.partition("/")
            scale = (1+lazy)*deg[u]*deg[v]
            require(int(num)*scale == best[i][lazy]*int(den or "1"), "dual enumeration")


def main():
    counts = []
    total = 0
    with TemporaryDirectory() as tmp:
        paths, rows = [], []
        for n in range(2, 6):
            options = list(combinations(range(n), 2))
            count = 0
            for mask in range(1 << len(options)):
                pairs = [e for i, e in enumerate(options) if (mask >> i) & 1]
                g = graph(n, pairs)
                order = tree(g)
                if len(order) != n-1:
                    continue
                count += 1
                total += 2*len(pairs)
                text = generate_graph(g)
                rows.append(verify(text))
                check_duals(g, order, text)
                path = Path(tmp) / f"{n}-{mask}.cert"
                path.write_bytes(text.encode("ascii"))
                paths.append(path)
            counts.append(count)
        require(counts == [1, 4, 38, 728], "connected graph count")
        expected = ("\n".join(rows) + "\n").encode("ascii")
        for program in ("spectral_flow_cert", "spectral_flow_san"):
            proc = subprocess.run([ROOT / "build" / program, *paths],
                                  capture_output=True, check=True, timeout=90)
            require(proc.stdout == expected and not proc.stderr, f"{program} disagreement")
    print(f"All {sum(counts)} small connected labelled graphs passed, {total} dual searches")


if __name__ == "__main__":
    main()
