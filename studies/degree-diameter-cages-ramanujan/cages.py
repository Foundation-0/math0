"""Replay the public graph6 records and two QC Tanner constructions."""
from collections import Counter
from hashlib import sha256
from math import gcd
from pathlib import Path
import os
import subprocess
import sys
import tempfile

os.environ["CUDA_VISIBLE_DEVICES"] = ""
ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from graph_core import adjacency, claims, compile_c, dump, load, measures, need, write

HOG = "https://houseofgraphs.org"
# Upper bounds read from the House of Graphs Cages table, 2026-12-29.
TABLE = {
    5: dict(zip(range(8, 17), (80, 96, 124, 154, 203, 226, 280, 308, 336))),
    6: {7: 90, 11: 240, 13: 336, 15: 456, 16: 496},
    7: {4: 67, 5: 152, 6: 288, 7: 546, 8: 755, 9: 1104},
    8: {4: 80}, 9: {4: 270, 5: 1056}, 10: {4: 320}, 11: {4: 712},
    12: {4: 728}, 13: {3: 272},
}
EXACT = {(7, 6), (4, 7), (4, 8), (4, 12)}
RECORDS = {f"cage_k{k}_g{g}": (k, g, n) for g, row in TABLE.items() for k, n in row.items()}
QC = {
    "qc_3_4_g8": (8, 9, [[0, 0, 0, 0], [0, 1, 7, 6], [0, 8, 2, 3]]),
    "qc_3_4_g10": (10, 37, [[0, 0, 0, 0], [0, 1, 3, 24], [0, 11, 33, 5]]),
}


def decode_graph6(data, n):
    """Read the first graph from the unmodified download, one graph per line."""
    raw = data.splitlines()[0].removeprefix(b">>graph6<<")
    need(all(63 <= c <= 126 for c in raw), "graph6 character")
    a = [x - 63 for x in raw]
    prefix = 4 if a[0] == 63 else 1
    size = ((a[1] << 12) + (a[2] << 6) + a[3]) if prefix == 4 else a[0]
    need(size == n and len(a) == prefix + (n * (n - 1) + 11) // 12, "graph6 order or length")
    bits = (c >> b & 1 for c in a[prefix:] for b in range(5, -1, -1))
    edges = sorted([u, v] for v in range(n) for u in range(v) if next(bits))
    need(not any(bits), "graph6 padding")
    return edges


def minimum(exe, q, a, cap, adj):
    data = " ".join(map(str, [q, *sum(a, []), cap]))
    lines = subprocess.check_output([exe], input=data, text=True).splitlines()
    size, b, *nodes = map(int, lines[-1].split())
    excluded = []
    for i, row in enumerate(lines[:-1], 1):
        tag, weight, visits = row.split()
        need(tag == "excluded" and int(weight) == i and int(visits) > 0, "search transcript")
        excluded.append(int(visits))
    need(size == 1 + len(excluded) == len(nodes) == len(set(nodes)), "minimum witness size")
    need(all(0 <= v < 4*q for v in nodes), "variable indices")
    check_deg = Counter(c for v in nodes for c in adj[v])
    singles = sorted(c for c in check_deg if check_deg[c] == 1)
    need(len(singles) == b <= cap, "singleton count")
    if cap:
        need(b > 0 and max(check_deg.values()) <= 2, "elementary trapping set")
        need(all(len(set(adj[v]) & set(singles)) <= 1 for v in nodes), "absorbing condition")
    else:
        need(all(x % 2 == 0 for x in check_deg.values()), "minimum support is a codeword")
    return dict(weight=size, variables=sorted(nodes), degree_one_checks=singles,
                excluded_visits_by_weight=excluded)


def fields(name):
    if name in RECORDS:
        k, g, n = RECORDS[name]
        filename = (f"cagesk{k}g{g:02d}.g6" if (k, g) in {(7, 6), (4, 7), (4, 8)}
                    else f"k{k}_g{g}_n{n}.g6")
        raw = (ROOT / "cages_src" / filename).read_bytes()
        edges = decode_graph6(raw, n)
        base = dict(order=n, exact=(k, g) in EXACT, url=HOG + "/meta-directory/cages")
        build = dict(kind="graph6", file=filename, row=1, url=HOG + "/data/cages/" + filename,
                     sha256=sha256(raw).hexdigest())
    elif name in QC:
        g, q, a = QC[name]
        # Bocharova et al., arXiv:1108.0840, Tables III-IV. A unit scale
        # relabels all fibers, row and column translations normalize borders.
        if q == 9:
            src, rows, cols, c = [[0]*4,[0,1,4,6],[0,5,2,3]], [2,0,1], [0,2,1,3], 4
        else:
            src, rows, cols, c = [[0]*4,[0,1,14,17],[0,11,6,2]], [0,1,2], [0,3,2,1], 24
        transformed = [[c*(src[i][j] - src[rows[0]][j] - src[i][cols[0]]
                          + src[rows[0]][cols[0]]) % q for j in cols] for i in rows]
        need(gcd(c,q) == 1 and transformed == a, "published QC equivalence")
        k, n = 4, 7*q
        edges = sorted([q*j+z, q*(4+i)+(z+a[i][j]) % q] for j in range(4)
                       for z in range(q) for i in range(3))
        base = dict(scope="QC test instance", order=None)
        build = dict(kind="QC", shift=a, modulus=q, variables=4*q, checks=3*q,
                     variable_degree=3, check_degree=4)
    else:
        raise ValueError("unregistered cage")
    doc = dict(id=name, directed=False, n=n, edges=edges, baseline=base, label="N0",
               construction=build)
    adj = adjacency(doc)
    expected = [3]*(4*q) + [4]*(3*q) if name in QC else [k]*n
    need(list(map(len, adj)) == expected, "cage regularity or Tanner degrees")
    if name in QC:
        # Build inside the working tree. The executable is not part of the certificate.
        with tempfile.TemporaryDirectory(dir=ROOT) as d:
            exe = Path(d) / "minimum"
            compile_c("cages_src/qc_min.c", exe)
            doc["minima"] = {
                key: minimum(exe, q, a, cap, adj)
                for key, cap in [("stopping", 0), ("elementary_absorbing", 4*q),
                                 ("elementary_absorbing_b_le_3", 3)]
            }
    return doc, k, g


def verify_cayley(doc):
    if doc["id"] not in ("cage_k3_g13", "cage_k12_g5"):
        return
    data = load(ROOT / "cages_src" / "cayley.json")[doc["id"]]
    m, e, r = data["modulus"], data["exponent_modulus"], data["action"]
    n, perm = doc["n"], data["group_to_graph"]
    need(m*e == n and pow(r,e,m) == 1 and sorted(perm) == list(range(n)), "Cayley labeling")
    edges = {tuple(pair) for pair in doc["edges"]}
    def product(i, j):
        return m*((i//m + j//m) % e) + (i + pow(r, i//m, m)*(j % m)) % m
    expected = set()
    for a,b in data["generators"]:
        need(0 <= a < m and 0 <= b < e, "generator range")
        for i in range(n):
            expected.add(tuple(sorted((perm[i],perm[product(i,a+m*b)]))))
    need(expected == edges, "Cayley edge set")
    for i in range(n):
        left = [0]*n
        for j in range(n):
            left[perm[j]] = perm[product(i,j)]
        need(len(set(left)) == n and all((min(left[x],left[y]), max(left[x],left[y])) in edges
                                         for x,y in edges), "left translation")


def restricted(name):
    if name not in ("cage_k8_g5", "cage_k4_g12"):
        return
    with tempfile.TemporaryDirectory(dir=ROOT) as d:
        exe = Path(d) / "search"
        if name == "cage_k8_g5":
            compile_c("cages_src/semidirect.c", exe)
            result = subprocess.check_output([exe, "8", "8"], text=True)
            need(result == "k=8 sessions=35 truncated=0 nodes=753513 found=0\n",
                 "cyclic semidirect product restriction")
        else:
            compile_c("cages_src/hexagon.c", exe)
            result = subprocess.check_output([exe], input=(ROOT / "cages_src" /
                                              "k4_g12_n728.g6").read_bytes())
            need(result == b"All 2184 roots, 7509135 search nodes, no compatible 17-set.\n",
                 "opposite excision restriction")


def verify_special(doc):
    expected, k, g = fields(doc["id"])
    need(doc["claims"]["degree"] == k and doc["claims"]["girth"] == g, "wrong cage target")
    for key, value in expected.items():
        need(key in doc and dump(value) == dump(doc[key]), "cage mismatch " + key)
    verify_cayley(doc)
    restricted(doc["id"])


if __name__ == "__main__" and sys.argv[1:] == ["--check"]:
    with tempfile.TemporaryDirectory(dir=ROOT) as d:
        binary = Path(d) / "bfs"
        compile_c("bfs.c", binary)
        for graph_name in [*RECORDS, *QC]:
            record = load(ROOT / "results" / "cages" / (graph_name + ".json"))
            need(claims(measures(record, adjacency(record), binary)) == record["claims"], "BFS claims")
    for graph_name in [*RECORDS, *QC]:
        record = load(ROOT / "results" / "cages" / (graph_name + ".json"))
        need(record["id"] == graph_name, "wrong cage file")
        verify_special(record)
        if graph_name in QC:
            record["minima"]["stopping"]["weight"] += 1
        else:
            record["edges"].pop()
        try:
            verify_special(record)
        except ValueError:
            continue
        raise ValueError("mutation accepted")
    print("27 records, 2 QC witnesses, 2 restricted obstructions, 29 rejected mutations")
elif __name__ == "__main__":
    for graph_name in [*RECORDS, *QC]:
        record, degree, girth = fields(graph_name)
        record["claims"] = claims(measures(record, adjacency(record)))
        need(record["claims"]["degree"] == degree and record["claims"]["girth"] == girth,
             "wrong input graph")
        write(ROOT / "results" / "cages" / (graph_name + ".json"), record)
        print(graph_name, record["n"], record["claims"]["diameter"])
