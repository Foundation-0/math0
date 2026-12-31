"""Exact degree-diameter witnesses. All vertices numbered from zero."""
import itertools
import os
import sys
import tempfile
from hashlib import sha256
from pathlib import Path

os.environ["CUDA_VISIBLE_DEVICES"] = ""
ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from graph_core import adjacency, claims, compile_c, dump, measures, need, write

WIKI = "http://combinatoricswiki.org/wiki/The_Degree_Diameter_Problem_for_"
RECENT = "https://quantavane.com/achievements/vertex-symmetric-digraphs/"
UPC = "https://web.mat.upc.edu/francesc.comellas/delta-d/"
CAYLEY = {
    # alphabet size, group order, previous vertex-symmetric order, generators as cycles
    (3, 4): (7, 72, 60, [
        [[5, 6, 7]],
        [[2, 3], [4, 6, 7, 5]],
        [[1, 2, 3], [4, 6, 7]],
    ]),
    (3, 6): (8, 360, 336, [
        [[4, 5, 6, 7, 8]],
        [[2, 3], [4, 5], [6, 7, 8]],
        [[1, 2, 3], [4, 6, 7, 5, 8]],
    ]),
    (4, 3): (6, 72, 60, [
        [[3, 5], [4, 6]],
        [[2, 4, 6], [3, 5]],
        [[1, 2, 3, 6], [4, 5]],
        [[1, 4, 5, 2, 3, 6]],
    ]),
}
KAUTZ = [(3, 4), (3, 5), (3, 6), (4, 3), (4, 4), (5, 3)]
# public input files, order and line format (edge / half-adjacency / full-adjacency)
INPUTS = {
    (10, 2): ("G10_2.nxadj", 91, "half"),
    (11, 2): ("deg11D3_108.edges", 108, "edge"),
    (15, 2): ("deg15_diam2_n190_adjlist.txt", 190, "full"),
    (16, 2): ("graph_d16_k2_n216.edges", 216, "edge"),
    (6, 3): ("deg6_diam3_n126.txt", 126, "full"),
    (7, 3): ("n184d7k3_edges.txt", 184, "edge"),
    (8, 3): ("deg8_diam3_n262_a.edges", 262, "edge"),
    (9, 3): ("n585d9k3_adjlist.txt", 585, "half"),
    (10, 3): ("n650d10k3_adjlist.txt", 650, "half"),
    (11, 3): ("deg11_diam3_n744.txt", 744, "full"),
    (12, 3): ("n880d12k3_edges.txt", 880, "edge"),
    (13, 3): ("n1032d13k3_edges.txt", 1032, "edge"),
    (4, 4): ("104c_d4D4.txt", 104, "edge"),
    (5, 4): ("graph_d5_k4_n252.edges", 252, "edge"),
    (6, 4): ("graph_d6_k4_n441.edges", 441, "edge"),
    (3, 5): ("AlFiYe70_adjlist.txt", 70, "half"),
    (4, 5): ("Del364deg4D5_adjlist.txt", 364, "half"),
    (5, 5): ("deg5D5_660_edges.txt", 660, "edge"),
    (3, 6): ("Exoo_132_NXadjlist.txt", 132, "half"),
    (4, 6): ("deg4-dia6-n760.edges.txt", 760, "edge"),
}
ZENODO = {(6, 3): 24064364, (11, 3): 25387114}
KINDS = {"vt_directed": CAYLEY, "kautz": KAUTZ, "general": INPUTS,
         "haar": [(7, 3), (11, 3)], "loz": [(8, 4)], "mms": [(13, 2)]}
NAMES = {f"{kind}_{d}_{diam}": (kind, d, diam)
         for kind, cells in KINDS.items() for d, diam in cells}


def permutation(k, cycles):
    perm = list(range(k))
    used = set()
    for cycle in cycles:
        for i, j in zip(cycle, cycle[1:] + cycle[:1]):
            need(1 <= i <= k and i not in used, "cycle collision")
            perm[i-1] = j-1
            used.add(i)
    need(sorted(perm) == list(range(k)), "non-bijection")
    return tuple(perm)


def compose(x, y):
    """Right actions. First x, then y."""
    return tuple(y[i] for i in x)


def directed_cayley(d, diam):
    k, n, prior, cycles = CAYLEY[d, diam]
    gs = [permutation(k, c) for c in cycles]
    identity = tuple(range(k))
    need(len(set(gs)) == d and identity not in gs, "Cayley generators")
    group = [identity]
    index = {identity: 0}
    edges = set()
    for u, x in enumerate(group):
        for s in gs:
            y = compose(x, s)
            if y not in index:
                index[y] = len(group)
                group.append(y)
            edges.add((u, index[y]))
    need(len(group) == n and len(edges) == n*d, "group order")
    # Generator left translations commute with every arc and act transitively.
    # Also check that the n left translations are distinct and bijective.
    for x in group:
        translation = [index[compose(x, y)] for y in group]
        need(len(set(translation)) == n and translation[0] == index[x], "regular action")
    for s in gs:
        p = [index[compose(s, x)] for x in group]
        need(all((p[u], p[v]) in edges for u, v in edges), "not an automorphism")
    data = dict(kind="permutation_cayley", alphabet=k, cycles=cycles,
                convention="right action, generator BFS order", subgroup_order=n)
    base = dict(category="vertex-symmetric digraphs", order=prior,
                url=WIKI+"Vertex_Symmetric_Digraphs", update=RECENT,
                wiki_order=333 if (d, diam) == (3, 6) else prior,
                unrestricted_order=(d+1)*d**(diam-1))
    need(n > prior, "directed VT comparison")
    return n, sorted([u, v] for u, v in edges), data, base


def kautz(d, diam):
    words = {t: i for i, t in enumerate(
        t for t in itertools.product(range(d+1), repeat=diam)
        if all(a != b for a, b in zip(t, t[1:])))}
    need(len(words) == (d+1)*d**(diam-1), "Kautz order")
    edges = sorted([i, words[t[1:]+(x,)]] for t, i in words.items()
                   for x in range(d+1) if x != t[-1])
    return len(words), edges, dict(kind="Kautz", symbols=d+1, length=diam)


def metacyclic(m, n, a):
    """(x,y)(u,v) = (x+u, y a^u+v) in C_m acting on C_n."""
    need(pow(a, m, n) == 1, "invalid action")
    def mul(p, q):
        x, y = p
        u, v = q
        return (x+u) % m, (y*pow(a, u, n)+v) % n
    def inverse(p):
        x, y = p
        z = (-x % m, -y*pow(a, -x, n) % n)
        need(mul(p, z) == mul(z, p) == (0, 0), "group inverse")
        return z
    group = list(itertools.product(range(m), range(n)))
    return group, mul, inverse


def haar(d):
    if d == 7:
        m, n, a = 8, 5, 2
        voltages = [(0, 0), (6, 3), (0, 3), (6, 2), (5, 2), (4, 1), (1, 2)]
    else:
        m, n, a = 1, 95, 1
        voltages = [(0, y) for y in (0, 23, 57, 16, 53, 79, 31, 29, 43, 78, 34)]
    group, mul, inverse = metacyclic(m, n, a)
    idx = {g: i for i, g in enumerate(group)}
    neg = list(map(inverse, voltages))
    for first, second in [(voltages, neg), (neg, voltages)]:
        need({mul(x, y) for x in first for y in second} == set(group), "differences")
    edges = sorted([i, len(group)+idx[mul(g, s)]] for i, g in enumerate(group)
                   for s in voltages)
    if d == 11:  # dihedral group, generators are reflections
        dihedral, multiply, inverse = metacyclic(2, n, n-1)
        index = {x: i for i, x in enumerate(dihedral)}
        # layer 0 at coordinate x represents (0,-x), layer 1 represents (1,x)
        ids = [index[(0, -x % n)] for x in range(n)] + list(range(n, 2*n))
        arcs = {(ids[u], ids[v]) for u, v in edges}
        need(arcs == {(index[g], index[multiply(g, (1, y))]) for g in dihedral[:n]
                      for _, y in voltages}, "dihedral identification")
    info = dict(kind="Haar", m=m, n=n, a=a, voltages=[list(s) for s in voltages])
    return len(group)*2, edges, info


def loz():
    group, mul, inverse = metacyclic(20, 55, 2)
    idx = {g: i for i, g in enumerate(group)}
    s = [(4, 27), (12, 11), (9, 9), (19, 11)]
    s += list(map(inverse, s))
    need(len(set(s)) == 8 and (0, 0) not in s, "Loz generators")
    arcs = {(i, idx[mul(x, g)]) for i, x in enumerate(group) for g in s}
    need(all((j, i) in arcs for i, j in arcs), "Loz symmetry")
    info = dict(kind="Loz", m=20, n=55, a=2, generators=[list(x) for x in s])
    return len(group), sorted([i, j] for i, j in arcs if i < j), info


def mms9():
    # F_3[t]/(t^2+1), element a+bt represented by a+3b
    def add(x, y):
        return (x % 3+y % 3) % 3+3*((x//3+y//3) % 3)
    def mul(x, y):
        a, b, c, e = x % 3, x//3, y % 3, y//3
        return (a*c-b*e) % 3+3*((a*e+b*c) % 3)
    field = range(9)
    even = {mul(x, x) for x in range(1, 9)}
    odd = set(range(1, 9))-even
    arcs = set()
    for i, j in itertools.product(field, repeat=2):
        for layer, steps in enumerate((even, odd)):
            u = layer*81+9*i+j
            for s in steps:
                arcs.add((u, layer*81+9*i+add(j, s)))
        for l in field:
            u = 9*i+add(j, mul(i, l))
            v = 81+9*l+j
            arcs.update(((u, v), (v, u)))
    need(all((j, i) in arcs for i, j in arcs), "MMS symmetry")
    return 162, sorted([i, j] for i, j in arcs if i < j), dict(kind="MMS", q=9)


def archived(d, diam):
    path, n, fmt = INPUTS[d, diam]
    url = UPC + f"desc_g/adjacencies/adjD{diam}/{path}"
    if (d, diam) in ZENODO:
        url = f"https://zenodo.org/records/{ZENODO[d, diam]}/files/{path}?download=1"
    raw = (ROOT / "degree_src" / "upc" / path).read_bytes()
    rows = [l.strip() for l in raw.decode("latin1").splitlines()
            if l.strip() and not l.lstrip().startswith("#")]
    if (d, diam) == (3, 5):
        rows = [s.replace(", ", ",") for s in rows]
        idx = {s.split()[0]: i for i, s in enumerate(rows)}
        parsed = [[idx[v] for v in s.split()] for s in rows]
    else:
        parsed = [list(map(int, s.split())) for s in rows]
    if fmt == "edge":
        need(all(len(row) == 2 for row in parsed), "edge source shape")
    else:
        need(sorted(row[0] for row in parsed) == list(range(n)), "source vertex list")
    pairs = [(row[0], v) for row in parsed for v in row[1:]]
    arcs = set(pairs)
    need(len(arcs) == len(pairs), "duplicate in source")
    if fmt == "full":
        need(all((v, u) in arcs for u, v in arcs), "asymmetric source")
        edges = sorted([u, v] for u, v in pairs if u < v)
    else:
        edges = sorted(sorted(p) for p in pairs)
    data = dict(kind="published", file=path, format=fmt, url=url, sha256=sha256(raw).hexdigest())
    return n, edges, data


def fields(name):
    need(name in NAMES, "unknown degree witness")
    kind, d, diam = NAMES[name]
    if kind == "vt_directed":
        n, edges, data, base = directed_cayley(d, diam)
    else:
        if kind == "haar":
            n, edges, data = haar(d)
            cat, url = "bipartite", WIKI+"Bipartite_Graphs"
        elif kind == "kautz":
            n, edges, data = kautz(d, diam)
            cat, url = "digraphs", WIKI+"General_Digraphs"
        else:
            if kind == "loz":
                n, edges, data = loz()
            elif kind == "mms":
                n, edges, data = mms9()
            else:
                n, edges, data = archived(d, diam)
            cat, url = "general", UPC+f"desc_g/desc_g{diam}.html#{d}{diam}"
        base = dict(category=cat, order=n, url=url)
    return dict(id=name, directed=kind in ("vt_directed", "kautz"), n=n,
                edges=edges, construction=data, baseline=base,
                label="N1" if kind == "vt_directed" else "N0"), d, diam


def verify_special(doc):
    standard, d, diam = fields(doc["id"])
    for key, value in standard.items():
        need(key in doc and dump(doc[key]) == dump(value), "degree witness mismatch " + key)
    need(doc["claims"]["degree"] == d and doc["claims"]["diameter"] == diam,
         "wrong degree or diameter")


def audit_search(binary):
    """Replay positive hits, including those superseded in the same run."""
    folder = ROOT / "degree_src" / "search"
    winners = {(72, 40): (4, 3), (72, 43): (3, 4), (360, 120): (3, 6)}
    tested = set()
    for line in (folder / "hits.txt").read_text().splitlines():
        parts = line.split()
        if parts[parts.index("miss")+1] != "0" or "id" not in parts:
            continue
        n = int(parts[parts.index("n")+1])
        i = int(parts[parts.index("id")+1])
        diameter = int(parts[parts.index("D")+1])
        directed = "iter" not in parts
        end = parts.index("trials") if directed else len(parts)
        gen = list(map(int, parts[parts.index("gens")+1:end]))
        lines = (folder / f"G{n}_{i}.txt").read_text().splitlines()
        need(list(map(int, lines[0].split())) == [n, i, len(lines)-1], "group header")
        maps = [tuple(map(int, s.split())) for s in lines[1:]]
        base = tuple(range(n))
        need(all(tuple(sorted(p)) == base for p in maps), "malformed right action")
        action = {0: base}
        queue = [0]
        for x in queue:
            for p in maps:
                y = compose(action[x], p)
                if y[0] not in action:
                    action[y[0]] = y
                    queue.append(y[0])
                need(y == action[y[0]], "action not regular")
        need(len(action) == n, "action not transitive")
        labels = [0]
        lookup = {0: 0}
        if directed:
            for u in labels:
                for v in gen:
                    w = action[v][u]
                    if w not in lookup:
                        lookup[w] = len(labels)
                        labels.append(w)
            need(len(labels) == n, "unreachable")
        else:
            lookup = dict(enumerate(range(n)))
        edges = sorted([lookup[u], lookup[action[v][u]]+(0 if directed else n)]
                       for u in range(n) for v in gen)
        graph = dict(n=n if directed else 2*n, directed=directed, edges=edges)
        stats = measures(graph, adjacency(graph), binary)
        need(stats["diameter"] == diameter and stats["degree"] == len(gen), "missed target")
        if (n, i) in winners:
            need(edges == directed_cayley(*winners[n, i])[1], "GAP and cycle witnesses disagree")
        need((n, i) not in tested, "duplicate positive hit")
        tested.add((n, i))
        print("search hit", n, i, claims(stats), stats["mean_hops"])
    need(tested == set(winners) | {(64, 32), (351, 12), (360, 129), (40, 3), (40, 11)},
         "missing search hit")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
        binary = Path(tmp)/"bfs"
        compile_c("bfs.c", binary)
        audit_search(binary)
        for name in NAMES:
            doc, d, diam = fields(name)
            stats = measures(doc, adjacency(doc), binary)
            doc["claims"] = claims(stats)
            verify_special(doc)
            write(ROOT/"results"/"degree_diameter"/(name+".json"), doc)
            print(name, doc["n"], stats["girth"], stats["hops"], stats["mean_hops"])
