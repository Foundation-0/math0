"""Construct the data, checking each claim by a separate calculation."""

from collections import Counter
from itertools import combinations, permutations

import activity
import deletion
import evaluations
import subsets
from algebra import (bridges, colour_errors, components, degrees, evaluate, flow_errors,
                     multiply, require, specialize, value)
from enumerate_maps import all_flows, colourings, edge_colourings, flows
from graphs import embeddings


POINTS = dict(trees=(1, 1), forests=(2, 1), connected=(1, 2), subsets=(2, 2), acyclic=(2, 0))


def orders(m):
    indices = tuple(range(m))
    if m <= 6:
        yield from permutations(indices)
    else:
        for i in range(m):
            yield indices[i:] + indices[:i]
        yield indices[::-1]
        yield indices[::2] + indices[1::2]


def check_activity(graph, t):
    n, edges = graph
    count = 0
    for order in orders(len(edges)):
        ordered = tuple(edges[i] for i in order)
        require(activity.tutte(n, ordered) == t, f"activity mismatch at order {order}")
        count += 1
    return count


def check_counts(t, counts, m):
    for key, (x, y) in POINTS.items():
        require(evaluate(t, x, y) == counts[key], f"incorrect {key} evaluation")
    require(counts["subsets"] == 1 << m, "edge subset count")


def check_sample(graph, k, sample):
    n, edges = graph
    colours, labels = sample["colours"], sample["flow"]
    require((colours is None) == (sample["chi"] == 0), "missing or extra colouring")
    require((labels is None) == (sample["phi"] == 0), "missing or extra flow")
    if colours is not None:
        require(len(colours) == n and all(type(a) is int and 0 <= a < k for a in colours),
                "invalid palette")
        require(colour_errors(edges, colours) == 0, "monochromatic edge")
    if labels is not None:
        check_flow(graph, k, labels)


def check_flow(graph, k, labels):
    n, edges = graph
    require(len(labels) == len(edges) and all(type(a) is int and 0 < a < k for a in labels),
            "invalid nonzero residue")
    require(flow_errors(n, edges, k, labels) == 0, "flow conservation")


def compare_maps(t, c, rank, nullity, chi, phi, sample):
    k = sample["k"]
    require(value(chi, k) == sample["chi"] ==
            (-1)**rank * k**c * evaluate(t, 1-k, 0), "chromatic specialization")
    require(value(phi, k) == sample["phi"] ==
            (-1)**nullity * evaluate(t, 0, 1-k), "flow specialization")


def check_factors(t, chi, phi, cuts, loops):
    require(min(i for i, _ in t) == len(cuts), "bridge factor")
    require(min(j for _, j in t) == len(loops), "loop factor")
    require((phi == [0]) == bool(cuts), "identical flow vanishing")
    require((chi == [0]) == bool(loops), "identical chromatic vanishing")


def certify_graph(name, graph):
    n, edges = graph
    m, c = len(edges), components(n, edges)
    r = n - c
    t = deletion.tutte(n, edges)
    require(all(type(a) is int and a > 0 and 0 <= i <= r and 0 <= j <= m-r
                for (i, j), a in t.items()), "invalid Tutte coefficients")
    tested = check_activity(graph, t)
    counts = evaluations.counts(n, edges)
    check_counts(t, counts, m)

    chi, phi = specialize(t, c, r, m-r)
    require((chi, phi) == subsets.specializations(n, edges), "subset inclusion-exclusion")
    cuts = bridges(n, edges)
    loops = [i for i, (u, v) in enumerate(edges) if u == v]
    check_factors(t, chi, phi, cuts, loops)
    samples = []
    for k in range(1, 6):
        nc, colouring = colourings(n, edges, k)
        nf, flow = flows(n, edges, k)
        sample = dict(k=k, chi=nc, phi=nf, colours=colouring, flow=flow)
        compare_maps(t, c, r, m-r, chi, phi, sample)
        check_sample(graph, k, sample)
        samples.append(sample)
    return dict(name=name, n=n, edges=edges, components=c, bridges=cuts, loops=loops,
                terms=[[i, j, t[i, j]] for i, j in sorted(t)], orders=tested,
                counts=counts, chi=chi, phi=phi, samples=samples)


def polynomial(row):
    return {(i, j): a for i, j, a in row["terms"]}


def check_embedding(graph, dual, faces):
    """For simple primals, darts are ordered endpoint pairs."""
    n, edges = graph
    darts = {(a, b) for u, v in edges for a, b in ((u, v), (v, u))}
    require(len(darts) == 2 * len(edges) and components(n, edges) == 1,
            "expected a connected simple primal")
    require(n - len(edges) + len(faces) == 2 and len(faces) == dual.n, "spherical Euler count")
    owner = {}
    rotation = [{} for _ in range(n)]
    for i, face in enumerate(faces):
        require(len(face) >= 3, "short face")
        for j, v in enumerate(face):
            u, w = face[j-1], face[(j+1) % len(face)]
            require((u, v) in darts and (u, v) not in owner, "invalid or repeated dart")
            owner[u, v] = i
            rotation[v][u] = w
    require(set(owner) == darts, "missing dart")
    for turn in rotation:
        start = next(iter(turn))
        v, visited = start, set()
        while v not in visited:
            visited.add(v)
            v = turn[v]
        require(v == start and visited == turn.keys(), "split vertex in rotation")
    induced = Counter(tuple(sorted((owner[u, v], owner[v, u]))) for u, v in edges)
    expected = Counter(tuple(sorted(edge)) for edge in dual.edges)
    require(induced == expected, "dual edge multiset")


def check_dual(a, b):
    require(polynomial(a) == {(j, i): c for i, j, c in b["terms"]}, "dual swap")
    for left, right in ((a, b), (b, a)):
        require(left["chi"] == [0] + right["phi"], "dual specialization coefficients")
        for s, t in zip(left["samples"], right["samples"], strict=True):
            require(s["k"] == t["k"] and s["chi"] == s["k"] * t["phi"],
                    "dual colouring-flow identity")


def certify_duals(graphs, rows):
    pairs = []
    for name, dual, faces in embeddings():
        check_embedding(graphs[name], graphs[dual], faces)
        check_dual(rows[name], rows[dual])
        pairs.append(dict(primal=name, dual=dual, faces=faces))
    return pairs


def check_equivalent(graphs, rows, names, biconnected):
    sequences = []
    first = rows[names[0]]
    for name in names:
        graph, row = graphs[name], rows[name]
        n, edges = graph
        require(components(n, edges) == 1, "disconnected example")
        if biconnected:
            require(n >= 3 and all(components(n, edges, v) == 1 for v in range(n)),
                    "cut vertex")
        else:
            require(len(edges) == n-1 and polynomial(row) == {(n-1, 0): 1}, "tree formula")
        for key in ("terms", "chi", "phi"):
            require(row[key] == first[key], "equivalence mismatch")
        sequences.append(degrees(*graph))
    require(len(set(map(tuple, sequences))) == len(names), "non-isomorphism witness")
    return dict(names=names, degrees=sequences, biconnected=biconnected)


def check_minor(graph, branches):
    n, edges = graph
    require(len(branches) == 5 and sorted(v for part in branches for v in part) == list(range(n)),
            "minor partition")
    block = {v: i for i, part in enumerate(branches) for v in part}
    require(all(len(part) == 2 and tuple(part) in edges for part in branches),
            "missing contracted edge")
    cross = {tuple(sorted((block[u], block[v]))) for u, v in edges if block[u] != block[v]}
    require(cross == set(combinations(range(5), 2)), "incomplete K5 minor")


def check_all_five(graph, vectors):
    require(len(vectors) == len(set(map(tuple, vectors))) == 240, "incomplete 5-flow set")
    for labels in vectors:
        check_flow(graph, 5, labels)


def certify_snark(graphs, rows):
    g, row = graphs["Petersen"], rows["Petersen"]
    require(g.n == 10 and len(g.edges) == 15 and degrees(*g) == [3] * 10
            and row["components"] == 1 and not row["bridges"], "Petersen structure")
    branches = [[i, i+5] for i in range(5)]
    check_minor(g, branches)
    factored = [10, -5, 1]
    for root in range(1, 5):
        factored = multiply(factored, [-root, 1])
    require(row["phi"] == factored, "Petersen flow factorization")
    require([s["phi"] for s in row["samples"]] == [0, 0, 0, 0, 240], "snark counts")
    edge_counts = {name: edge_colourings(*graphs[name], 3) for name in ("Petersen", "cube")}
    require(edge_counts == {"Petersen": 0, "cube": 24}, "cubic edge colourings")
    vectors = list(all_flows(*g, 5))
    check_all_five(g, vectors)
    return dict(K5_branches=branches, edge_colourings_3=edge_counts), vectors
