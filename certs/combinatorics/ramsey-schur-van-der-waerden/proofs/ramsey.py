"""Two-colour clique certificates. Vertices start at zero and set bits are red."""

from copy import deepcopy
from functools import cache
from itertools import combinations
from math import comb


def _circulant(n, steps):
    return [sum(1 << ((i + s) % n) for s in steps) for i in range(n)]


def _cliques(rows):
    # Extend each edge i < j only by common neighbours larger than j.
    triangles = fours = 0
    for i, j in combinations(range(len(rows)), 2):
        if rows[i] & (1 << j):
            common = rows[i] & rows[j] & (-2 << j)
            triangles += common.bit_count()
            while common:
                bit = common & -common
                common ^= bit
                fours += (rows[bit.bit_length() - 1] & common).bit_count()
    return triangles, fours


def _graph(rows):
    all_bits = (1 << len(rows)) - 1
    blue = [all_bits ^ row ^ (1 << i) for i, row in enumerate(rows)]
    r3, r4 = _cliques(rows)
    b3, b4 = _cliques(blue)
    return {"rows": rows, "counts": [r3, b3, r4, b4]}


def _triangle_histogram():
    bits = {edge: 1 << i for i, edge in enumerate(combinations(range(6), 2))}
    masks = [sum(bits[e] for e in combinations(t, 2)) for t in combinations(range(6), 3)]
    bins = [0] * (len(masks) + 1)
    for graph in range(1 << len(bits)):
        mono = sum((graph & m) == 0 or (graph & m) == m for m in masks)
        bins[mono] += 1
    return bins


def _first_fit():
    # Process edges in lexicographic order, trying red before blue.
    rows = [[0] * 5 for _ in range(2)]
    trace = {"red": [], "blue": []}
    for i, j in combinations(range(5), 2):
        for colour, graph in zip(("red", "blue"), rows):
            if not graph[i] & graph[j]:
                graph[i] |= 1 << j
                graph[j] |= 1 << i
                trace[colour].append([i, j])
                break
        else:
            trace["blocked"] = [i, j]
            return trace
    raise ValueError("first fit unexpectedly succeeded")


def generate():
    cycle = _circulant(5, {1, -1})
    changed = cycle.copy()
    changed[0] ^= 1 << 2
    changed[2] ^= 1
    graphs = {
        "cycle": _graph(cycle),
        "minimum": _graph(_circulant(6, {1, -1})),
        "circulant": _graph(_circulant(8, {1, -1, 4})),
        "paley": _graph(_circulant(17, {x * x % 17 for x in range(1, 17)})),
        "flip": _graph(changed),
    }

    # Normalise the majority colour at 0 to red and select neighbours 1, 2, 3.
    triples = []
    for mask in range(8):
        edges = combinations((1, 2, 3), 2)
        edge = next((e for b, e in enumerate(edges) if mask >> b & 1), None)
        triples.append([0, *edge] if edge else [1, 2, 3])

    mixed = [d * (5 - d) for d in range(6)]
    histogram = _triangle_histogram()
    return {
        "graphs": graphs,
        "flip": {"edge": [0, 2], "triangle": [0, 1, 2]},
        "first_fit": _first_fit(),
        "pigeonhole": {"neighbours": 3, "triangles": triples},
        "goodman": {"mixed_pairs": mixed, "minimum": comb(6, 3) - 6 * max(mixed) // 2},
        "k6_histogram": histogram,
        "parity": {"degree_caps": [3, 5], "candidate_red_degrees": [3],
                   "degree_sum": 9 * 3, "recursive_bound": 6 + 4},
        "ramsey": {"r33": 6, "r34": 9, "r44": 18},
    }


def _need(ok, message):
    if not ok:
        raise ValueError(message)


def _verify_graphs(graphs, flip):
    # Reconstruct undirected edge sets independently of the cyclic row builder.
    rules = {
        "cycle": (5, lambda d: d in (1, 4)),
        "minimum": (6, lambda d: d in (1, 5)),
        "circulant": (8, lambda d: d in (1, 4, 7)),
        "paley": (17, lambda d: pow(d, 8, 17) == 1),
    }
    _need(set(graphs) == set(rules) | {"flip"}, "missing or extra graph")
    _need(flip == {"edge": [0, 2], "triangle": [0, 1, 2]}, "edge flip claim")
    reds = {}
    for name, (n, test) in rules.items():
        reds[name] = {e for e in combinations(range(n), 2) if test(e[1] - e[0])}
    reds["flip"] = reds["cycle"] ^ {tuple(flip["edge"])}
    for name, red in reds.items():
        n = 5 if name == "flip" else rules[name][0]
        rows = [0] * n
        for i, j in red:
            rows[i] |= 1 << j
            rows[j] |= 1 << i
        blue = set(combinations(range(n), 2)) - red
        counts = []
        for size in (3, 4):
            for colour in (red, blue):
                counts.append(sum(colour.issuperset(combinations(t, 2))
                                  for t in combinations(range(n), size)))
        _need(graphs[name] == {"rows": rows, "counts": counts}, name + " graph")
    _need(graphs["cycle"]["counts"][:2] == [0, 0], "cycle triangle")
    r3, _, _, b4 = graphs["circulant"]["counts"]
    _need(r3 == b4 == 0, "circulant obstruction")
    _need(graphs["paley"]["counts"][2:] == [0, 0], "Paley four-clique")
    _need(graphs["flip"]["counts"][:2] == [1, 0] and
          reds["flip"].issuperset(combinations(flip["triangle"], 2)), "flip triangle")


def _verify_first_fit(trace):
    triangles = [set(combinations(t, 2)) for t in combinations(range(5), 3)]
    red, blue = set(), set()
    for edge in combinations(range(5), 2):
        if not any(t <= red | {edge} for t in triangles):
            red.add(edge)
        elif not any(t <= blue | {edge} for t in triangles):
            blue.add(edge)
        else:
            expected = {"red": [list(e) for e in sorted(red)],
                        "blue": [list(e) for e in sorted(blue)],
                        "blocked": list(edge)}
            _need(edge == (2, 3) and trace == expected, "first-fit failure")
            return
    raise ValueError("no blocked edge")


def _verify_pigeonhole(proof):
    size = min(max(d, 5 - d) for d in range(6))
    _need(proof.keys() == {"neighbours", "triangles"} and
          proof["neighbours"] == size == 3, "pigeonhole size")
    # Every labelling of the three inner edges occurs in this local table.
    inner = [(1, 2), (1, 3), (2, 3)]
    triples = proof["triangles"]
    _need(len(triples) == 1 << len(inner), "missing pigeonhole case")
    for mask, triangle in enumerate(triples):
        _need(tuple(triangle) in combinations(range(4), 3), "invalid triple")
        red = {(0, 1), (0, 2), (0, 3)}
        red.update(e for i, e in enumerate(inner) if mask & (1 << i))
        _need(len({e in red for e in combinations(triangle, 2)}) == 1,
              "pigeonhole triangle is mixed")


@cache
def _degree_histogram():
    # An independent enumeration via the degrees, cached for mutation checks.
    incident = [0] * 6
    for b, (i, j) in enumerate(combinations(range(6), 2)):
        incident[i] |= 1 << b
        incident[j] |= 1 << b
    bins = [0] * 21
    for mask in range(1 << 15):
        degrees = [(mask & star).bit_count() for star in incident]
        mixed = sum(d * (5 - d) for d in degrees)
        _need(mixed % 2 == 0, "odd mixed incidence count")
        bins[20 - mixed // 2] += 1
    return tuple(bins)


def _verify_goodman(proof, histogram, witness):
    # A mixed triangle contributes two vertices with differently coloured
    # incident edges. Monochromatic triangles contribute none.
    for bits in range(8):
        a, b, c = (bits >> j & 1 for j in range(3))
        changes = (a != b) + (b != c) + (c != a)
        _need(changes == (0 if a == b == c else 2), "mixed triangle incidence")
    mixed = [sum((i < d) != (j < d) for i, j in combinations(range(5), 2))
             for d in range(6)]
    lower = 20 - 6 * max(mixed) // 2
    _need(proof == {"mixed_pairs": mixed, "minimum": lower}, "Goodman bound")
    _need(lower == 2 == sum(witness["counts"][:2]), "sharpness")
    _need(tuple(histogram) == _degree_histogram() and sum(histogram) == 1 << 15
          and not any(histogram[:lower]) and histogram[lower] > 0, "K6 histogram")


def _verify_parity(proof, r33):
    # Four red neighbours give a red edge (closing a red triangle) or
    # four mutually blue vertices. Three all-blue neighbours can avoid both.
    r24 = min(n for n in range(5) if comb(n, 4) > 0)
    # A monochromatic triangle on six blue neighbours is either already red
    # or extends to a blue K4 with the centre, by the checked K6 result.
    caps = [r24 - 1, r33 - 1]
    degrees = [d for d in range(9) if d <= caps[0] and 8 - d <= caps[1]]
    _need(degrees == [3], "forced red degree")
    total = 9 * degrees[0]
    _need(proof == {"degree_caps": caps, "candidate_red_degrees": degrees,
                    "degree_sum": total, "recursive_bound": r24 + r33}, "degree data")
    _need(total % 2 == 1, "no contradiction to the handshake lemma")


def _verify_bounds(bounds, graphs):
    # At a vertex of K18, one colour reaches at least nine neighbours.
    # R(3,4), after swapping colours if needed, gives a triangle to extend
    # in that colour or a complete four in the opposite colour.
    lower = {key: len(graphs[name]["rows"]) + 1 for key, name in
             (("r33", "cycle"), ("r34", "circulant"), ("r44", "paley"))}
    _need(bounds == lower, "Ramsey lower bounds")
    _need(bounds["r33"] == 6 and bounds["r34"] == 9, "Ramsey upper bounds")
    _need(min(max(d, 17 - d) for d in range(18)) >= bounds["r34"]
          and bounds["r44"] == 18, "four-clique extension")


def verify(data):
    try:
        _need(set(data) == {"graphs", "flip", "first_fit", "pigeonhole", "goodman",
                            "k6_histogram", "parity", "ramsey"}, "Ramsey fields")
        graphs = data["graphs"]
        _verify_graphs(graphs, data["flip"])
        _verify_first_fit(data["first_fit"])
        _verify_pigeonhole(data["pigeonhole"])
        _verify_goodman(data["goodman"], data["k6_histogram"], graphs["minimum"])
        r33 = len(graphs["cycle"]["rows"]) + 1
        _verify_parity(data["parity"], r33)
        _verify_bounds(data["ramsey"], graphs)
    except (KeyError, IndexError, TypeError, AttributeError) as error:
        raise ValueError("malformed Ramsey certificate") from error


def mutations(data):
    for label, path, replacement in [
        ("missing cycle edge", ("graphs", "cycle", "rows", 0), 16),
        ("false sharpness", ("graphs", "minimum", "counts", 1), 1),
        ("missing diameter", ("graphs", "circulant", "rows", 0), 130),
        ("Paley loop", ("graphs", "paley", "rows", 0), data["graphs"]["paley"]["rows"][0] | 1),
        ("false blue K4", ("graphs", "paley", "counts", 3), 1),
        ("wrong changed edge", ("flip", "edge"), [0, 1]),
        ("false new triangle", ("flip", "triangle"), [0, 2, 3]),
        ("wrong first-fit obstruction", ("first_fit", "blocked"), [3, 4]),
        ("mixed local triangle", ("pigeonhole", "triangles", 0), [0, 1, 2]),
        ("undercounted mixed pairs", ("goodman", "mixed_pairs", 2), 5),
        ("weakened bound", ("goodman", "minimum"), 1),
        ("forged parity", ("parity", "degree_sum"), 26),
        ("loose blue degree cap", ("parity", "degree_caps", 1), 6),
        ("overstated Paley bound", ("ramsey", "r44"), 19),
    ]:
        changed = deepcopy(data)
        target = changed
        for key in path[:-1]:
            target = target[key]
        target[path[-1]] = replacement
        yield label, changed
    changed = deepcopy(data)
    changed["k6_histogram"][2] -= 1
    changed["k6_histogram"][3] += 1
    yield "shift histogram mass", changed
