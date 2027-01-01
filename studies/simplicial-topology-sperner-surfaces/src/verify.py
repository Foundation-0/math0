"""Exact verifier for the simplicial topology package.

Integers only, standard library only. The program

1. checks every stored certificate with a checker written separately from the
   Lean one and compares the verdicts,
2. replays every random corruption and compares verdict and fault code with the
   numbers that the Lean kernel confirmed,
3. recomputes the theorems on small cases from the definitions: boundary maps,
   integer homology by Smith normal form, exhaustive Sperner colourings,
   discrete fixed points, and planarity bounds.

The exit status is 0 when everything agrees and 1 otherwise.
"""

import hashlib
import itertools
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
KINDS = [
    "chain_d2_zero",
    "euler_poincare_f2",
    "sperner_2d_parity",
    "surface_orientable_witness",
    "surface_nonorientable_torsion",
    "planar_obstruction_k5_k33",
]
FAULTS = [
    "accepted", "unknownKind", "rowCount", "rowShape", "negativeEntry", "vertexRepeated",
    "edgeOrder", "edgeRepeated", "edgeVertexMissing", "triangleOrder", "triangleRepeated",
    "triangleEdgeMissing", "tetOrder", "tetRepeated", "tetTriangleMissing", "lengthMismatch",
    "boundaryThreeWrong", "boundaryTwoWrong", "witnessRow", "chainIndex", "witnessCount",
    "rankOneWrong", "rankTwoWrong", "rankThreeWrong", "eulerWrong", "bettiWrong", "tetsPresent",
    "cornerWrong", "sideEdgeWrong", "innerEdgeWrong", "colourRange", "spernerCondition",
    "rainbowCountWrong", "edgeDegree", "notConnected", "ringBroken", "signWrong",
    "orientationWrong", "walkWrong", "halfWrong", "subgraphVertex", "subgraphEdge", "girthWrong",
    "triangleFound", "boundHolds",
]
CODE = {name: number for number, name in enumerate(FAULTS)}


class Refused(Exception):
    """Raised with the name of the first fault."""


def need(condition, fault):
    if not condition:
        raise Refused(fault)


# ---------------------------------------------------------------- simplices


def boundary(simplex):
    """Faces of an increasing tuple with their alternating signs."""
    return [
        (simplex[:k] + simplex[k + 1:], -1 if k % 2 else 1)
        for k in range(len(simplex))
    ]


def faces(simplex):
    return [face for face, _ in boundary(simplex)]


def edge(a, b):
    return (a, b) if a < b else (b, a)


def chain_boundary(cells, coefficients):
    """Boundary of an integer chain, as a dictionary."""
    out = {}
    for cell, c in zip(cells, coefficients):
        if c:
            for face, sign in boundary(cell):
                out[face] = out.get(face, 0) + c * sign
    return out


def degrees(cells):
    """How many of the cells contain each face."""
    out = {}
    for cell in cells:
        for face in faces(cell):
            out[face] = out.get(face, 0) + 1
    return out


# ------------------------------------------------------------------ checker


def split(row, size):
    return [tuple(row[k:k + size]) for k in range(0, len(row), size)]


def check_cells(cells, below, order, repeated, missing):
    need(all(list(c) == sorted(set(c)) for c in cells), order)
    need(len(set(cells)) == len(cells), repeated)
    known = set(below)
    need(all(f in known for c in cells for f in faces(c)), missing)


def check_graph(verts, edges):
    need(len(set(verts)) == len(verts), "vertexRepeated")
    points = [(v,) for v in verts]
    check_cells(edges, points, "edgeOrder", "edgeRepeated", "edgeVertexMissing")


def read_complex(rows):
    v, e, t, q = rows
    need(len(e) % 2 == 0 and len(t) % 3 == 0 and len(q) % 4 == 0, "rowShape")
    need(min(v + e + t + q, default=0) >= 0, "negativeEntry")
    edges, tris, tets = split(e, 2), split(t, 3), split(q, 4)
    check_graph(v, edges)
    check_cells(tris, edges, "triangleOrder", "triangleRepeated", "triangleEdgeMissing")
    check_cells(tets, tris, "tetOrder", "tetRepeated", "tetTriangleMissing")
    return v, edges, tris, tets


def check_chain(rows):
    need(len(rows) == 8, "rowCount")
    _, edges, tris, tets = read_complex(rows[:4])
    c3, b2, c2, b1 = rows[4:]
    lengths = [len(c3), len(b2), len(c2), len(b1)]
    need(lengths == [len(tets), len(tris), len(tris), len(edges)], "lengthMismatch")
    d3 = chain_boundary(tets, c3)
    need([d3.get(t, 0) for t in tris] == b2, "boundaryThreeWrong")
    d2 = chain_boundary(tris, c2)
    need([d2.get(e, 0) for e in edges] == b1, "boundaryTwoWrong")


def pick(cells, indices):
    need(all(0 <= i < len(cells) for i in indices), "chainIndex")
    return [cells[i] for i in indices]


def odd_support(items):
    out = set()
    for item in items:
        out ^= {item}
    return out


def echelon(rows):
    """Each support contains its pivot and no earlier pivot."""
    earlier = set()
    for support, pivot in rows:
        if pivot not in support or earlier & support:
            return False
        earlier.add(pivot)
    return True


def check_rank(cells, below, image_kind, cycle_kind, rows, fault):
    images, cycles = [], []
    for row in rows:
        if row[0] == image_kind:
            pivot = pick(below, row[1:2])[0]
            chain = pick(cells, row[2:])
            images.append((odd_support(f for c in chain for f in faces(c)), pivot))
    for row in rows:
        if row[0] == cycle_kind:
            pivot = pick(cells, row[1:2])[0]
            cycles.append((pick(cells, row[2:]), pivot))
    need(len(images) + len(cycles) == len(cells), "witnessCount")
    closed = all(not odd_support(f for c in chain for f in faces(c)) for chain, _ in cycles)
    need(echelon(images) and echelon([(odd_support(c), p) for c, p in cycles]) and closed, fault)
    return len(images)


def check_euler(rows):
    need(len(rows) >= 5, "rowCount")
    verts, edges, tris, tets = read_complex(rows[:4])
    claim, witness = rows[4], rows[5:]
    need(len(claim) == 5, "lengthMismatch")
    need(all(len(w) >= 2 and 1 <= w[0] <= 6 for w in witness), "witnessRow")
    points = [(v,) for v in verts]
    r1 = check_rank(edges, points, 1, 4, witness, "rankOneWrong")
    r2 = check_rank(tris, edges, 2, 5, witness, "rankTwoWrong")
    r3 = check_rank(tets, tris, 3, 6, witness, "rankThreeWrong")
    f0, f1, f2, f3 = len(verts), len(edges), len(tris), len(tets)
    need(claim[0] == f0 - f1 + f2 - f3, "eulerWrong")
    need(claim[1:] == [f0 - r1, f1 - r1 - r2, f2 - r2 - r3, f3 - r3], "bettiWrong")


def path_edges(path):
    return [edge(a, b) for a, b in zip(path, path[1:])]


def check_sperner(rows):
    need(len(rows) == 9, "rowCount")
    verts, edges, tris, tets = read_complex(rows[:4])
    s01, s12, s02, colours, count = rows[4:]
    need(not tets, "tetsPresent")
    need(len(colours) == len(verts) and len(count) == 1, "lengthMismatch")
    need(min(s01 + s12 + s02, default=0) >= 0, "negativeEntry")
    need(s01 and s12 and s02, "cornerWrong")
    need(s01[0] == s02[0] and s01[-1] == s12[0] and s12[-1] == s02[-1], "cornerWrong")
    rim = path_edges(s01) + path_edges(s12) + path_edges(s02)
    degree = degrees(tris)
    known = set(edges)
    need(len(set(rim)) == len(rim), "sideEdgeWrong")
    need(all(e in known and degree.get(e, 0) == 1 for e in rim), "sideEdgeWrong")
    on_rim = set(rim)
    need(all(e in on_rim or degree.get(e, 0) == 2 for e in edges), "innerEdgeWrong")
    need(all(0 <= c <= 2 for c in colours), "colourRange")
    colour = dict(zip(verts, colours))
    # a vertex that is not listed gets colour 0, as in the Lean checker
    ok = all(colour.get(v, 0) != 2 for v in s01)
    ok = ok and all(colour.get(v, 0) != 0 for v in s12)
    ok = ok and all(colour.get(v, 0) != 1 for v in s02)
    need(ok, "spernerCondition")
    rainbow = sum(1 for t in tris if len({colour[v] for v in t}) == 3)
    need(count == [rainbow], "rainbowCountWrong")


def spread(start, others, joined):
    """Everything in `others` that can be reached from `start`."""
    reached, rest = [start], list(others)
    for current in reached:
        near = [x for x in rest if joined(current, x)]
        rest = [x for x in rest if x not in near]
        reached.extend(near)
    return not rest


def check_surface(verts, edges, tris, tets):
    need(not tets, "tetsPresent")
    degree = degrees(tris)
    need(all(degree.get(e, 0) == 2 for e in edges), "edgeDegree")
    used = {v for t in tris for v in t}
    connected = tris and spread(tris[0], tris[1:], lambda s, t: len(set(s) & set(t)) >= 2)
    need(connected and used >= set(verts), "notConnected")
    for v in verts:
        star = [t for t in tris if v in t]
        ring = spread(star[0], star[1:], lambda s, t: len(set(s) & set(t)) >= 2)
        need(ring, "ringBroken")


def check_orientable(rows):
    need(len(rows) == 5, "rowCount")
    verts, edges, tris, tets = read_complex(rows[:4])
    signs = rows[4]
    check_surface(verts, edges, tris, tets)
    need(len(signs) == len(tris), "lengthMismatch")
    need(all(s in (1, -1) for s in signs), "signWrong")
    need(not any(chain_boundary(tris, signs).values()), "orientationWrong")


def step_sign(s, t):
    """Factor by which an integer cycle changes from `s` to a neighbour `t`."""
    if s == t:
        return 0
    there = dict(boundary(t))
    for face, sign in boundary(s):
        if face in there:
            return -sign * there[face]
    return 0


def walk_sign(walk):
    out = 1
    for s, t in zip(walk, walk[1:]):
        out *= step_sign(s, t)
    return out


def check_nonorientable(rows):
    need(len(rows) == 6, "rowCount")
    verts, edges, tris, tets = read_complex(rows[:4])
    walk, half = rows[4:]
    check_surface(verts, edges, tris, tets)
    need(len(half) == len(edges), "lengthMismatch")
    steps = pick(tris, walk)
    need(steps and steps[0] == steps[-1] and walk_sign(steps) == -1, "walkWrong")
    total = chain_boundary(tris, [1] * len(tris))
    need([total.get(e, 0) for e in edges] == [2 * c for c in half], "halfWrong")


def has_triangle(edges):
    known = set(edges)
    return any((a, c) in known for a, b in edges for b2, c in edges if b == b2)


def check_planar(rows):
    need(len(rows) == 5, "rowCount")
    v, e, sub_v, sub_e, girth = rows
    need(len(e) % 2 == 0 and len(sub_e) % 2 == 0, "rowShape")
    need(min(v + e + sub_v + sub_e, default=0) >= 0, "negativeEntry")
    edges, sub_edges = split(e, 2), split(sub_e, 2)
    check_graph(v, edges)
    check_graph(sub_v, sub_edges)
    need(set(sub_v) <= set(v), "subgraphVertex")
    need(set(sub_edges) <= set(edges), "subgraphEdge")
    need(girth in ([3], [4]), "girthWrong")
    need(girth == [3] or not has_triangle(sub_edges), "triangleFound")
    bound = 3 * len(sub_v) - 6 if girth == [3] else 2 * len(sub_v) - 4
    need(len(sub_v) >= 3 and len(sub_edges) > bound, "boundHolds")


CHECKERS = [check_chain, check_euler, check_sperner, check_orientable, check_nonorientable,
            check_planar]


def verdict(kind, rows):
    """0 for acceptance, the fault code otherwise."""
    if not 0 <= kind < len(CHECKERS):
        return CODE["unknownKind"]
    try:
        CHECKERS[kind](rows)
    except Refused as fault:
        return CODE[fault.args[0]]
    return 0


# --------------------------------------------------------------- mutations


def apply_edit(edit, kind, rows):
    """One edit; positions outside the certificate leave it unchanged."""
    name, args = edit[0], edit[1:]
    rows = [list(row) for row in rows]
    if name == "setKind":
        return args[0], rows
    r = args[0]
    if r >= len(rows):
        return kind, rows
    if name == "setEntry":
        if args[1] < len(rows[r]):
            rows[r][args[1]] = args[2]
    elif name == "dropEntry":
        if args[1] < len(rows[r]):
            del rows[r][args[1]]
    elif name == "addEntry":
        rows[r].append(args[1])
    elif name == "swapEntries":
        i, j = args[1], args[2]
        if i < len(rows[r]) and j < len(rows[r]):
            rows[r][i], rows[r][j] = rows[r][j], rows[r][i]
    elif name == "dropRow":
        del rows[r]
    elif name == "doubleRow":
        rows.insert(r, list(rows[r]))
    else:
        raise ValueError("unknown edit " + name)
    return kind, rows


def mutate(kind, rows, edits):
    for edit in edits:
        kind, rows = apply_edit(edit, kind, rows)
    return kind, rows


# ------------------------------------------------- integer homology, by hand


def smith_diagonal(matrix):
    """Nonzero invariant factors of an integer matrix, by integer row and column steps."""
    m = [list(row) for row in matrix]
    diagonal = []
    while True:
        entries = [(abs(x), i, j) for i, row in enumerate(m) for j, x in enumerate(row) if x]
        if not entries:
            break
        _, i, j = min(entries)
        pivot = m[i][j]
        clean = True
        for k, row in enumerate(m):
            if k != i and row[j]:
                factor = row[j] // pivot
                m[k] = [x - factor * y for x, y in zip(row, m[i])]
                clean = clean and m[k][j] == 0
        for col in range(len(m[i])):
            if col != j and m[i][col]:
                factor = m[i][col] // pivot
                for row in m:
                    row[col] -= factor * row[j]
                clean = clean and m[i][col] == 0
        if not clean:
            continue
        spoiled = [k for k, row in enumerate(m) if k != i and any(x % pivot for x in row)]
        if spoiled:
            m[i] = [x + y for x, y in zip(m[i], m[spoiled[0]])]
            continue
        diagonal.append(abs(pivot))
        m = [[x for col, x in enumerate(row) if col != j] for k, row in enumerate(m) if k != i]
    return diagonal


def boundary_matrix(cells, below):
    place = {f: i for i, f in enumerate(below)}
    out = [[0] * len(cells) for _ in below]
    for col, cell in enumerate(cells):
        for face, sign in boundary(cell):
            out[place[face]][col] = sign
    return out


def homology(verts, edges, tris, tets):
    """Betti numbers over Q and modulo 2, and the torsion coefficients of H_1 and H_2."""
    levels = [[(v,) for v in verts], edges, tris, tets, []]
    factors = [[]]
    for k in range(1, 4):
        factors.append(smith_diagonal(boundary_matrix(levels[k], levels[k - 1])))
    factors.append([])
    rational = [len(levels[k]) - len(factors[k]) - len(factors[k + 1]) for k in range(4)]
    odd = [[d for d in fs if d % 2] for fs in factors]
    binary = [len(levels[k]) - len(odd[k]) - len(odd[k + 1]) for k in range(4)]
    torsion = [[d for d in fs if d > 1] for fs in factors]
    return rational, binary, torsion[2], torsion[3]


# ----------------------------------------------------------- report sections


class Report:
    def __init__(self):
        self.failures = 0

    def line(self, ok, text):
        if not ok:
            self.failures += 1
        print(("ok    " if ok else "FAIL  ") + text)


def load(name):
    return json.loads((ROOT / "data" / name).read_text(encoding="utf-8"))


def section_certificates(report, stored):
    print("== stored certificates ==")
    bad = []
    accepted = [0] * len(KINDS)
    refused = 0
    for cert in stored:
        got = verdict(cert["tag"], cert["rows"])
        if got != cert["code"] or FAULTS[got] != cert["verdict"]:
            bad.append(cert["name"])
        elif got == 0:
            accepted[cert["tag"]] += 1
        else:
            refused += 1
    report.line(not bad, f"{len(stored)} certificates, verdicts as stored, mismatches: {bad}")
    for kind, number in zip(KINDS, accepted):
        report.line(number > 0, f"{kind}: {number} accepted")
    report.line(refused > 0, f"{refused} refused on purpose")
    seen = {c["code"] for c in stored}
    report.line(seen == set(range(len(FAULTS))), f"verdict numbers seen: {len(seen)} of {len(FAULTS)}")


def section_mutants(report, stored, parity):
    print("== random corruptions ==")
    mutants = parity["mutants"]
    differing, unchanged = [], 0
    histogram = {}
    kernel = [0] * len(KINDS)
    for position, mutant in enumerate(mutants):
        base = stored[mutant["base"]]
        kind, rows = mutate(base["tag"], base["rows"], mutant["edits"])
        got = verdict(kind, rows)
        if (kind, rows) == (base["tag"], base["rows"]):
            unchanged += 1
        if got != mutant["python"] or got != mutant["lean"]:
            differing.append(position)
        histogram[got] = histogram.get(got, 0) + 1
        kernel[base["tag"]] += 1
    report.line(len(mutants) >= 1000, f"{len(mutants)} corruptions of accepted certificates")
    report.line(unchanged == 0, f"{unchanged} corruptions leave the certificate as it was")
    report.line(not differing, f"verdict and fault code equal to Lean in all, differing: {differing}")
    print("      per kind: " + ", ".join(f"{k} {n}" for k, n in zip(KINDS, kernel)))
    print("      still accepted: " + str(histogram.get(0, 0)))
    for number in sorted(histogram):
        print(f"      {number:2d} {FAULTS[number]}: {histogram[number]}")
    report.line(len(histogram) >= 30, f"{len(histogram)} different verdicts occur")


def section_receipt(report, stored, parity):
    print("== verdicts printed by Lean ==")
    text = (ROOT / "data" / "lean_verdicts.txt").read_text(encoding="utf-8")
    numbers = [int(word) for word in text.replace("[", " ").replace("]", " ").replace(",", " ").split()]
    want = [c["code"] for k in range(3) for c in stored[k::3]] + [m["python"] for m in parity["mutants"]]
    report.line(numbers == want, f"{len(numbers)} verdicts in the printed list, equal to this program")


def section_axioms(report):
    print("== axiom receipt ==")
    text = (ROOT / "data" / "lean_axioms_receipt.txt").read_text(encoding="utf-8")
    joined = " ".join(text.split())
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    count, foreign = 0, set()
    for part in joined.split("'SimplicialTopology.")[1:]:
        count += 1
        if "depends on axioms: [" in part:
            inside = part.split("depends on axioms: [")[1].split("]")[0]
            foreign |= {word.strip() for word in inside.split(",")} - allowed
        elif "does not depend on any axioms" not in part:
            foreign.add("unreadable entry")
    report.line(count > 0 and not foreign, f"{count} theorems listed, other axioms: {sorted(foreign)}")


def section_surfaces(report, stored):
    print("== homology by Smith normal form ==")
    want = {
        "sphere4": ([1, 0, 1, 0], [1, 0, 1, 0], []),
        "sphere6": ([1, 0, 1, 0], [1, 0, 1, 0], []),
        "torus7": ([1, 2, 1, 0], [1, 2, 1, 0], []),
        "proj6": ([1, 0, 0, 0], [1, 1, 1, 0], [2]),
        "klein8": ([1, 1, 0, 0], [1, 2, 1, 0], [2]),
    }
    for cert in stored:
        if cert["code"] or cert["tag"] not in (3, 4):
            continue
        verts, edges, tris, tets = read_complex(cert["rows"][:4])
        rational, binary, torsion1, torsion2 = homology(verts, edges, tris, tets)
        chi = len(verts) - len(edges) + len(tris)
        if cert["tag"] == 3:
            expected = ([1, 2 - chi, 1, 0], [1, 2 - chi, 1, 0], [], [])
        else:
            expected = ([1, 1 - chi, 0, 0], [1, 2 - chi, 1, 0], [2], [])
        ok = (rational, binary, torsion1, torsion2) == expected
        ok = ok and 3 * len(tris) == 2 * len(edges)
        if cert["name"] in want:
            ok = ok and (rational, binary, torsion1) == want[cert["name"]]
        report.line(ok, f"{cert['name']}: chi {chi}, Q {rational}, F2 {binary}, H1 torsion {torsion1}")


def section_euler(report, stored):
    print("== Euler-Poincare on the stored complexes ==")
    for cert in stored:
        if cert["code"] or cert["tag"] != 1:
            continue
        verts, edges, tris, tets = read_complex(cert["rows"][:4])
        rational, binary, torsion1, _ = homology(verts, edges, tris, tets)
        chi = len(verts) - len(edges) + len(tris) - len(tets)
        alternating = [b[0] - b[1] + b[2] - b[3] for b in (rational, binary)]
        ok = alternating == [chi, chi] and cert["rows"][4] == [chi] + binary
        report.line(ok, f"{cert['name']}: chi {chi}, Q {rational}, F2 {binary}, H1 torsion {torsion1}")


def grid(size):
    """Vertices (i, j) with i + j <= size and the size * size small triangles."""
    points = [(i, j) for i in range(size + 1) for j in range(size + 1 - i)]
    up = [((i, j), (i, j + 1), (i + 1, j)) for i in range(size) for j in range(size - i)]
    down = [
        ((i, j + 1), (i + 1, j), (i + 1, j + 1))
        for i in range(size - 1)
        for j in range(size - 1 - i)
    ]
    return points, up + down


def allowed_colours(point, size):
    i, j = point
    coordinates = (size - i - j, i, j)
    return [k for k in range(3) if coordinates[k] > 0]


def section_sperner(report):
    print("== Sperner colourings, all of them ==")
    for size in range(1, 5):
        points, tris = grid(size)
        choices = [allowed_colours(p, size) for p in points]
        total, even, fewest = 0, 0, size * size
        for colours in itertools.product(*choices):
            colour = dict(zip(points, colours))
            rainbow = sum(1 for t in tris if len({colour[p] for p in t}) == 3)
            total += 1
            even += 1 - rainbow % 2
            fewest = min(fewest, rainbow)
        report.line(even == 0 and fewest >= 1,
                    f"grid {size}: {total} colourings, even counts: {even}, fewest rainbow triangles: {fewest}")
    for size in range(1, 11):
        bad = 0
        for inner in itertools.product((0, 1), repeat=size - 1):
            walk = (0,) + inner + (1,)
            bad += 1 - sum(1 for a, b in zip(walk, walk[1:]) if a != b) % 2
        if bad:
            report.line(False, f"path of length {size}: {bad} even counts")
    report.line(True, "paths of length 1 to 10: number of colour changes is odd")


class Generator:
    """Small linear congruential generator, so that runs are repeatable."""

    def __init__(self, seed):
        self.state = seed

    def below(self, bound):
        self.state = (self.state * 6364136223846793005 + 1442695040888963407) % 2 ** 64
        return (self.state >> 33) % bound


def section_brouwer(report):
    print("== discrete Brouwer theorem on random maps ==")
    source = Generator(2024)
    for size in range(1, 7):
        points = [(size - i - j, i, j) for i in range(size + 1) for j in range(size + 1 - i)]
        tris = grid(size)[1]
        fixed, triangle = 0, 0
        for _ in range(200):
            image = {p: points[source.below(len(points))] for p in points}
            if any(image[p] == p for p in points):
                fixed += 1
                continue
            found = False
            for tri in tris:
                corners = [(size - i - j, i, j) for i, j in tri]
                lowered = [{k for k in range(3) if image[p][k] < p[k]} for p in corners]
                found = found or any(
                    all(k in lowered[place] for k, place in enumerate(order))
                    for order in itertools.permutations(range(3))
                )
            triangle += found
        report.line(fixed + triangle == 200,
                    f"size {size}: 200 maps, {fixed} with a fixed point, {triangle} settled by a triangle")


def spanning_check(verts, edges, tris):
    """Do the triangles span the cycle space modulo two?"""
    rank2 = len([d for d in smith_diagonal(boundary_matrix(tris, edges)) if d % 2])
    rank1 = len([d for d in smith_diagonal(boundary_matrix(edges, [(v,) for v in verts])) if d % 2])
    return rank2 == len(edges) - rank1


def section_planar(report, stored):
    print("== planar bounds ==")
    named = {c["name"]: c for c in stored if not c["code"]}
    for name in ("sphere4", "sphere6"):
        verts, edges, tris, _ = read_complex(named[name]["rows"][:4])
        ok = len(edges) == 3 * len(verts) - 6 and spanning_check(verts, edges, tris)
        report.line(ok, f"{name}: E = 3V - 6 = {len(edges)}, triangles span the cycle space")
    for name in ("torus7", "proj6", "klein8"):
        verts, edges, tris, _ = read_complex(named[name]["rows"][:4])
        ok = len(edges) > 3 * len(verts) - 6 and not spanning_check(verts, edges, tris)
        report.line(ok, f"{name}: E = {len(edges)} > 3V - 6 = {3 * len(verts) - 6}")
    complete = [(a, b) for a in range(5) for b in range(a + 1, 5)]
    bipartite = [(a, b) for a in range(3) for b in range(3, 6)]
    report.line(len(complete) == 10 > 3 * 5 - 6, "K5: 10 edges, bound 9")
    ok = len(bipartite) == 9 > 2 * 6 - 4 and not has_triangle(bipartite)
    report.line(ok, "K33: 9 edges, no triangle, bound 8")


def main():
    report = Report()
    stored = load("certificates.json")["certificates"]
    parity = load("mutation_parity.json")
    section_certificates(report, stored)
    section_mutants(report, stored, parity)
    section_receipt(report, stored, parity)
    section_axioms(report)
    section_surfaces(report, stored)
    section_euler(report, stored)
    section_sperner(report)
    section_brouwer(report)
    section_planar(report, stored)
    blob = json.dumps([c["rows"] for c in stored], separators=(",", ":")).encode("ascii")
    print("certificate digest " + hashlib.sha256(blob).hexdigest())
    print("RESULT " + ("PASS" if report.failures == 0 else f"FAIL ({report.failures})"))
    return 0 if report.failures == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
