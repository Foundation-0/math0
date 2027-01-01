"""Builds the stored certificates, the random corruptions and the Lean data files.

Everything is deterministic. The verdicts written here come from the Python
checker in `verify.py`; the theorem `parity` in Lean confirms each of them in
the kernel.
"""

import itertools
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

import verify  # noqa: E402

SPHERE4 = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]
SPHERE6 = sorted(tuple(sorted((a, b, c))) for a in (0, 5) for b in (1, 4) for c in (2, 3))
TORUS7 = sorted(
    {tuple(sorted((i, (i + 1) % 7, (i + 3) % 7))) for i in range(7)}
    | {tuple(sorted((i, (i + 2) % 7, (i + 3) % 7))) for i in range(7)}
)
PROJ6 = [(0, 1, 2), (0, 1, 3), (0, 2, 4), (0, 3, 5), (0, 4, 5), (1, 2, 5), (1, 3, 4), (1, 4, 5),
         (2, 3, 4), (2, 3, 5)]
KLEIN8 = [(0, 1, 3), (0, 1, 5), (0, 2, 5), (0, 2, 6), (0, 3, 4), (0, 4, 7), (0, 6, 7), (1, 3, 7),
          (1, 4, 5), (1, 4, 7), (2, 3, 4), (2, 3, 5), (2, 4, 6), (3, 5, 6), (3, 6, 7), (4, 5, 6)]


def closure(cells, extra=()):
    """All faces of the given simplices, sorted by dimension."""
    levels = [set(), set(), set(), set()]
    for cell in list(cells) + list(extra):
        for size in range(1, len(cell) + 1):
            for face in itertools.combinations(sorted(cell), size):
                levels[size - 1].add(face)
    return [sorted(level) for level in levels]


def flat(cells):
    return [x for cell in cells for x in cell]


def rows_of(levels):
    return [flat(level) for level in levels]


# ------------------------------------------------------------ surface moves


def relabel(tris):
    names = {v: i for i, v in enumerate(sorted({v for t in tris for v in t}))}
    return sorted(tuple(sorted(names[v] for v in t)) for t in tris)


def stellar(tris, position):
    a, b, c = tris[position]
    w = 1 + max(v for t in tris for v in t)
    rest = [t for i, t in enumerate(tris) if i != position]
    return sorted(rest + [(a, b, w), (a, c, w), (b, c, w)])


def flip(tris, source):
    """One edge flip at a position chosen by the generator, if some flip is possible."""
    at = {}
    for t in tris:
        for e in verify.faces(t):
            at.setdefault(e, []).append(t)
    options = []
    for e, both in sorted(at.items()):
        if len(both) == 2:
            c = next(v for v in both[0] if v not in e)
            d = next(v for v in both[1] if v not in e)
            if verify.edge(c, d) not in at:
                options.append((e, both, c, d))
    if not options:
        return tris
    e, both, c, d = options[source.below(len(options))]
    new = [tuple(sorted((v, c, d))) for v in e]
    return sorted([t for t in tris if t not in both] + new)


def connected_sum(first, second):
    """Glue along the first triangle of each, after removing both."""
    shift = 1 + max(v for t in first for v in t)
    glue = dict(zip(second[0], first[0]))
    moved = [tuple(sorted(glue.get(v, v + shift) for v in t)) for t in second[1:]]
    return relabel(first[1:] + moved)


# --------------------------------------------------------------- witnesses


def rank_rows(cells, below, image_kind, cycle_kind):
    """Echelon form of the boundary map modulo two, with the chains that produce it."""
    place = {f: i for i, f in enumerate(below)}
    pivots, images, cycles = [], [], []
    for number, cell in enumerate(cells):
        vector = {place[f] for f in verify.faces(cell)}
        chain = {number}
        for pivot, support, used in pivots:
            if pivot in vector:
                vector ^= support
                chain ^= used
        if vector:
            pivot = min(vector)
            pivots.append((pivot, vector, chain))
            images.append([image_kind, pivot] + sorted(chain))
        else:
            cycles.append([cycle_kind, number] + sorted(chain))
    return images, cycles


def euler_certificate(levels):
    verts, edges, tris, tets = levels
    i1, c1 = rank_rows(edges, verts, 1, 4)
    i2, c2 = rank_rows(tris, edges, 2, 5)
    i3, c3 = rank_rows(tets, tris, 3, 6)
    f = [len(level) for level in levels]
    r1, r2, r3 = len(i1), len(i2), len(i3)
    claim = [f[0] - f[1] + f[2] - f[3], f[0] - r1, f[1] - r1 - r2, f[2] - r2 - r3, f[3] - r3]
    return rows_of(levels) + [claim] + i1 + c1 + i2 + c2 + i3 + c3


def chain_certificate(levels, source):
    verts, edges, tris, tets = levels
    c3 = [source.below(9) - 4 for _ in tets]
    c2 = [source.below(9) - 4 for _ in tris]
    d3 = verify.chain_boundary(tets, c3)
    d2 = verify.chain_boundary(tris, c2)
    return rows_of(levels) + [c3, [d3.get(t, 0) for t in tris], c2, [d2.get(e, 0) for e in edges]]


def neighbours(tris):
    out = {t: [] for t in tris}
    for s, t in itertools.combinations(tris, 2):
        if len(set(s) & set(t)) == 2:
            out[s].append(t)
            out[t].append(s)
    return out


def orientation(tris):
    """Signs of an orientation, or None."""
    near = neighbours(tris)
    sign = {tris[0]: 1}
    queue = [tris[0]]
    for s in queue:
        for t in near[s]:
            value = sign[s] * verify.step_sign(s, t)
            if t not in sign:
                sign[t] = value
                queue.append(t)
            elif sign[t] != value:
                return None
    return [sign[t] for t in tris]


def reversing_walk(tris):
    """A shortest closed walk of triangles from the first one that reverses orientation."""
    near = neighbours(tris)
    start = (tris[0], 1)
    parent = {start: None}
    queue = [start]
    for state in queue:
        for t in near[state[0]]:
            new = (t, state[1] * verify.step_sign(state[0], t))
            if new not in parent:
                parent[new] = state
                queue.append(new)
    walk, state = [], (tris[0], -1)
    while state is not None:
        walk.append(tris.index(state[0]))
        state = parent[state]
    return walk


def nonorientable_certificate(tris):
    levels = closure(tris)
    total = verify.chain_boundary(tris, [1] * len(tris))
    half = [total.get(e, 0) // 2 for e in levels[1]]
    return rows_of(levels) + [reversing_walk(tris), half]


# ----------------------------------------------------------- Sperner regions


def grid_region(size):
    """Grid triangles with vertex numbers, and the three sides."""
    points, tris = verify.grid(size)
    number = {p: p[0] * (size + 1) + p[1] for p in points}
    cells = sorted(tuple(number[p] for p in t) for t in tris)
    s01 = [number[(k, 0)] for k in range(size + 1)]
    s12 = [number[(size - k, k)] for k in range(size + 1)]
    s02 = [number[(0, k)] for k in range(size + 1)]
    return cells, s01, s12, s02


def sperner_certificate(tris, sides, source):
    levels = closure(tris)
    verts = [v for v, in levels[0]]
    s01, s12, s02 = sides
    colours = []
    for v in verts:
        options = [0, 1, 2]
        for side, missing in ((s01, 2), (s12, 0), (s02, 1)):
            if v in side:
                options = [c for c in options if c != missing]
        colours.append(options[source.below(len(options))])
    colour = dict(zip(verts, colours))
    count = sum(1 for t in tris if len({colour[v] for v in t}) == 3)
    return rows_of(levels) + [s01, s12, s02, colours, [count]]


# ------------------------------------------------------------- certificates


def complete(names):
    return sorted(itertools.combinations(names, 2))


def bipartite(left, right):
    return sorted(verify.edge(a, b) for a in left for b in right)


def build():
    source = verify.Generator(20261228)
    certs = []

    def add(name, tag, rows):
        code = verify.verdict(tag, rows)
        if code:
            raise ValueError(f"{name} is refused with {verify.FAULTS[code]}")
        certs.append({"name": name, "tag": tag, "rows": rows})

    solid = [(0, 1, 2, 3)]
    simplex4 = list(itertools.combinations(range(5), 4))
    two_solids = [(0, 1, 2, 3), (1, 2, 3, 4)]
    shifted = [tuple(v + 4 for v in t) for t in SPHERE4]
    annulus = [(0, 1, 3), (1, 3, 4), (1, 2, 4), (2, 4, 5), (0, 2, 5), (0, 3, 5)]
    moebius = [(0, 1, 2), (1, 2, 3), (2, 3, 4), (0, 3, 4), (0, 1, 4)]
    genus2 = connected_sum(TORUS7, TORUS7)
    three_caps = connected_sum(KLEIN8, PROJ6)
    dunce = [(0, 1, 3), (1, 2, 3), (0, 2, 3)]

    spaces = [
        ("sphere4", closure(SPHERE4)), ("sphere6", closure(SPHERE6)), ("torus7", closure(TORUS7)),
        ("proj6", closure(PROJ6)), ("klein8", closure(KLEIN8)), ("solid_tetrahedron", closure(solid)),
        ("three_sphere", closure(simplex4)), ("two_solids", closure(two_solids)),
        ("two_spheres", closure(SPHERE4 + shifted)), ("annulus", closure(annulus)),
        ("moebius_band", closure(moebius)), ("cone", closure(dunce)),
        ("complete_graph_5", closure(complete(range(5)))),
        ("bipartite_3_3", closure(bipartite(range(3), range(3, 6)))),
        ("circle_and_point", closure([(0, 1), (1, 2), (0, 2)], [(3,)])),
        ("three_points", closure([(0,), (1,), (2,)])),
        ("sphere_with_ball", closure(solid, [(0, 1, 4), (0, 3, 4), (1, 3, 4)])),
    ]
    for number in range(6):
        cells = [t for t in itertools.combinations(range(6), 4) if source.below(5) == 0]
        cells += [t for t in itertools.combinations(range(6), 3) if source.below(3) == 0]
        cells += [t for t in itertools.combinations(range(6), 2) if source.below(3) == 0]
        spaces.append((f"random_{number}", closure(cells, [(0,)])))

    for name, levels in spaces:
        add(name + "_betti", 1, euler_certificate(levels))
    for name, levels in spaces:
        if levels[2]:
            add(name + "_chain", 0, chain_certificate(levels, source))

    for size in range(1, 5):
        cells, s01, s12, s02 = grid_region(size)
        for number in range(3):
            add(f"grid{size}_colouring{number}", 2,
                sperner_certificate(cells, (s01, s12, s02), source))
    for number in range(4):
        cells, s01, s12, s02 = grid_region(3)
        cells = stellar(cells, source.below(len(cells)))
        for _ in range(4):
            cells = flip(cells, source)
        add(f"flipped_region{number}", 2, sperner_certificate(cells, (s01, s12, s02), source))

    oriented = [("sphere4", SPHERE4), ("sphere6", SPHERE6), ("torus7", TORUS7), ("genus2", genus2)]
    unoriented = [("proj6", PROJ6), ("klein8", KLEIN8), ("three_crosscaps", three_caps)]
    for family, bases in ((oriented, 3), (unoriented, 3)):
        for name, tris in family[:bases]:
            for number in range(3):
                cells = stellar(tris, source.below(len(tris)))
                for _ in range(3):
                    cells = flip(cells, source)
                family.append((f"{name}_moved{number}", cells))
    for name, tris in oriented:
        add(name, 3, rows_of(closure(tris)) + [orientation(tris)])
    for name, tris in unoriented:
        add(name, 4, nonorientable_certificate(tris))

    k5, k33 = complete(range(5)), bipartite(range(3), range(3, 6))
    host = sorted(set(k5) | {(4, 5), (5, 6), (0, 6)})
    host33 = sorted(set(k33) | {(0, 1), (3, 4), (5, 6)})
    k44 = bipartite(range(4), range(4, 8))
    graphs = [
        ("k5", range(5), k5, range(5), k5, 3),
        ("k33", range(6), k33, range(6), k33, 4),
        ("k6_edges", range(6), complete(range(6)), range(6), complete(range(6)), 3),
        ("k7_torus", range(7), complete(range(7)), range(7), complete(range(7)), 3),
        ("k5_in_k6", range(6), complete(range(6)), [0, 2, 3, 4, 5], complete([0, 2, 3, 4, 5]), 3),
        ("k33_in_k6", range(6), complete(range(6)), range(6), k33, 4),
        ("k5_in_host", range(7), host, range(5), k5, 3),
        ("k33_in_host", range(7), host33, range(6), k33, 4),
        ("k44", range(8), k44, range(8), k44, 4),
        ("k33_in_k44", range(8), k44, [0, 1, 2, 4, 5, 6], bipartite([0, 1, 2], [4, 5, 6]), 4),
        ("klein8_edges", range(8), closure(KLEIN8)[1], range(8), closure(KLEIN8)[1], 3),
    ]
    for name, verts, edges, sub_verts, sub_edges, girth in graphs:
        add(name, 5, [list(verts), flat(edges), list(sub_verts), flat(sub_edges), [girth]])
    return certs


# ---------------------------------------------------------------- mutations


def pinched_sphere():
    """A sphere of two stacked prisms whose two poles are identified: one broken vertex ring."""
    low, high = (1, 2, 3), (4, 5, 6)
    tris = []
    for k in range(3):
        a, b, c, d = low[k], low[(k + 1) % 3], high[k], high[(k + 1) % 3]
        tris += [(0, a, b), (a, b, c), (b, c, d), (0, c, d)]
    return sorted(tuple(sorted(t)) for t in tris)


def direct_refusals():
    """Two faults that random edits hardly ever reach."""
    ball = rows_of(closure([(0, 1, 2, 3)])) + [orientation(SPHERE4)]
    pinched = pinched_sphere()
    ring = rows_of(closure(pinched)) + [orientation(pinched)]
    return {verify.verdict(3, rows): (3, rows) for rows in (ball, ring)}


def random_edit(rows, source):
    """One random edit; entries move to nearby or small values."""
    style = source.below(100)
    r = source.below(len(rows))
    width = len(rows[r])
    if width and style < 58:
        c = source.below(width)
        old = rows[r][c]
        value = [old + 1, old - 1, -old, source.below(9), old + 2][source.below(5)]
        return ["setEntry", r, c, value]
    if width and style < 68:
        return ["dropEntry", r, source.below(width)]
    if width >= 2 and style < 83:
        return ["swapEntries", r, source.below(width), source.below(width)]
    if style < 90:
        return ["addEntry", r, source.below(9)]
    if style < 94:
        return ["dropRow", r]
    if style < 98:
        return ["doubleRow", r]
    return ["setKind", source.below(9)]


def random_mutant(certs, tag, source):
    """A corruption of a random certificate of the given kind that changes it."""
    pool = [i for i, cert in enumerate(certs) if cert["tag"] == tag]
    while True:
        base = pool[source.below(len(pool))]
        kind, rows = certs[base]["tag"], certs[base]["rows"]
        edits = []
        for _ in range(1 + (source.below(4) == 0)):
            edit = random_edit(rows, source)
            edits.append(edit)
            kind, rows = verify.apply_edit(edit, kind, rows)
            if not rows:
                break
        if (kind, rows) != (certs[base]["tag"], certs[base]["rows"]):
            return {"base": base, "edits": edits, "python": verify.verdict(kind, rows)}


# --------------------------------------------------------------- Lean output


def lean_int(x):
    return str(x) if x >= 0 else f"({x})"


def lean_row(row):
    return "[" + ", ".join(str(x) for x in row) + "]"


def wrap(text, indent="    ", limit=98):
    """Break a line at blanks."""
    lines, line = [], ""
    for word in text.split(" "):
        candidate = word if not line else line + " " + word
        if len(indent) + len(candidate) > limit and line:
            lines.append(indent + line)
            line = word
        else:
            line = candidate
    lines.append(indent + line)
    return "\n".join(lines)


def lean_cert(cert):
    return f"({cert['tag']}, [" + ", ".join(lean_row(row) for row in cert["rows"]) + "])"


def lean_edit(edit):
    return "." + edit[0] + " " + " ".join(lean_int(x) for x in edit[1:])


HEADER = "import SimplicialTopology.Checker\n\n/-!\n# {}\n\nWritten by `src/generate.py`.\n-/\n\n"


def write_lean(certs, stored, mutants, chunk):
    folder = ROOT / "lean" / "SimplicialTopology"
    out = [HEADER.format("Stored certificates and their verdicts"), "namespace SimplicialTopology\n"]
    for number, cert in enumerate(stored):
        out.append(f"/-- `{cert['name']}` -/\ndef cert{number} : Cert :=\n" + wrap(lean_cert(cert)) + "\n")
    thirds = [range(k, len(stored), 3) for k in range(3)]
    for place, chosen in enumerate(thirds):
        pairs = ", ".join(f"(cert{number}, {stored[number]['code']})" for number in chosen)
        out.append(f"/-- Every third stored certificate, from number {place}, with its verdict. -/")
        out.append(f"def stored{place} : List (Cert × Nat) :=\n" + wrap("[" + pairs + "]") + "\n")
    out.append("/-- All stored certificates with the expected verdicts. -/")
    out.append("def storedRows : List (Cert × Nat) := stored0 ++ stored1 ++ stored2\n")
    out.append("end SimplicialTopology")
    (folder / "StoredData.lean").write_text("\n".join(out) + "\n", encoding="utf-8")
    for place in range(3):
        text = HEADER.format(f"The kernel's verdicts on stored certificates, part {place}").replace(
            "SimplicialTopology.Checker", "SimplicialTopology.StoredData")
        text += "namespace SimplicialTopology\n\n"
        text += f"theorem stored{place}_parity : stored{place}.all (fun r => verdict r.1 == r.2) = true := by\n"
        text += "  decide +kernel\n\nend SimplicialTopology\n"
        (folder / f"StoredParity{place}.lean").write_text(text, encoding="utf-8")
    parts = [mutants[k:k + chunk] for k in range(0, len(mutants), chunk)]
    for number, part in enumerate(parts):
        text = HEADER.format(f"Random corruptions, part {number}").replace(
            "SimplicialTopology.Checker", "SimplicialTopology.StoredData")
        items = ",\n".join(
            wrap(f"(cert{m['base']}, [" + ", ".join(lean_edit(e) for e in m["edits"]) + f"], {m['python']})")
            for m in part
        )
        text += "namespace SimplicialTopology\n\n/-- Base certificate, edits, verdict. -/\n"
        text += f"def mutants{number} : List (Cert × List Edit × Nat) :=\n  [\n{items}]\n\n"
        text += f"theorem mutants{number}_parity :\n"
        text += f"    mutants{number}.all (fun r => verdict (applyAll r.1 r.2.1) == r.2.2) = true := by\n"
        text += "  decide +kernel\n\nend SimplicialTopology\n"
        (folder / f"MutantData{number}.lean").write_text(text, encoding="utf-8")
    return len(parts)


def dump(name, value):
    """Compact JSON with one certificate or mutant per line."""
    key, items, head = value
    lines = ",\n".join(json.dumps(item, separators=(",", ":")) for item in items)
    text = "{" + "".join(f"{json.dumps(k)}:{json.dumps(v)},\n" for k, v in head) + f"\"{key}\":[\n{lines}\n]}}\n"
    (ROOT / "data" / name).write_text(text, encoding="utf-8")


def main():
    certs = build()
    source = verify.Generator(777)
    mutants = [random_mutant(certs, tag, source) for _ in range(200) for tag in range(6)]
    # one stored refusal for every fault, taken from a separate random stream
    source = verify.Generator(4242)
    wanted = direct_refusals()
    for _ in range(40000):
        if len(wanted) == len(verify.FAULTS) - 1:
            break
        found = random_mutant(certs, source.below(6), source)
        if found["python"] and found["python"] not in wanted:
            base = certs[found["base"]]
            wanted[found["python"]] = verify.mutate(base["tag"], base["rows"], found["edits"])
    missing = [name for number, name in enumerate(verify.FAULTS) if number and number not in wanted]
    if missing:
        raise ValueError(f"no example for {missing}")
    stored = [dict(cert, code=0) for cert in certs]
    for code in sorted(wanted):
        kind, rows = wanted[code]
        stored.append({"name": f"refused_{verify.FAULTS[code]}", "tag": kind, "rows": rows, "code": code})
    for cert in stored:
        cert["verdict"] = verify.FAULTS[cert["code"]]
    parts = write_lean(certs, stored, mutants, 100)
    dump("certificates.json", ("certificates", stored, [("kinds", verify.KINDS), ("faults", verify.FAULTS)]))
    printed = ROOT / "data" / "lean_verdicts.txt"
    lean = None
    if printed.exists():
        words = printed.read_text(encoding="utf-8")
        for mark in "[],":
            words = words.replace(mark, " ")
        lean = [int(word) for word in words.split()][len(stored):]
    for number, mutant in enumerate(mutants):
        mutant["lean"] = lean[number] if lean and len(lean) == len(mutants) else None
    dump("mutation_parity.json", ("mutants", mutants, [("faults", verify.FAULTS)]))
    seen = sorted({m["python"] for m in mutants})
    print(f"{len(certs)} accepted, {len(stored) - len(certs)} refused, {len(mutants)} mutants in {parts} parts")
    print(f"fault codes among mutants: {len(seen)}; missing {sorted(set(range(45)) - set(seen))}")


if __name__ == "__main__":
    main()
