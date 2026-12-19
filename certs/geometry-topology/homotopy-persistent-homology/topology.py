"""Check the input triangulations from their facets and supplied witnesses."""

from collections import Counter
from itertools import combinations

from algebra import boundary, integer, require


def connected(edges):
    unseen = {v for edge in edges for v in edge}
    if not unseen:
        return False
    unseen.pop()
    while unseen:
        frontier = {v for a, b in edges for v, w in ((a, b), (b, a))
                    if v in unseen and w not in unseen}
        if not frontier:
            return False
        unseen -= frontier
    return True


def triangles(facets, n):
    require(all(len(t) == 3 and all(map(integer, t)) and sorted(set(t)) == list(t)
                for t in facets), "invalid triangle")
    faces = list(map(tuple, facets))
    require(faces == sorted(set(faces)) and {v for t in faces for v in t} == set(range(n)),
            "incorrect facets or vertex labels")
    return faces


def surface(faces, witness, chi, rim_size, orientable):
    signs = [boundary(t) for t in faces]
    edges = Counter(e for col in signs for e in col)
    n = len({v for t in faces for v in t})
    require(connected(edges) and n-len(edges)+len(faces) == chi, "disconnected or incorrect chi")
    require(set(edges.values()) <= {1, 2}, "invalid edge multiplicity")
    rim = {e for e in edges if edges[e] == 1}
    require(len(rim) == rim_size and sorted(rim) == list(map(tuple, witness["boundary_edges"])),
            "incorrect boundary")
    if rim:
        require(connected(rim) and all(k == 2 for k in Counter(v for e in rim for v in e).values()),
                "expected a single boundary circle")
    for v in range(n):
        link = [tuple(w for w in t if w != v) for t in faces if v in t]
        deg = Counter(w for e in link for w in e)
        ends = {w for e in rim if v in e for w in e if w != v}
        require(connected(link) and all(d == (1 if w in ends else 2) for w, d in deg.items()),
                "link is neither the required circle nor path")

    require(witness["orientable"] is orientable, "incorrect orientability")
    if orientable:
        choice = witness["face_signs"]
        require(len(choice) == len(faces) and all(x in (-1, 1) for x in choice),
                "invalid face signs")
        for e in edges.keys() - rim:
            require(sum(c*col.get(e, 0) for c, col in zip(choice, signs)) == 0,
                    "orientations disagree")
    else:
        walk = witness["reversing_walk"]
        require(len(walk) > 2 and walk[0] == walk[-1] and all(0 <= i < len(faces) for i in walk),
                "invalid orientation walk")
        parity = 1
        for i, j in zip(walk, walk[1:]):
            common = signs[i].keys() & signs[j].keys()
            require(len(common) == 1, "nonadjacent faces on orientation walk")
            edge = common.pop()
            parity *= -signs[i][edge]*signs[j][edge]
        require(parity == -1, "orientation walk does not reverse")
    return rim


def check_disk(faces, witness):
    disk = witness["disk"]
    source = triangles(disk["facets"], 14)
    rim = surface(source, disk, 1, 9, True)
    require(rim == {(i, i+1) for i in range(8)} | {(0, 8)}, "incorrect disk boundary")
    q = witness["quotient"]
    require(q[:9]+[q[0]] == [0, 1, 2, 0, 1, 2, 0, 2, 1, 0]
            and sorted(q[9:]) == list(range(3, 8)), "wrong attaching word")

    def project(s):
        return tuple(sorted(q[v] for v in s))

    require(sorted(map(project, source)) == faces, "wrong quotient triangles")
    edges = {e for t in source for e in combinations(t, 2)}
    counts = Counter(map(project, edges))
    require({e: k for e, k in counts.items() if k != 1} == {(0, 1): 3, (1, 2): 3, (0, 2): 3},
            "unintended edge identification")


def validate(name, facets, witness):
    if name == "circle":
        require(all(all(map(integer, e)) for e in facets) and
                list(map(tuple, facets)) == [(0, 1), (0, 2), (1, 2)]
                and witness == {"cycle": [0, 1, 2, 0]}, "wrong circle")
        return
    if name == "free":
        require(all(all(map(integer, f)) for f in facets), "noninteger facet")
        faces = [tuple(f) for f in facets if len(f) == 3]
        chord = tuple(witness["dual_edge"])
        require(chord == (4, 5) and [tuple(f) for f in facets if len(f) != 3] == [chord]
                and len(faces) == 10 and faces[-1] == (1, 2, 3), "wrong comparison facets")
        require(triangles(faces, 6) == faces and all(f[0] == 0 for f in faces[:-1]),
                "invalid cone")
        # The integral cochain supported on the chord annihilates every
        # triangle and takes value +1 on the directed loop.
        cycle = witness["cycle"]
        loop = list(zip(cycle, cycle[1:]))
        edges = {e for f in faces for e in boundary(f)}
        require(cycle[0] == cycle[-1] and chord not in edges
                and all(tuple(sorted(e)) in edges | {chord} for e in loop)
                and loop.count(chord) - loop.count(chord[::-1]) == 1,
                "invalid free cycle witness")
        require(witness["sphere_vertices"] == [0, 1, 2, 3] and
                set(combinations(witness["sphere_vertices"], 3)) <= set(faces),
                "missing tetrahedral boundary")
        return
    if name == "dunce":
        check_disk(triangles(facets, 8), witness)
        return
    n, chi, rim, orientable = {
        "sphere": (4, 2, 0, True), "torus": (7, 0, 0, True), "rp2": (6, 1, 0, False),
        "klein": (9, 0, 0, False), "mobius": (5, 0, 5, False),
    }[name]
    faces = triangles(facets, n)
    surface(faces, witness, chi, rim, orientable)
    if name == "rp2":
        # The lower vertex between upper i and i+1 is antipodal to upper i+3.
        # The two poles share the label 5.
        upper = [0, 1, 2, 3, 4]
        lower = [3, 4, 0, 1, 2]
        images = []
        for i in range(5):
            a, b = upper[i-1], upper[i]
            c, d = lower[i-1], lower[i]
            images.extend([(5, a, b), (a, b, c), (b, c, d), (5, c, d)])
        require(Counter(tuple(sorted(t)) for t in images) == Counter({f: 2 for f in faces}),
                "wrong antipodal quotient")
