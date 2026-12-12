"""Self-contained numeric certificates. The supplied incidences are the claim."""

from itertools import combinations

from . import bochner, hodge, transport, spectrum
from .core import Reader, require
from .graphs import edges, graph, graphs


def _line(items):
    return " ".join(map(str, items))


def _flatten(items):
    return _line(x for row in items for x in row) + "\n"


def generate_graph(g, faces=(), surface=False):
    pairs = edges(g)
    prefix = _line((2 if surface else 1, len(g), len(pairs), len(faces))) + "\n"
    prefix += _flatten(pairs) + _flatten(faces)
    lp, kappa = transport.generate(g, faces)
    return prefix + lp + spectrum.generate(g, kappa) + (hodge.generate(faces) if surface else "")


def catalogue():
    """Generate the named mathematical examples from their definitions."""
    surfaces = hodge.surfaces()
    for name, (g, faces) in graphs().items():
        yield name, generate_graph(g, faces, name in surfaces)
    for name, args in bochner.examples().items():
        yield name, bochner.generate(*args)


def _read_graph(r, n, m, nf):
    require(2 <= n <= 16 and n-1 <= m <= n*(n-1)//2, "graph dimensions")
    require(0 <= nf <= n*(n-1)*(n-2)//6, "triangle count")
    pairs = tuple((r.integer(), r.integer()) for _ in range(m))
    g = graph(n, pairs)
    require(edges(g) == pairs, "edge ordering")
    faces = tuple((r.integer(), r.integer(), r.integer()) for _ in range(nf))
    require(tuple(sorted(set(faces))) == faces, "triangle order")
    for i, j, k in faces:
        require(0 <= i < j < k < n and j in g[i] and k in g[i] and k in g[j],
                "triangle boundary")
    return g, faces


def verify(text):
    """Check the encoded instance and all witnesses. Return a compact result row."""
    r = Reader(text)
    kind, n, m, nf = (r.integer() for _ in range(4))
    if kind == 3:
        bochner.verify(n, m, nf, r)
        r.finish()
        return _line(("cells", n, m, nf))
    require(kind in (1, 2), "certificate type")
    g, faces = _read_graph(r, n, m, nf)
    if kind == 2:
        require(set(edges(g)) == {e for f in faces for e in combinations(f, 2)},
                "surface skeleton")
    curvature = transport.verify(g, faces, r)
    gap = spectrum.verify(g, curvature[-1], r)
    topology = (n-m+nf, *hodge.verify(faces, r)) if kind == 2 else ()
    r.finish()
    return _line(("surface" if kind == 2 else "graph", n, m, nf, *curvature, *gap, *topology))
