"""Maximal simplices in increasing vertex order. The closure supplies all faces."""

from itertools import combinations, product


def _icosahedron():
    # Two staggered pentagons between the north and south poles.
    for i in range(5):
        j = (i + 1) % 5
        yield 0, 1 + i, 1 + j
        yield 1 + i, 1 + j, 6 + i
        yield 6 + i, 6 + j, 1 + j
        yield 11, 6 + i, 6 + j


def _projective_plane():
    # Antipodes of upper vertices 1+i are lower vertices 6+(i+2 mod 5).
    labels = (0, 1, 2, 3, 4, 5, 4, 5, 1, 2, 3, 0)
    return {tuple(sorted(labels[v] for v in face)) for face in _icosahedron()}


def _klein_bottle():
    # The sides of a 3 by 3 grid are periodic. Reverse the top row on gluing.
    def vertex(x, y):
        return (-x) % 3 if y == 3 else 3 * y + x % 3

    for x, y in product(range(3), repeat=2):
        a, b = vertex(x, y), vertex(x + 1, y)
        c, d = vertex(x, y + 1), vertex(x + 1, y + 1)
        yield a, b, d
        yield a, c, d


def _attach_disc(turns):
    """Attach a disc to a triangle's perimeter, one signed lap per letter.

    A private inner polygon keeps distinct radial edges apart when the
    outer edges are identified. Only the outer perimeter is quotiented.
    """
    outer = [step * sign % 3 for sign in turns for step in range(3)]
    size = len(outer)
    for i, a in enumerate(outer):
        j = (i + 1) % size
        b = outer[j]
        yield a, b, 3 + i
        yield b, 3 + i, 3 + j
        yield 3 + i, 3 + j, 3 + size


def catalogue():
    # On the two small closed surfaces see Hougardy, Lutz and Zelke,
    # https://www.or.uni-bonn.de/~hougardy/paper/SurfaceRealization.pdf
    # The two cyclic orbits give Möbius' seven-vertex triangulation.
    faces = {
        "octahedron": product((0, 1), (2, 3), (4, 5)),
        "icosahedron": _icosahedron(),
        "projective_plane": _projective_plane(),
        "torus": [(i, (i + j) % 7, (i + 3) % 7)
                  for i in range(7) for j in (1, 2)],
        "klein_bottle": _klein_bottle(),
        "mobius_band": [(i, (i + 1) % 5, (i + 2) % 5) for i in range(5)],
        # The gluing convention follows Benedetti and Lutz, p. 1,
        # https://arxiv.org/abs/0912.3723. Here we use a larger subdivision.
        "dunce_hat": _attach_disc((1, 1, -1)),
    }
    for q in (2, 3, 6):
        faces[f"moore_{q}"] = _attach_disc((1,) * q)
    for d in range(6):
        name = "tetrahedron" if d == 2 else f"hollow_{d}"
        faces[name] = combinations(range(d + 2), d + 1)
    return {name: sorted(tuple(sorted(face)) for face in facets)
            for name, facets in faces.items()}
