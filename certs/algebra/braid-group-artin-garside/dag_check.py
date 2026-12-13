"""Independent checks on signed concatenation DAGs for nontrivial Artin actions."""

# Three assignments of the free generators to cycles in S_7, numbered 0..6.
_CYCLES = (
    ((0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6)),
    ((0, 1, 2, 3, 4, 5, 6), (0, 4, 1), (1, 3, 0, 5),
     (0, 3, 6, 1, 5), (2, 0), (1, 6, 5, 2, 0, 4)),
    ((3, 4, 6, 0), (5, 4, 1, 0, 2), (0, 3, 2),
     (6, 2, 5, 0), (4, 6, 2, 3, 0), (3, 2, 0, 1, 4, 6, 5)),
)


def _cycle(indices):
    p = list(range(7))
    for i, j in zip(indices, indices[1:] + indices[:1]):
        p[i] = j
    return tuple(p)


def _mul(p, q):
    return tuple(p[j] for j in q)


def _inv(p):
    return tuple(p.index(j) for j in range(len(p)))


def _direct(basis, word):
    """Apply the braid directly to a tuple in S_7 without building free words."""
    images = list(basis)
    for g in word:
        i = abs(g) - 1
        a, b = images[i:i + 2]
        if g > 0:
            images[i:i + 2] = _mul(a, _mul(b, _inv(a))), a
        else:
            images[i:i + 2] = b, _mul(_inv(b), _mul(a, b))
    return tuple(images)


def _evaluate(basis, nodes, roots):
    values = {}
    for i, p in enumerate(basis, 1):
        values[i], values[-i] = p, _inv(p)
    for i, (a, b) in enumerate(nodes, len(basis) + 1):
        p = _mul(values[a], values[b])
        values[i], values[-i] = p, _inv(p)
    return tuple(values[r] for r in roots)


def validate(n, word, nodes, roots):
    """Verify reduced boundaries, abelianizations and S_7 witnesses. Return lengths.

    Node i > n concatenates two earlier signed IDs. A negative ID inverts
    the referenced word. Agreement in finite groups is a consistency check.
    A changed tuple under the direct action proves nontriviality on its own.
    """
    if type(n) is not int or n < 2:
        raise ValueError("invalid rank")
    word, nodes, roots = tuple(word), tuple(nodes), tuple(roots)
    permutation = list(range(1, n + 1))
    for g in word:
        if type(g) is not int or not 0 < abs(g) < n:
            raise ValueError("invalid signed braid generator")
        i = abs(g) - 1
        permutation[i], permutation[i + 1] = permutation[i + 1], permutation[i]

    # Signed ID -> (first letter, last letter, length, exponent vector).
    table = {}
    for i in range(1, n + 1):
        row = tuple(int(i == j) for j in range(1, n + 1))
        table[i] = i, i, 1, row
        table[-i] = -i, -i, 1, tuple(-x for x in row)
    for i, pair in enumerate(nodes, n + 1):
        if not isinstance(pair, (list, tuple)) or len(pair) != 2:
            raise ValueError(f"invalid concatenation at node {i}")
        if any(type(r) is not int or r not in table for r in pair):
            raise ValueError(f"invalid child at node {i}")
        a, b = pair
        first, tail, m, u = table[a]
        head, last, k, v = table[b]
        if tail == -head:
            raise ValueError(f"uncancelled inverse pair at node {i}")
        row = tuple(x + y for x, y in zip(u, v))
        table[i] = first, last, m + k, row
        table[-i] = -last, -first, m + k, tuple(-x for x in row)

    if len(roots) != n or any(type(r) is not int or r not in table for r in roots):
        raise ValueError("invalid free word roots")
    for r, image in zip(roots, permutation):
        if table[r][3] != table[image][3]:
            raise ValueError("wrong abelianization of a root")

    changed = False
    for cycles in _CYCLES:
        basis = tuple(_cycle(cycles[j % len(cycles)]) for j in range(n))
        actual = _direct(basis, word)
        if actual != _evaluate(basis, nodes, roots):
            raise ValueError("root disagrees with direct action in S_7")
        changed |= actual != basis
    if not changed:
        raise ValueError("no nontrivial finite witness")
    return tuple(table[r][2] for r in roots)
