"""Independent action reconstruction, exact orbit enumeration and rounding checks."""

from functools import lru_cache
from itertools import permutations, product
from operator import mul


NAMES = tuple(f"{family}{n}" for family in "CD" for n in range(3, 9)) + ("cube", "tetrahedron")


def match(value, expected, label):
    """Reject missing fields, unexpected fields and non-integer numeric encodings."""
    if type(value) is not type(expected):
        raise ValueError(f"{label} has the wrong type")
    if isinstance(expected, dict):
        if value.keys() != expected.keys():
            raise ValueError(f"{label} has incorrect keys")
        for key, item in expected.items():
            match(value[key], item, f"{label}.{key}")
    elif isinstance(expected, list):
        if len(value) != len(expected):
            raise ValueError(f"{label} has the wrong length")
        for i, item in enumerate(expected):
            match(value[i], item, f"{label}[{i}]")
    elif value != expected:
        raise ValueError(f"{label} mismatch")


def compose(g, h):
    return tuple(g[x] for x in h)


def closure(order, *generators):
    identity = tuple(range(len(generators[0])))
    found = {identity}
    pending = [identity]
    while pending:
        current = pending.pop()
        for gen in generators:
            image = compose(gen, current)
            if image not in found:
                found.add(image)
                pending.append(image)
    if len(found) != order or any(sorted(g) != list(identity) for g in found):
        raise ValueError("invalid permutation group")
    return tuple(sorted(found))


def diagonal(vertex):
    """A cube vertex is the triple of its incident faces. Identify antipodes."""
    v = tuple(sorted(vertex))
    return v if v[0] == 0 else tuple(f ^ 1 for f in v)


def geometry(name):
    if name == "cube":
        # Quarter turns about z and x, with adjacent labels for opposite faces.
        group = closure(24, (2, 3, 1, 0, 4, 5), (0, 1, 4, 5, 3, 2))
        diagonals = list(product((0,), (2, 3), (4, 5)))
        induced = {tuple(diagonals.index(diagonal(compose(g, v))) for v in diagonals)
                   for g in group}
        if induced != set(permutations(range(4))):
            raise ValueError("cube action on diagonals does not realize S4")
        return group
    if name == "tetrahedron":
        # The 3-cycles (012), (013) are even and generate 12 elements.
        return closure(12, (1, 2, 0, 3), (1, 3, 2, 0))
    n = int(name[1:])
    rotation = tuple(range(1, n)) + (0,)
    if name[0] == "C":
        return closure(n, rotation)
    return closure(2 * n, rotation, (0,) + tuple(range(n - 1, 0, -1)))


def periods(g):
    """Recover cycle lengths by subtracting shorter periods from Fix(g^d)."""
    power = tuple(range(len(g)))
    lengths = []
    for d in range(1, len(g) + 1):
        power = compose(power, g)
        fixed = sum(i == x for i, x in enumerate(power))
        residual = fixed - sum(r for r in lengths if d % r == 0)
        count, remainder = divmod(residual, d)
        if remainder or count < 0:
            raise ValueError("inconsistent period multiplicities")
        lengths.extend([d] * count)
    if sum(lengths) != len(g):
        raise ValueError("incomplete period inventory")
    return tuple(lengths)


@lru_cache(maxsize=56)
def enumerate_colours(group, k):
    """Visit orbits in lexicographic order using a byte per colouring."""
    n = len(group[0])
    place = [k ** (n - 1 - i) for i in range(n)]
    weights = [tuple(place[j] for j in g) for g in group]
    conjugate = []
    for h in group:
        inv = tuple(h.index(i) for i in range(n))
        conjugate.append([group.index(compose(compose(h, g), inv)) for g in group])

    covered = bytearray(k ** n)
    orbits = 0
    fixed = [0] * len(group)
    for code, x in enumerate(product(range(k), repeat=n)):
        if covered[code]:
            continue
        orbits += 1
        images = {}
        stabilizer = []
        for i, w in enumerate(weights):
            # Transport digit x[j] to position g[j] in the base-k encoding.
            y = sum(map(mul, x, w))
            if y < code or covered[y]:
                raise ValueError("overlapping or noncanonical orbit")
            images[y] = i
            if y == code:
                stabilizer.append(i)
        if len(images) * len(stabilizer) != len(group):
            raise ValueError("orbit-stabilizer mismatch")
        for y, h in images.items():
            covered[y] = 1
            # Each y = h.x contributes once to Fix(g) for g in h Stab(x) h^-1.
            for s in stabilizer:
                fixed[conjugate[h][s]] += 1
    if 0 in covered or sum(fixed) != orbits * len(group):
        raise ValueError("Burnside discrepancy")
    return orbits, tuple(fixed)


def verify_action(row):
    if type(row) is not dict or row.get("name") not in NAMES:
        raise ValueError("unknown action")
    name = row["name"]
    group = geometry(name)
    types = [periods(p) for p in group]
    multiplicities = [(t, types.count(t)) for t in sorted(set(types))]
    counts = []
    for k in range(2, 6):
        orbits, fixed = enumerate_colours(group, k)
        if any(k ** len(t) != f for t, f in zip(types, fixed)):
            raise ValueError("fixed point discrepancy")
        if sum(m * k ** len(t) for t, m in multiplicities) != orbits * len(group):
            raise ValueError("cycle index discrepancy")
        counts.append({"fixed": list(fixed), "orbits": orbits, "k": k})
    match(row, {
        "name": name,
        "degree": len(group[0]),
        "perms": list(map(list, group)),
        "cycle_index": [{"lengths": list(t), "count": m} for t, m in multiplicities],
        "counts": counts,
    }, name)


def rounded(n, d=1):
    """Round positive n/d to 53 significant bits for integer-valued readings."""
    if n < (d << 53) and n % d:
        raise ValueError("fractional reading outside witness domain")
    spacing = 1
    while n >= ((d * spacing) << 53):
        spacing *= 2
    unit = spacing * d
    q, r = divmod(n, unit)
    if 2 * r > unit or (2 * r == unit and q % 2):
        q += 1
    return q * spacing


def verify_precision(rows):
    rotation = tuple(range(1, 24)) + (0,)
    reflection = (0,) + tuple(range(23, 0, -1))
    rotations = [tuple(range(24))]
    for _ in range(23):
        rotations.append(compose(rotation, rotations[-1]))
    reflections = [compose(r, reflection) for r in rotations]
    expected = []
    for name, elements in (("C24", rotations), ("D24", rotations + reflections)):
        if tuple(sorted(elements)) != geometry(name):
            raise ValueError("precision witness group mismatch")
        terms = [6 ** len(periods(p)) for p in elements]
        n = sum(terms)
        order = len(elements)
        exact, remainder = divmod(n, order)
        binary = rounded(rounded(n), order)
        total = 0
        for term in terms:
            total = rounded(total + rounded(term))
        sequential = rounded(total, order)
        if remainder or exact in (binary, sequential, rounded(exact)):
            raise ValueError("precision loss witness failed")
        expected.append({
            "name": name, "k": 6, "numerator": n, "orbits": exact,
            "binary64": binary, "error": binary - exact,
            "sequential": sequential, "sequential_error": sequential - exact,
        })
    match(rows, expected, "precision")


def verify(actions, precision):
    if type(actions) is not list or len(actions) != len(NAMES):
        raise ValueError("incomplete action inventory")
    for name, row in zip(NAMES, actions):
        if type(row) is not dict or row.get("name") != name:
            raise ValueError(f"expected {name}")
        verify_action(row)
    verify_precision(precision)
