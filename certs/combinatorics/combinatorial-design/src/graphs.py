"""Exact certificates for a catalog of primitive strongly regular graphs."""

from fractions import Fraction
from itertools import combinations
from math import isqrt


_GRAPHS = {
    "petersen": (10, 3, 0, 1),
    "paley-13": (13, 6, 2, 3),
    "clebsch": (16, 5, 0, 2),
    "shrikhande": (16, 6, 2, 2),
    "rook-4": (16, 6, 2, 2),
}
_OBSTRUCTIONS = {
    "srg-multiplicity": (21, 8, 1, 4),
    "srg-krein": (28, 9, 0, 4),
}
_PAIR = "shrikhande-vs-rook"


def _adjacency(name):
    v = _GRAPHS[name][0]
    if name == "petersen":
        pairs = [set(pair) for pair in combinations(range(5), 2)]
        return [[int(a.isdisjoint(b)) for b in pairs] for a in pairs]
    if name == "paley-13":
        squares = {x*x % v for x in range(1, v)}
        return [[int((i-j) % v in squares) for j in range(v)] for i in range(v)]
    if name == "clebsch":
        return [[int((i ^ j).bit_count() in (1, 4)) for j in range(v)] for i in range(v)]

    grid = [divmod(i, 4) for i in range(v)]
    if name == "rook-4":
        return [[int((x == u) != (y == w)) for u, w in grid] for x, y in grid]
    steps = {(0, 1), (0, 3), (1, 0), (3, 0), (1, 1), (3, 3)}
    return [[int(((x-u) % 4, (y-w) % 4) in steps) for u, w in grid] for x, y in grid]


def _square_eigenvalue(v, k, x, y):
    """Eigenvalue on the x-space of the entrywise square of E_x.

    E_x = (A - y I - (k-y) J/v)/(x-y). Its entrywise square must
    be positive semidefinite by the Schur product theorem. Expand
    using A ∘ A = A and A ∘ I = 0, then restrict to the x-space.
    Multiplying the return value by v gives the Krein parameter.
    """
    return Fraction(v*(x+y*y) - 2*(k-y)*(x-y), v*(x-y)**2)


def _spectral_data(parameters):
    v, k, lam, mu = parameters
    # The last term is the common-neighbor count for nonedges of the
    # complement. Together with lam < k-1 it also implies v > k+1.
    if not (0 < mu < k and 0 <= lam < k-1 and v-2*k+lam > 0):
        raise ValueError("expected primitive SRG parameters")
    if k*(k-lam-1) != mu*(v-k-1):
        raise ValueError("inconsistent two-step walk counts")

    # On the space orthogonal to 1, A satisfies X² - t X - (k-mu) = 0.
    # Multiplicities follow from trace(A) = 0 and f + g = v-1.
    t = lam - mu
    delta = t*t + 4*(k-mu)
    d = isqrt(delta)
    trace_term = 2*k + (v-1)*t
    if d*d == delta:
        r, s = (t+d)//2, (t-d)//2
        f = Fraction((v-1)*d - trace_term, 2*d)
        g = v-1-f
        krein = [_square_eigenvalue(v, k, r, s), _square_eigenvalue(v, k, s, r)]
    else:
        if trace_term:
            raise ValueError("irrational multiplicity")
        # Conjugate roots have equal multiplicity. The trace and walk
        # equations force t = -1, k = 2 mu, v = delta = 4 mu + 1.
        # Substituting in the projector formula cancels the radical.
        r, s = f"(-1+sqrt({delta}))/2", f"(-1-sqrt({delta}))/2"
        f = g = Fraction(v-1, 2)
        krein = [Fraction(mu-1, v)] * 2
    spectrum = [[k, 1], [r, int(f) if f.denominator == 1 else str(f)],
                [s, int(g) if g.denominator == 1 else str(g)]]
    failure = None
    if f.denominator != 1 or g.denominator != 1:
        failure = "multiplicity"
    elif min(krein) < 0:
        failure = "krein"
    return {"spectrum": spectrum, "krein": [str(q) for q in krein]}, failure


def _check_adjacency(matrix, v):
    if (type(matrix) is not list or len(matrix) != v
            or any(type(row) is not list or len(row) != v for row in matrix)):
        raise ValueError("invalid adjacency shape")
    for i, row in enumerate(matrix):
        if any(type(x) is not int or x not in (0, 1) for x in row):
            raise ValueError("nonbinary adjacency")
        if row[i] or any(row[j] != matrix[j][i] for j in range(i)):
            raise ValueError("expected a simple undirected graph")


def check_srg(matrix, parameters):
    """Verify an unlabelled SRG claim and derive exact spectral data."""
    if (type(parameters) not in (list, tuple) or len(parameters) != 4
            or any(type(x) is not int for x in parameters)):
        raise ValueError("expected four integer parameters")
    v, k, lam, mu = parameters
    _check_adjacency(matrix, v)
    for i, row in enumerate(matrix):
        if sum(row) != k:
            raise ValueError("wrong degree")
        for j in range(v):
            walks = sum(row[h] * matrix[h][j] for h in range(v))
            if walks != (k-mu)*(i == j) + (lam-mu)*row[j] + mu:
                raise ValueError("adjacency square mismatch")
    data, failure = _spectral_data(parameters)
    if failure:
        raise ValueError(f"failed {failure} condition")
    return data


def check_isomorphism(left, right, permutation):
    """Check the proposed map from vertex labels of left to those of right."""
    if type(left) is not list or type(permutation) is not list:
        raise ValueError("invalid isomorphism evidence")
    v = len(left)
    _check_adjacency(left, v)
    _check_adjacency(right, v)
    if (len(permutation) != v or any(type(i) is not int for i in permutation)
            or sorted(permutation) != list(range(v))):
        raise ValueError("expected a permutation")
    for i, a in enumerate(permutation):
        for j, b in enumerate(permutation):
            if left[i][j] != right[a][b]:
                raise ValueError("map fails to preserve adjacency")


def _local_cycles(matrix):
    """A finite simple 2-regular graph is a disjoint union of cycles."""
    signatures = []
    for row in matrix:
        neighbors = {i for i, edge in enumerate(row) if edge}
        local = {i: [j for j in neighbors if matrix[i][j]] for i in neighbors}
        if any(len(edges) != 2 for edges in local.values()):
            raise ValueError("local graph is not 2-regular")
        lengths = []
        while neighbors:
            start = neighbors.pop()
            stack, count = [start], 0
            while stack:
                count += 1
                for j in local[stack.pop()]:
                    if j in neighbors:
                        neighbors.remove(j)
                        stack.append(j)
            lengths.append(count)
        signatures.append(sorted(lengths))
    return signatures


def _graph_record(name, matrix):
    parameters = list(_GRAPHS[name])
    data = check_srg(matrix, parameters)
    return {"kind": "srg", "name": name, "parameters": parameters, "matrix": matrix, **data}


def _obstruction(name):
    parameters = list(_OBSTRUCTIONS[name])
    data, failure = _spectral_data(parameters)
    if failure is None:
        raise ValueError("no obstruction found")
    return {"kind": "srg_obstruction", "name": name, "parameters": parameters,
            "failure": failure, **data}


def _pair_record(left, right):
    first = check_srg(left, _GRAPHS["shrikhande"])
    second = check_srg(right, _GRAPHS["rook-4"])
    if first["spectrum"] != second["spectrum"]:
        raise ValueError("different spectra")
    a, b = _local_cycles(left), _local_cycles(right)
    if sorted(a) == sorted(b):
        raise ValueError("local invariant fails to distinguish the two graphs")
    return {"kind": "nonisomorphic", "name": _PAIR, "spectrum": first["spectrum"],
            "left": left, "right": right, "left_cycles": a, "right_cycles": b}


def records():
    graphs = [_graph_record(name, _adjacency(name)) for name in _GRAPHS]
    failures = [_obstruction(name) for name in _OBSTRUCTIONS]
    return graphs + failures + [_pair_record(_adjacency("shrikhande"), _adjacency("rook-4"))]


def _same(actual, expected):
    if type(actual) is not type(expected):
        return False
    if type(expected) is dict:
        return actual.keys() == expected.keys() and all(
            _same(actual[key], value) for key, value in expected.items())
    if type(expected) is list:
        return len(actual) == len(expected) and all(
            _same(a, b) for a, b in zip(actual, expected))
    return actual == expected


def verify(record):
    """Recompute the witness and bind names to the catalog's vertex labelling."""
    if type(record) is not dict or type(record.get("name")) is not str:
        raise ValueError("missing graph name")
    name = record["name"]
    if name in _GRAPHS:
        expected = _graph_record(name, record.get("matrix"))
        if expected["matrix"] != _adjacency(name):
            raise ValueError("incorrect graph labelling")
    elif name in _OBSTRUCTIONS:
        expected = _obstruction(name)
    elif name == _PAIR:
        expected = _pair_record(record.get("left"), record.get("right"))
        if expected["left"] != _adjacency("shrikhande") or expected["right"] != _adjacency("rook-4"):
            raise ValueError("incorrect pair labelling")
    else:
        raise ValueError("unknown graph name")
    if not _same(record, expected):
        raise ValueError("graph certificate mismatch")
