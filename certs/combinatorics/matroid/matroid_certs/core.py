"""Labeled examples with independent rank definitions and matrix witnesses."""

from itertools import combinations, product

from .axioms import certify_axioms, check_ranks, dual, minor
from .geometry import certify_fano, certify_pappus, pappus_matrix
from .matrix import FIELDS, camion, check_representation, column_ranks


def _paving(n, r, lines=""):
    """Uniform rank with the nominated r-sets made circuit-hyperplanes."""
    exceptions = {sum(1 << int(i) for i in word) for word in lines.split()}
    return tuple(min(s.bit_count(), r) - (s in exceptions) for s in range(1 << n))


def _graphic(n, edges):
    # Every edge either preserves a partition or merges two components.
    partitions = [tuple(range(n))]
    for u, v in edges:
        partitions += [tuple(part[u] if x == part[v] else x for x in part)
                       for part in partitions]
    ranks = tuple(n - len(set(part)) for part in partitions)
    incidence = tuple(tuple((i == u) - (i == v) for u, v in edges)
                      for i in range(n - 1))
    return ranks, incidence


def _signed_r10():
    # Binary model [I | I + adjacency(C5)]. Sign the second diagonal
    # negatively. Independently compute binary spans as sets of vectors.
    vectors = [1 << i for i in range(5)]
    vectors += [(1 << i) | (1 << ((i + 1) % 5)) | (1 << ((i - 1) % 5))
                for i in range(5)]
    spans = [{0}]
    for v in vectors:
        spans += [s | {x ^ v for x in s} for s in spans]
    ranks = tuple(len(s).bit_length() - 1 for s in spans)
    signed = tuple(tuple(-1 if j == 5 + i else (v >> i) & 1
                         for j, v in enumerate(vectors)) for i in range(5))
    return ranks, signed


def _orthogonal(matrix, basis):
    """Use [−D^t | I] for [I | D], restoring original column order."""
    r, n = len(matrix), len(matrix[0])
    rows = []
    for j in range(n):
        if j not in basis:
            row = [0] * n
            row[j] = 1
            for i, b in enumerate(basis):
                row[b] = -matrix[i][j]
            rows.append(tuple(row))
    return tuple(rows)


def _canonical():
    ranks, matrices = {}, {}
    ranks["U24"] = _paving(4, 2)
    ranks["U25"] = _paving(5, 2)
    ranks["U35"] = _paving(5, 3)
    matrices["U25"] = ((1, 0, 1, 1, 1), (0, 1, 1, 2, 3))
    matrices["U24"] = tuple(row[:4] for row in matrices["U25"])
    matrices["U35"] = _orthogonal(matrices["U25"], (0, 1))
    if dual(ranks["U25"]) != ranks["U35"]:
        raise ValueError("uniform dual mismatch")

    six = "013 024 056 125 146 236"
    ranks["F7"] = _paving(7, 3, six + " 345")
    ranks["F7m"] = _paving(7, 3, six)
    matrices["F7"] = matrices["F7m"] = (
        (1, 0, 0, 1, 1, 0, 1),
        (0, 1, 0, 1, 0, 1, 1),
        (0, 0, 1, 0, 1, 1, 1),
    )
    for name in ("F7", "F7m"):
        ranks[name + "dual"] = dual(ranks[name])
        matrices[name + "dual"] = _orthogonal(matrices[name], (0, 1, 2))

    eight = "012 046 057 136 158 237 248 345"
    ranks["Pappus"] = _paving(9, 3, eight + " 678")
    ranks["nonPappus"] = _paving(9, 3, eight)
    matrices["Pappus"] = pappus_matrix(2, 3)

    for name, n, edges in (
        ("K3", 3, combinations(range(3), 2)),
        ("figure8", 3, ((0, 1), (0, 1), (0, 2), (1, 2))),
        ("K4", 4, combinations(range(4), 2)),
        ("K5", 5, combinations(range(5), 2)),
        ("K33", 6, product(range(3), range(3, 6))),
    ):
        ranks[name], matrices[name] = _graphic(n, tuple(edges))
    ranks["K33dual"] = dual(ranks["K33"])
    # Fundamental cycles relative to the tree 03 04 05 13 23.
    matrices["K33dual"] = (
        (1, -1, 0, -1, 1, 0, 0, 0, 0),
        (1, 0, -1, -1, 0, 1, 0, 0, 0),
        (1, -1, 0, 0, 0, 0, -1, 1, 0),
        (1, 0, -1, 0, 0, 0, -1, 0, 1),
    )
    ranks["R10"], matrices["R10"] = _signed_r10()
    ranks["Vamos"] = _paving(8, 4, "0123 0145 0167 2345 2367")
    ranks["sum"] = tuple(a + b for b in ranks["F7m"] for a in ranks["F7"])
    return ranks, matrices


def _possible(name, p):
    """Use line cardinality, forced incidences and the global obstructions."""
    if name in ("Vamos", "sum", "nonPappus"):
        return False
    if name in ("F7", "F7dual"):
        return p == 2
    if name in ("F7m", "F7mdual"):
        return p != 2
    if name == "Pappus":
        return p in (0, 7)
    if name in ("U24", "U25", "U35"):
        # A rank-two simple representation needs distinct projective points.
        return p == 0 or int(name[-1]) <= p + 1
    return True


def _obstructions(emit, ranks, matrices):
    for name, c, d in (
        ("U25", 0, 16), ("U35", 1, 0), ("F7m", 8, 66), ("F7mdual", 3, 32),
        ("Pappus", 1, 452), ("nonPappus", 1, 452), ("Vamos", 5, 136),
        ("sum", 8 << 7, 127 | (66 << 7)),
    ):
        found = minor(ranks[name], c, d)
        if found != ranks["U24"]:
            raise ValueError(f"invalid U24 witness for {name}")
        emit("u24." + name, c, d, *found)

    if (minor(ranks["sum"], delete=16256) != ranks["F7"] or
            minor(ranks["sum"], delete=127) != ranks["F7m"]):
        raise ValueError("invalid characteristic conflict")
    emit("conflict", 16256, 127)
    emit("fano", *certify_fano(matrices["F7"], ranks["F7"], ranks["F7m"]))
    emit("pappus", *certify_pappus(ranks["Pappus"], ranks["nonPappus"]))

    r = ranks["Vamos"]
    exceptional = [s for s, value in enumerate(r) if s.bit_count() == 4 and value == 3]
    if len(exceptional) != 5:
        raise ValueError("wrong number of Vámos exceptions")
    for s in exceptional:
        for i in range(8):
            bit = 1 << i
            if r[s ^ bit] != (3 if s & bit else 4):
                raise ValueError("expected a circuit-hyperplane")
    a, b, c, d = 3, 12, 48, 192
    lhs = r[a], r[b], r[a | b | c], r[a | b | d], r[c | d]
    rhs = r[a | b], r[a | c], r[a | d], r[b | c], r[b | d]
    if (sum(lhs), sum(rhs)) != (16, 15):
        raise ValueError("Ingleton witness failed")
    emit("ingleton", a, b, c, d, *lhs, *rhs, sum(lhs), sum(rhs))


def certify(emit):
    """Reconstruct all examples, check the evidence and emit integer rows."""
    ranks, matrices = _canonical()
    for name, r in ranks.items():
        nb, nc = certify_axioms(r)
        if name == "Vamos" and nb != 65:
            raise ValueError("wrong Vámos combinatorics")
        emit("matroid." + name, (len(r) - 1).bit_length(), r[-1], nb, nc)
        emit("rank." + name, *r)
        fields = [int(_possible(name, p)) for p in FIELDS]
        emit("fields." + name, *fields)
        if any(fields):
            m = matrices[name]
            for p, valid in zip(FIELDS, fields):
                if valid:
                    check_representation(r, m, p)
                elif r == column_ranks(m, p):
                    raise ValueError("unexpected realization")
            emit("matrix." + name, len(m), len(m[0]), *(x for row in m for x in row))
        if name in ("K4", "K5", "R10"):
            emit("tu." + name, *camion(matrices[name]))
    _obstructions(emit, ranks, matrices)
    return ranks
