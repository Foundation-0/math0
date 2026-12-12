"""Construct totally unimodular witnesses for one-element minors."""

from itertools import combinations, product

if __name__ == "__main__":
    import sys
    from pathlib import Path
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    __package__ = "matroid"

from .core import CertificateError, indices, linear_rank, require


def minor(ranks, element, contract):
    """Remove one bit and relabel the survivors in their original order."""
    e = 1 << element
    require(e < len(ranks), "missing minor element")
    include = e if contract else 0
    low = e - 1
    return tuple(ranks[(s & low) | ((s & ~low) << 1) | include] - ranks[include]
                 for s in range(len(ranks) // 2))


def _det(matrix):
    if not matrix:
        return 1
    return sum((-1)**j * a * _det([row[:j] + row[j+1:] for row in matrix[1:]])
               for j, a in enumerate(matrix[0]) if a)


def _unimodular(columns):
    tested = 0
    height = len(columns[0])
    for k in range(1, height + 1):
        for rows in combinations(range(height), k):
            for cols in combinations(columns, k):
                tested += 1
                if abs(_det([[column[i] for column in cols] for i in rows])) > 1:
                    return 0
    return tested


def _witness(ranks):
    """Read the binary support from fundamental exchanges, then try signs."""
    n = (len(ranks) - 1).bit_length()
    basis = next(b for b, r in enumerate(ranks) if b.bit_count() == r == ranks[-1])
    choices = []
    for j in range(n):
        # In basis coordinates, entry i is nonzero iff this replacement
        # preserves a basis. Fix the first nonzero sign by scaling column j.
        support = [i for i in indices(basis)
                   if ranks[(basis ^ (1 << i)) | (1 << j)] == ranks[-1]]
        options = []
        for signs in product((-1, 1), repeat=max(0, len(support) - 1)):
            entries = dict(zip(support, (1, *signs)))
            options.append([entries.get(i, 0) for i in indices(basis)])
        choices.append(options)
    for columns in product(*choices):
        count = _unimodular(columns)
        if count:
            require(all(linear_rank(columns, 2, s) == r for s, r in enumerate(ranks)),
                    "binary support does not realize minor")
            return list(columns), count
    raise CertificateError("no totally unimodular signing")


def minor_records(tables):
    for name in ("U2,4", "F7", "F7-dual"):
        ranks = tables[name]
        for e in range((len(ranks) - 1).bit_length()):
            for op in ("delete", "contract"):
                target = minor(ranks, e, op == "contract")
                columns, checked = _witness(target)
                yield {"kind": "minor", "name": name, "element": e, "operation": op,
                       "columns": columns, "square_minors": checked, "rank": target[-1]}
