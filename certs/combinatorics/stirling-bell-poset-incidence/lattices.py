"""Integer incidence matrices for partitions and subsets of an n-element set."""

from collections import Counter
from itertools import combinations
from math import comb, factorial, prod


ORDERS = [(kind, n) for kind in ("partition", "boolean") for n in range(1, 7)]


def _partitions(n):
    """Name blocks in order of first occurrence, starting at zero."""
    words = [[0]]
    for _ in range(1, n):
        words = [word + [b] for word in words for b in range(max(word) + 2)]
    return sorted(words, key=lambda word: (-max(word), word))


def _equal_pairs(word):
    # Refinement means inclusion of the pairs in the same block.
    return sum(1 << i for i, (a, b) in enumerate(combinations(word, 2)) if a == b)


def _inverse(zeta):
    """Solve zeta * mu = I by back substitution, one whole row at a time."""
    size = len(zeta)
    mu = [[0] * size for _ in zeta]
    for i in reversed(range(size)):
        mu[i][i] = 1
        for k in range(i + 1, size):
            if zeta[i][k]:
                for j in range(k, size):
                    mu[i][j] -= mu[k][j]
    return mu


def generate():
    records = []
    for kind, n in ORDERS:
        if kind == "partition":
            elements = _partitions(n)
            masks = list(map(_equal_pairs, elements))
        else:
            elements = masks = list(range(1 << n))
        zeta = [[int(a & b == a) for b in masks] for a in masks]
        records.append(dict(kind=kind, n=n, elements=elements, zeta=zeta, mu=_inverse(zeta)))
    return records


def _bell(n):
    # Choose the elements outside the block of the first point.
    counts = [1]
    for r in range(n):
        counts.append(sum(comb(r, j) * counts[j] for j in range(r + 1)))
    return counts[n]


def _check_elements(kind, n, elements):
    if type(elements) is not list:
        raise ValueError("expected a list of elements")
    if kind == "boolean":
        if any(type(x) is not int for x in elements) or elements != list(range(1 << n)):
            raise ValueError("incomplete or unordered list of subsets")
        return

    # A strictly ordered list of Bell size with canonical labels is exhaustive.
    if len(elements) != _bell(n):
        raise ValueError("wrong partition count")
    previous = None
    for word in elements:
        if type(word) is not list or len(word) != n:
            raise ValueError("wrong partition length")
        blocks = 0
        for label in word:
            if type(label) is not int or not 0 <= label <= blocks:
                raise ValueError("invalid block label")
            if label == blocks:
                blocks += 1
        key = (-blocks, word)
        if previous is not None and previous >= key:
            raise ValueError("duplicate or unordered partition")
        previous = key


def _intervals(kind, n, elements, partitions):
    """Enumerate comparable pairs independently and give their Möbius values."""
    if kind == "boolean":
        for lower in elements:
            for extra in elements:
                if lower & extra == 0:
                    yield lower, lower | extra, (-1) ** extra.bit_count()
        return

    index = {tuple(word): j for j, word in enumerate(elements)}
    for i, lower in enumerate(elements):
        # Every coarsening partitions the blocks of lower. Within each new
        # block the interval is a partition lattice on the old blocks.
        for grouping in partitions[max(lower) + 1]:
            upper = tuple(grouping[b] for b in lower)
            sizes = Counter(grouping).values()
            value = prod((-1) ** (m - 1) * factorial(m - 1) for m in sizes)
            yield i, index[upper], value


def _check_matrix(matrix, size):
    if type(matrix) is not list or len(matrix) != size:
        raise ValueError("wrong incidence matrix height")
    for row in matrix:
        if type(row) is not list or len(row) != size or any(type(x) is not int for x in row):
            raise ValueError("invalid incidence matrix row")


def _check_product(left, right):
    sparse = [[(j, x) for j, x in enumerate(row) if x] for row in right]
    for i, row in enumerate(left):
        result = [0] * len(row)
        for k, a in enumerate(row):
            if a:
                for j, b in sparse[k]:
                    result[j] += a * b
        result[i] -= 1
        if any(result):
            raise ValueError(f"incidence product differs from the identity in row {i}")


def verify(data):
    if type(data) is not list or len(data) != len(ORDERS):
        raise ValueError("wrong number of lattices")
    counts = dict(partition_intervals=0, boolean_intervals=0, lattice_products=0,
                  lattice_product_entries=0, lattice_endpoints=0)
    partitions = {}
    for (kind, n), record in zip(ORDERS, data):
        if type(record) is not dict or record.keys() != {"kind", "n", "elements", "zeta", "mu"}:
            raise ValueError("invalid lattice record")
        if record["kind"] != kind or type(record["n"]) is not int or record["n"] != n:
            raise ValueError("wrong lattice or order")
        elements, zeta, mu = record["elements"], record["zeta"], record["mu"]
        _check_elements(kind, n, elements)
        if kind == "partition":
            partitions[n] = elements
        size = len(elements)
        _check_matrix(zeta, size)
        _check_matrix(mu, size)

        expected_zeta = [[0] * size for _ in elements]
        expected_mu = [[0] * size for _ in elements]
        for i, j, value in _intervals(kind, n, elements, partitions):
            expected_zeta[i][j] = 1
            expected_mu[i][j] = value
            counts[kind + "_intervals"] += 1
        if zeta != expected_zeta or mu != expected_mu:
            raise ValueError(f"incorrect incidence values for {kind} lattice of order {n}")
        endpoint = (-1) ** (n - 1) * factorial(n - 1) if kind == "partition" else (-1) ** n
        if mu[0][-1] != endpoint:
            raise ValueError("incorrect bottom-to-top Möbius value")
        counts["lattice_endpoints"] += 1
        _check_product(zeta, mu)
        _check_product(mu, zeta)
        counts["lattice_products"] += 2
        counts["lattice_product_entries"] += 2 * size * size
    return counts
