"""Exact association, disjoint occurrence, and site vs bond comparisons.

A coefficient of index k counts states of weight k. Its basis term is
p**k * (1-p)**(m-k), with no extra binomial factor.
"""

from itertools import combinations_with_replacement
from math import comb


NAMES = ("LR", "TB", "NW-SE", "NE-SW")
PAIRS = tuple(combinations_with_replacement(range(len(NAMES)), 2))


def _graphs():
    # K4 uses the four corners of a square and includes both diagonals.
    for name, rows, cols in (("K4", 2, 2), ("2x3", 2, 3), ("3x3", 3, 3),
                             ("reduced-2x3", 2, 3), ("reduced-3x4", 3, 4),
                             ("triangular-2x3", 2, 3), ("hexagonal-2x5", 2, 5)):
        n = rows * cols
        edges = []
        for v in range(n):
            if v % cols < cols - 1:
                edges.append((v, v + 1))
            if v + cols >= n:
                continue
            if name.startswith("reduced") and v % cols in (0, cols - 1):
                continue
            if name == "hexagonal-2x5" and v % cols % 2:
                continue
            edges.append((v, v + cols))
            if name == "triangular-2x3" and v % cols < cols - 1:
                edges.append((v, v + cols + 1))
        if name == "K4":
            edges.extend([(0, 3), (1, 2)])
        boundaries = (
            (range(0, n, cols), range(cols - 1, n, cols)),
            (range(cols), range(n - cols, n)),
            ((0,), (n - 1,)),
            ((cols - 1,), (n - cols,)),
        )
        yield name, n, edges, boundaries


def _reachability(n, edges, boundaries, site):
    """Flood from the occupied sources in each state, packing event flags."""
    starts = [sum(1 << v for v in left) for left, _ in boundaries]
    goals = [sum(1 << v for v in right) for _, right in boundaries]
    result = []
    for state in range(1 << (n if site else len(edges))):
        active = state if site else (1 << n) - 1
        neighbours = [0] * n
        for e, (u, v) in enumerate(edges):
            if site or state & (1 << e):
                neighbours[u] |= 1 << v
                neighbours[v] |= 1 << u

        flags = 0
        for i, (start, goal) in enumerate(zip(starts, goals)):
            seen = todo = start & active
            while todo and not seen & goal:
                bit = todo & -todo
                fresh = neighbours[bit.bit_length() - 1] & active & ~seen
                seen |= fresh
                todo = (todo ^ bit) | fresh
            if seen & goal:
                flags |= 1 << i
        result.append(flags)
    return result


def _partitions(labels):
    """Test every split of each state into two disjoint sets of open trials.

    Increasing events admit open witnesses, which can absorb unused trials.
    Thus a successful split exists iff disjoint occurrence holds.
    """
    masks = range(1 << len(NAMES))
    pairs = [[sum(1 << k for k, (i, j) in enumerate(PAIRS)
                  if a & (1 << i) and b & (1 << j))
              for b in masks] for a in masks]
    result = []
    for state in range(len(labels)):
        flags = 0
        left = state
        while True:
            flags |= pairs[labels[left]][labels[state ^ left]]
            if not left:
                break
            left = (left - 1) & state
        result.append(flags)
    return result


def _witnesses(edges, terminals, site):
    """Enumerate simple paths by depth first search, then remove supersets."""
    starts, goals = terminals
    found = set()

    def visit(node, path, bonds):
        if node in goals:
            found.add(sum(1 << v for v in path) if site else bonds)
            return
        for i, (u, v) in enumerate(edges):
            if node == u and v not in path:
                visit(v, path + (v,), bonds | (1 << i))
            if node == v and u not in path:
                visit(u, path + (u,), bonds | (1 << i))

    for start in starts:
        visit(start, (start,), 0)
    return {w for w in found if not any(v != w and v & w == v for v in found)}


def _upward(m, seeds):
    """Bit s is set iff configuration s contains a seed."""
    flags = sum(1 << s for s in seeds)
    for i in range(m):
        stride = 1 << i
        # Keep the upper half of each block of 2*stride consecutive bits.
        upper = ((1 << stride) - 1) << stride
        for j in range(i + 1, m):
            upper |= upper << (1 << j)
        flags |= (flags << stride) & upper
    return flags


def _validate(labels, bit, m, seeds):
    flags = sum(1 << s for s, label in enumerate(labels) if label & (1 << bit))
    mismatch = flags ^ _upward(m, seeds)
    if mismatch:
        s = (mismatch & -mismatch).bit_length() - 1
        raise ValueError(f"path and state tests disagree at state {s}, flag {bit}")
    return flags


def _product(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def _one(degree):
    return [comb(degree, k) for k in range(degree + 1)]


def _difference(a, b, strict=False):
    """Each basis function is positive inside (0,1)."""
    if len(a) != len(b):
        raise ValueError("mismatched degrees")
    gap = [x - y for x, y in zip(a, b)]
    if min(gap) < 0 or (strict and not any(gap)):
        raise ValueError("insufficient Bernstein certificate")
    return gap


def _at(coeffs, x):
    """Return (x+1)^m times the probability at p=x/(x+1)."""
    value = 0
    for c in reversed(coeffs):
        value = x * value + c
    return value


def _check_correlation(a, b, joint, disjoint, fkg, bk):
    # Independent interpolation test. In the odds variable x each residual
    # has degree at most 2m, so 2m+1 distinct integer zeros suffice.
    m = len(a) - 1
    if any(len(v) != m + 1 for v in (b, joint, disjoint)):
        raise ValueError("incorrect event degree")
    if len(fkg) != 2 * m + 1 or len(bk) != 2 * m + 1:
        raise ValueError("incorrect correlation degree")
    for x in range(1, 2 * m + 2):
        product = _at(a, x) * _at(b, x)
        scale = (1 + x) ** m
        if scale * _at(joint, x) - product != _at(fkg, x):
            raise ValueError("incorrect association gap")
        if product - scale * _at(disjoint, x) != _at(bk, x):
            raise ValueError("incorrect disjoint occurrence gap")


def _correlation(a, b, joint, disjoint):
    one = _one(len(a) - 1)
    independent = _product(a, b)
    fkg = _difference(_product(joint, one), independent)
    bk = _difference(independent, _product(disjoint, one))
    _check_correlation(a, b, joint, disjoint, fkg, bk)
    return fkg, bk


def _domination(bond, site):
    degree = max(len(bond), len(site)) - 1
    elevated_bond = _product(bond, _one(degree + 1 - len(bond)))
    elevated_site = _product(site, _one(degree + 1 - len(site)))
    gap = _difference(elevated_bond, elevated_site, strict=True)
    for x in range(1, degree + 2):
        a = _at(bond, x) * (1 + x) ** (degree + 1 - len(bond))
        b = _at(site, x) * (1 + x) ** (degree + 1 - len(site))
        if a - b != _at(gap, x):
            raise ValueError("incorrect domination gap")
    return gap


def _trial(name, n, edges, boundaries, site):
    m = n if site else len(edges)
    header = dict(graph=name, trial="site" if site else "bond", variables=m)
    labels = _reachability(n, edges, boundaries, site)
    split = _partitions(labels)
    paths = [_witnesses(edges, t, site) for t in boundaries]
    truth = [_validate(labels, i, m, seeds) for i, seeds in enumerate(paths)]

    layers = [0] * (m + 1)
    for s in range(1 << m):
        layers[s.bit_count()] |= 1 << s

    def counts(flags):
        return [(layer & flags).bit_count() for layer in layers]

    marginal = [counts(flags) for flags in truth]
    rows = [dict(header, kind="events", counts=dict(zip(NAMES, marginal)),
                 witnesses={k: len(v) for k, v in zip(NAMES, paths)})]
    for k, (i, j) in enumerate(PAIRS):
        unions = {a | b for a in paths[i] for b in paths[j] if not a & b}
        disjoint = counts(_validate(split, k, m, unions))
        joint = counts(truth[i] & truth[j])
        fkg, bk = _correlation(marginal[i], marginal[j], joint, disjoint)
        rows.append(dict(header, kind="correlation", pair=[NAMES[i], NAMES[j]],
                         joint=joint, disjoint=disjoint, fkg_gap=fkg, bk_gap=bk))
    return rows, marginal


def records():
    rows = []
    for name, n, edges, boundaries in _graphs():
        bond_rows, bond = _trial(name, n, edges, boundaries, False)
        site_rows, site = _trial(name, n, edges, boundaries, True)
        rows.extend(bond_rows + site_rows)
        for event, a, b in zip(NAMES, bond, site):
            gap = _domination(a, b)
            rows.append(dict(kind="domination", graph=name, event=event,
                             degree=len(gap) - 1, bond_minus_site=gap))
    return rows


def mutations():
    """Corrupt reachability, disjoint occurrence, and polynomial witnesses."""
    _, n, edges, boundaries = next(_graphs())
    m = len(edges)
    labels = _reachability(n, edges, boundaries, False)
    paths = _witnesses(edges, boundaries[0], False)
    split = _partitions(labels)
    unions = {a | b for a in paths for b in paths if not a & b}
    _validate(labels, 0, m, paths)
    _validate(split, 0, m, unions)
    labels[min(paths)] ^= 1
    split[min(paths)] |= 1  # Illegally reuse a single-edge witness.
    event, empty = [0, 1], [0, 0]
    fkg, bk = _correlation(event, event, event, empty)
    faults = (
        (_validate, (labels, 0, m, paths), "path and state"),
        (_validate, (split, 0, m, unions), "path and state"),
        (_correlation, (event, event, empty, empty), "insufficient"),
        (_correlation, (event, event, event, event), "insufficient"),
        (_check_correlation, (event, event, event, empty, [0, 2, 0], bk),
         "incorrect association"),
        (_check_correlation, (event, event, event, empty, fkg, [0, 0, 2]),
         "incorrect disjoint occurrence"),
        (_domination, (event, event), "insufficient"),
        (_domination, ([0, 0, 1], event), "insufficient"),
        (_difference, (event, _one(2)), "mismatched degrees"),
    )
    for function, args, reason in faults:
        try:
            function(*args)
        except ValueError as error:
            if not str(error).startswith(reason):
                raise
        else:
            raise RuntimeError(f"undetected event mutation ({reason})")
    return len(faults)
