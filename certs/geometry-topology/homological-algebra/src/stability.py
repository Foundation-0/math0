"""Bottleneck certificates with an optimal matching and a strict Hall obstruction."""

from fractions import Fraction


def _costs(left, right):
    """Rows are left bars then right diagonal copies, columns vice versa."""
    m, n = len(left), len(right)
    costs = [[None] * (m + n) for _ in range(m + n)]
    for i, (p, _, _, a, b) in enumerate(left):
        if b is not None:
            costs[i][n + i] = (Fraction(b) - Fraction(a)) / 2
        for j, (q, _, _, c, d) in enumerate(right):
            if p != q or (b is None) != (d is None):
                continue
            birth = abs(Fraction(a) - Fraction(c))
            costs[i][j] = birth if b is None else max(birth, abs(Fraction(b) - Fraction(d)))
    for j, (_, _, _, c, d) in enumerate(right):
        if d is not None:
            costs[m + j][j] = (Fraction(d) - Fraction(c)) / 2
        for i in range(m):
            costs[m + j][n + i] = Fraction(0)
    return costs


def _match(costs, bound, *, strict=False):
    """Augment via alternating paths. On failure return the deficient rows."""
    owners = {}
    match = []
    for root in range(len(costs)):
        rows = [root]
        parents = {}
        for row in rows:
            for col, cost in enumerate(costs[row]):
                if col in parents or cost is None or cost > bound or (strict and cost == bound):
                    continue
                parents[col] = row
                if col in owners:
                    rows.append(owners[col])
                    continue
                match.append(-1)
                while col != -1:
                    source = parents[col]
                    owners[col] = source
                    match[source], col = col, match[source]
                break
            else:
                continue
            break
        else:
            return None, sorted(rows)
    return match, []


def _sup(left, right):
    def domain(cells):
        return {c.name: (c.degree, tuple(sorted(c.faces))) for c in cells}

    if domain(left) != domain(right):
        raise ValueError("filtrations must have the same labelled chain complex")
    times = {c.name: c.time for c in right}
    return max((abs(c.time - times[c.name]) for c in left), default=0)


def certify(left, right, bars_left, bars_right):
    """Use two previously checked barcodes on the same labelled complex."""
    costs = _costs(bars_left, bars_right)
    candidates = sorted({Fraction(0)} | {c for row in costs for c in row if c is not None})
    lo, hi = 0, len(candidates) - 1
    while lo < hi:
        mid = (lo + hi) // 2
        if _match(costs, candidates[mid])[0] is None:
            lo = mid + 1
        else:
            hi = mid
    d = candidates[lo]
    matching, _ = _match(costs, d)
    if matching is None:
        raise ValueError("no finite matching")
    _, hall = _match(costs, d, strict=True)
    return {"sup": str(_sup(left, right)), "distance": str(d),
            "matching": matching, "hall": hall}


def verify(left, right, bars_left, bars_right, cert):
    """Verify optimality by counting neighbors, without a matching search.

    Both barcodes must already be verified against their respective cells.
    """
    if type(cert) is not dict or set(cert) != {"sup", "distance", "matching", "hall"}:
        raise ValueError("stability fields")
    sup = _sup(left, right)
    if cert["sup"] != str(sup):
        raise ValueError("incorrect sup norm")
    costs = _costs(bars_left, bars_right)
    n = len(costs)
    match, hall = cert["matching"], cert["hall"]
    for indices in (match, hall):
        if (type(indices) is not list or any(type(i) is not int or not 0 <= i < n for i in indices)
                or len(indices) != len(set(indices))):
            raise ValueError("invalid matching or obstruction indices")
    if len(match) != n:
        raise ValueError("incomplete matching")
    edge_costs = [costs[i][j] for i, j in enumerate(match)]
    if None in edge_costs:
        raise ValueError("incompatible intervals")
    d = max(edge_costs, default=0)
    if cert["distance"] != str(d) or d > sup:
        raise ValueError("bottleneck distance or stability bound")
    neighbors = {j for i in hall for j, cost in enumerate(costs[i])
                 if cost is not None and cost < d}
    if n and len(neighbors) >= len(hall):
        raise ValueError("missing Hall obstruction below claimed distance")
