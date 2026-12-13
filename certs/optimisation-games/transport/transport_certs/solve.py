"""Construct transport and permutation witnesses over the rationals."""

from fractions import Fraction


def _vector(values):
    if not isinstance(values, (list, tuple)) or not values:
        raise ValueError("expected a nonempty vector")
    if any(type(x) not in (int, Fraction) for x in values):
        raise ValueError("entries must be integers or fractions")
    return [Fraction(x) for x in values]


def _matrix(values, m, n):
    if not isinstance(values, (list, tuple)) or len(values) != m:
        raise ValueError("wrong number of rows")
    rows = [_vector(row) for row in values]
    if any(len(row) != n for row in rows):
        raise ValueError("wrong number of columns")
    return rows


def _probability(values):
    mass = _vector(values)
    if min(mass) < 0 or sum(mass) != 1:
        raise ValueError("expected nonnegative masses summing to one")
    return mass


def quantile(mu, nu):
    """Couple sorted atoms in order by intersecting cumulative mass intervals."""
    supply, demand = _probability(mu), _probability(nu)
    m, n = len(supply), len(demand)
    plan = [[Fraction(0)] * n for _ in range(m)]
    i = j = 0
    while i < m and j < n:
        amount = min(supply[i], demand[j])
        plan[i][j] = amount
        supply[i] -= amount
        demand[j] -= amount
        if not supply[i]:
            i += 1
        if not demand[j]:
            j += 1
    return plan


def _augment(root, supply, demand, cost, plan, f, g):
    """Grow a tree of tight edges, then push mass along its alternating path."""
    row_parent = {root: None}
    col_parent = {}
    while True:
        # Every positive arc into the tree already starts in the tree.
        # Raising f on its rows and lowering g on its columns therefore
        # preserves support equalities, even when some slacks are zero.
        delta, i, j = min(
            (cost[a][b] - f[a] - g[b], a, b)
            for a in row_parent
            for b in range(len(demand))
            if b not in col_parent
        )
        for a in row_parent:
            f[a] += delta
        for b in col_parent:
            g[b] -= delta
        col_parent[j] = i
        if demand[j]:
            break
        for a, row in enumerate(plan):
            if row[j]:
                row_parent.setdefault(a, j)

    target = j
    amount = min(supply[root], demand[target])
    path = []
    while j is not None:
        i = col_parent[j]
        previous = row_parent[i]
        if previous is not None:
            amount = min(amount, plan[i][previous])
        path.append((i, j, previous))
        j = previous

    for i, j, previous in path:
        plan[i][j] += amount
        if previous is not None:
            plan[i][previous] -= amount
    supply[root] -= amount
    demand[target] -= amount


def solve(mu, nu, cost):
    """Return an optimal coupling and dual vectors (plan, f, g).

    Costs can be signed and rectangular. Each augmentation satisfies more
    mass while preserving dual feasibility and equality on the support.
    Every amount is a positive multiple of the common mass unit obtained
    by clearing denominators, so the algorithm terminates.
    """
    supply, demand = _probability(mu), _probability(nu)
    m, n = len(supply), len(demand)
    cost = _matrix(cost, m, n)
    plan = [[Fraction(0)] * n for _ in range(m)]
    f, g = [min(row) for row in cost], [Fraction(0)] * n
    for root in range(m):
        while supply[root]:
            _augment(root, supply, demand, cost, plan, f, g)
    return plan, f, g


def _matching(residual):
    """Find a positive perfect matching by augmenting one row at a time."""
    n = len(residual)
    owner = [None] * n

    def place(i, seen):
        for j, mass in enumerate(residual[i]):
            if not mass or j in seen:
                continue
            seen.add(j)
            if owner[j] is None or place(owner[j], seen):
                owner[j] = i
                return True
        return False

    for i in range(n):
        if not place(i, set()):
            raise RuntimeError("positive support has no perfect matching")
    permutation = [None] * n
    for j, i in enumerate(owner):
        permutation[i] = j
    return tuple(permutation)


def decompose(matrix):
    """Return (positive weight, zero-based permutation) pairs for orders 3–8.

    The residual has constant row and column sum, so Hall's condition holds
    until that sum reaches zero. Each nonfinal step removes a supported
    coordinate, passing to a proper face after normalization. The dimension
    bound thus permits at most (n - 1)**2 + 1 terms.
    """
    if not isinstance(matrix, (tuple, list)) or not 3 <= len(matrix) <= 8:
        raise ValueError("expected a matrix of order 3 through 8")
    n = len(matrix)
    residual = _matrix(matrix, n, n)
    if any(min(row) < 0 or sum(row) != 1 for row in residual):
        raise ValueError("rows must be probability vectors")
    if any(sum(column) != 1 for column in zip(*residual)):
        raise ValueError("columns must sum to one")

    terms = []
    remaining = Fraction(1)
    while remaining:
        permutation = _matching(residual)
        weight = min(residual[i][j] for i, j in enumerate(permutation))
        for i, j in enumerate(permutation):
            residual[i][j] -= weight
        terms.append((weight, permutation))
        remaining -= weight
    return terms
