"""Exact Dantzig pivots on a specified scaling of the deformed cube."""

from fractions import Fraction

from .core import require


EPS = Fraction(1, 4)


def _dot(a, b):
    require(len(a) == len(b), "vector length")
    return sum(x * y for x, y in zip(a, b))


def _scaled(values, scale):
    scaled = [scale * v for v in values]
    require(all(v.denominator == 1 for v in scaled), "inexact denominator")
    return [v.numerator for v in scaled]


def _standard_form(d):
    """z=(lower slacks, upper slacks), each pair scaled by 8**i (zero based)."""
    rows = []
    cost = [0] * (2 * d)
    for i in range(d):
        # cost currently represents 8**(i-1) times the previous coordinate.
        row = [4 * v for v in cost]
        row[i] = row[d + i] = 1
        rows.append(row + [8**i])
        cost = [2 * v for v in cost]
        cost[i] = 1
    return rows, cost


def _vertex(table, basis, original, cost):
    """Verify the dictionary and map its basic solution to the rational cube."""
    d = len(basis)
    z = [0] * (2 * d)
    x = []
    mask = 0
    previous = 0
    for i, basic in enumerate(basis):
        require(basic in (i, d + i), "basis pair")
        require(table[i][-1] > 0, "degenerate basis")
        z[basic] = table[i][-1]
        if basic == i:
            mask |= 1 << i
        # Cross-multiply the entire dictionary by the original basis B.
        require(all(table[i][k] == int(i == j) for j, k in enumerate(basis)),
                "basis identity")
        for j, value in enumerate(original[i]):
            require(sum(original[i][k] * table[h][j] for h, k in enumerate(basis))
                    == value, "dictionary reconstruction")

        lo = EPS * previous
        hi = 1 - lo
        xi = lo + Fraction(z[i], 8**i)
        require(lo < hi and lo <= xi <= hi, "original feasibility")
        require((hi - xi) * 8**i == z[d + i], "upper slack")
        x.append(xi)
        previous = xi
    require(_dot(z, cost) == x[-1] * 8**(d - 1), "objective scaling")
    return mask, x, z


def _pivot(table, basis, enter, reduced):
    """Use the unique minimum positive ratio. Return the full entering column."""
    column = [row[enter] for row in table]
    ratios = sorted((Fraction(row[-1], a), i)
                    for i, (row, a) in enumerate(zip(table, column)) if a > 0)
    require(ratios and reduced[enter] > 0, "bounded improving direction")
    length, i = ratios[0]
    require(len(ratios) == 1 or length < ratios[1][0], "ratio tie")
    leave = basis[i]
    require(leave % len(table) == enter % len(table), "adjacent pair")
    # Every complementary basis is unit lower triangular in row order.
    require(column[i] == 1 and length.denominator == 1, "unit pivot")
    for j, a in enumerate(column):
        if j != i:
            table[j] = [v - a * w for v, w in zip(table[j], table[i])]
    basis[i] = enter
    return enter, leave, int(length), int(length) * reduced[enter], *column


def _dual(d, x, multipliers, original, cost, emit, prefix):
    """Check both standard-form and unscaled inequality certificates."""
    bound = sum(m * row[-1] for m, row in zip(multipliers, original))
    require(all(m >= 0 for m in multipliers), "dual sign")
    require(all(_dot(multipliers, col) >= c for col, c in zip(zip(*original), cost)),
            "dual infeasibility")
    gap = bound - x[-1] * 8**(d - 1)
    require(gap == 0, "scaled dual gap")
    emit(prefix + ".standard_dual", *multipliers, bound, gap.numerator)

    # Original rows are eps*x[i-1] - x[i] <= 0 and eps*x[i-1] + x[i] <= 1.
    lower = [EPS**(d - 1 - i) for i in range(d - 1)] + [0]
    upper = [0] * (d - 1) + [1]
    require(all(m >= 0 for m in lower + upper), "negative Farkas weight")
    for i in range(d):
        weight = upper[i] - lower[i]
        if i + 1 < d:
            weight += EPS * (upper[i + 1] + lower[i + 1])
        require(weight == int(i == d - 1), "Farkas identity")
    require(sum(upper) == x[-1] == 1, "original dual gap")
    scale = 4**(d - 1)
    emit(prefix + ".dual", *_scaled(lower + upper, scale), scale)


def _walk(d, emit):
    prefix = f"lp.d{d}"
    original, cost = _standard_form(d)
    scale = 8**(d - 1)
    for i, row in enumerate(original):
        emit(f"{prefix}.row.{i}", *row)
    emit(prefix + ".objective", *cost, scale)

    table = [row[:] for row in original]
    basis = list(range(d, 2 * d))
    seen = set()
    expected_value = 0
    jump_target = None
    for step in range(1 << d):
        mask, x, z = _vertex(table, basis, original, cost)
        require(mask not in seen and mask == step ^ (step >> 1), "Gray order")
        seen.add(mask)
        require(x[-1] * scale == expected_value, "objective after pivot")
        emit(f"{prefix}.vertex.{step}", mask, *_scaled(x, scale), *z)

        basic_cost = [cost[k] for k in basis]
        reduced = [c - _dot(basic_cost, col) for c, col in zip(cost, zip(*table))]
        # Slack columns of the dictionary are B^{-1}.
        multipliers = [_dot(basic_cost, [row[d + j] for row in table]) for j in range(d)]
        for r, c, col in zip(reduced, cost, zip(*original)):
            require(r == c - _dot(multipliers, col), "reduced cost")
        emit(f"{prefix}.reduced.{step}", *reduced)

        best = max(reduced)
        if best <= 0:
            require(seen == set(range(1 << d)), "incomplete walk")
            require(x == jump_target and mask == 1 << (d - 1), "jump endpoint")
            _dual(d, x, multipliers, original, cost, emit, prefix)
            emit(prefix + ".summary", len(seen), step, 1, EPS.numerator, EPS.denominator)
            return
        require(reduced.count(best) == 1, "Dantzig tie")
        enter = reduced.index(best)
        if step == 0:
            jump_table, jump_basis = table[:], basis[:]
            require(enter != d - 1, "alternate direction")
            jump = _pivot(jump_table, jump_basis, d - 1, reduced)
            _, jump_target, _ = _vertex(jump_table, jump_basis, original, cost)
            require(jump_target[-1] == 1 and jump[3] == scale, "one-pivot optimum")
            emit(prefix + ".jump", *jump)
        pivot = _pivot(table, basis, enter, reduced)
        require(pivot[3] > 0, "strict increase")
        expected_value += pivot[3]
        emit(f"{prefix}.pivot.{step}", *pivot)
    require(False, "missing optimum")


def certify(emit):
    for d in range(3, 7):
        _walk(d, emit)
