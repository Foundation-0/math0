"""Exact finite inequalities for the degree-five module comparison."""
from fractions import Fraction as Q
from itertools import combinations
from math import prod


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def supports(n):
    """Multisets of external-site supports with every row sum 6-n."""
    def visit(lo, left, columns):
        if not any(left):
            yield columns
            return
        for mask in range(lo, 1 << n):
            rest = tuple(t - ((mask >> i) & 1) for i, t in enumerate(left))
            if min(rest) >= 0:
                yield from visit(mask, rest, columns + (mask,))

    yield from visit(1, (6 - n,) * n, ())


def vertices(mask, n):
    return [i for i in range(n) if mask & (1 << i)]


def margin(alpha, bounds, conditional):
    """Upper bound on twice (sum over pairs - alpha * (1 + sum over singles))."""
    total = -2 * alpha
    for i, (low, high) in enumerate(bounds):
        coefficient = sum(v for j, v in enumerate(conditional[i]) if i != j) - 2 * alpha
        total += coefficient * (high if coefficient >= 0 else low)
    return total


def vacancy(r):
    return r / (1 + r)


def small_cliques(n, alpha):
    worst = None
    count = 0
    for cols in supports(n):
        count += 1
        sites = [set() for _ in range(n)]
        for k, col in enumerate(cols):
            for i in vertices(col, n):
                sites[i].add(k)
        q = [vacancy(Q(2 ** (4 - col.bit_count()))) for col in cols]

        def avoid(s):
            return prod(q[j] for j in s)

        bounds = [(Q(1, 2 ** (6 - n)), avoid(s)) for s in sites]
        conditional = [[avoid(t - s) for t in sites] for s in sites]
        score = margin(alpha, bounds, conditional)
        worst = score if worst is None else max(score, worst)
    require(worst < 0 and (1 + alpha) ** 4 <= 2 ** n, f"K{n} comparison")
    print(f"K{n} cases={count}, upper bound on doubled gap={worst}")


def partitions(total, cap=4):
    """Nondecreasing multiplicities of distinct sites."""
    if total == 0:
        yield ()
    for top in range(1, min(cap, total) + 1):
        for rest in partitions(total - top, top):
            yield rest + (top,)


A = Q(8, 9)


def site_graphs(mult):
    """All labeled simple graphs on the sites within the degree budgets."""
    pairs = list(combinations(range(len(mult)), 2))
    for mask in range(1 << len(pairs)):
        neighbors = [set() for _ in mult]
        for k in vertices(mask, len(pairs)):
            u, v = pairs[k]
            neighbors[u].add(v)
            neighbors[v].add(u)
        if all(len(s) + m <= 4 for s, m in zip(neighbors, mult)):
            yield neighbors


def site_bound(m, neighbors, y, forced=None):
    """Bound vacancy of site y, possibly given another site forced vacant."""
    if forced == y:
        return Q(1)
    b = 4 - m[y] - len(neighbors[y])
    factor = (1 + A ** (3 - int(forced is not None))) ** b
    if b == 3:
        factor = max(factor, Q(5))
    for z in neighbors[y]:
        if z != forced:
            r = 3 - m[z] - int(forced in neighbors[z])
            require(r >= 0, "negative degree")
            factor *= 1 + A ** r
    return vacancy(factor)


def five_clique():
    alpha = Q(1378, 1000)
    worst = None
    count = 0
    for m in partitions(5):
        sites = [s for s, number in enumerate(m) for _ in range(number)]
        for neighbors in site_graphs(m):
            count += 1
            bounds = [(Q(1, 2), site_bound(m, neighbors, y)) for y in sites]
            conditional = [[site_bound(m, neighbors, z, y) for z in sites] for y in sites]
            score = margin(alpha, bounds, conditional)
            worst = score if worst is None else max(score, worst)
    require(worst < 0 and (1 + alpha) ** 4 < 2 ** 5, "K5 comparison")
    print(f"K5 cases={count}, upper bound on doubled gap={worst}")


def constants():
    require(Q(4, 3) ** 4 < 4 and Q(11, 4) ** 4 < 64, "pointwise costs")
    require(3 <= (1 + A ** 3) * (1 + A ** 2), "adjacent pair")
    require(1 + 2 * Q(16, 17) ** 2 <= (1 + A ** 3) ** 2, "adjacent pair of full degree")
    require(5 <= (1 + A ** 3) ** 2 * (1 + A ** 2), "connected triple")
    require(4 + Q(16, 17) ** 2 <= (1 + A ** 3) ** 3, "connected triple of full degree")
    for g in (1, 2, 3):
        e = Q(5 - g, 2)
        ratios = (
            1 + g / (1 + Q(4 - g, 4)),
            1 + g / (1 + e),
            1 + g * (1 + e + Q(g - 1, 2)) / (1 + e + Q(4 - g, 4) * e),
        )
        limit = (1 + A ** 3) ** g if g < 3 else Q(5)
        require(max(ratios) <= limit, f"positive group of size {g}")
    require(1 + Q(2) / (1 + Q(1, 8)) <= (1 + A ** 3) ** 2, "K3 double")
    alpha = Q(1378, 1000)
    rate = Q(108, 1000)
    caps = [Q(33, 1000), Q(742, 10000), Q(104, 1000)]
    for m, cap in enumerate(caps, 1):
        rho = (1 + A**2) ** (3 - m)
        require((1 + A**3) ** (4 - m) >= rho, "unconditioned odds")
        coeff = m - 1 + (5 - m) * A - 2 * alpha
        require(0 < coeff < 1 + Q(m, 2), "monotone charge")
        upper = (5 - m) * A
        k = m * (coeff + upper) * rho / (
            2 * (1 + alpha) * (1 + Q(m, 2) + upper) * (1 + rho)**2
        )
        require(k <= cap, "vacancy charge")
    u = Q(1, 5)
    for parts in partitions(3):
        require(prod(1 + caps[m-1] * u for m in parts) <= 1 + rate * u, "shared site")
    for n, direct, second, cost in (
        (1, Q(2), Q(16, 17), Q(1)),
        (3, Q(9, 5), Q(12, 13), Q(3, 2)),
    ):
        d = direct / (1 + A ** 3)
        h = (1 + second / A) / 2
        require(1 <= d <= 1 + u and 1 <= h <= 1 + u, "factor interval")
        factor = (1 + rate * (d - 1)) * (1 + rate * (h - 1)) ** 3
        require((cost * factor ** (n * (6 - n))) ** 4 < 2 ** n,
                f"K{n} amortized switch")
    print("Local constants and amortized charges verified")


if __name__ == "__main__":
    constants()
    small_cliques(3, Q(1, 2))
    small_cliques(4, Q(1))
    five_clique()
