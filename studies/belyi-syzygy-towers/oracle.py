"""Independent cycle, valuation and ramification checks in exact arithmetic."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import gcd, isqrt


A = (2, 3, 3, 10)
B = (1, 5, 6, 6)
checks = Counter()


def check(label, actual, expected):
    if actual != expected:
        raise ValueError(f"{label}: {actual!r} != {expected!r}")
    checks[label] += 1


def reject(label, actual, false_claim):
    if actual == false_claim:
        raise ValueError(f"negative control accepted: {label}")
    checks["negative controls"] += 1


def partitions(n, lower=1):
    if n == 0:
        yield ()
    for part in range(lower, n + 1):
        for rest in partitions(n - part, part):
            yield (part,) + rest


def cycles(perm):
    if sorted(perm) != list(range(len(perm))):
        raise ValueError("not a permutation")
    lengths = []
    seen = set()
    for start in range(len(perm)):
        if start in seen:
            continue
        j, size = start, 0
        while j not in seen:
            seen.add(j)
            size += 1
            j = perm[j]
        lengths.append(size)
    return tuple(sorted(lengths))


@cache
def components(e, m):
    # Count orbits directly, without the divisor formula.
    return len(cycles([(j + m) % e for j in range(e)]))


def response(xs, m):
    return sum(components(e, m) for e in xs)


@cache
def order(m, e):
    # First strictly positive allowed valuation.
    return next(v for v in range(1, m + 1) if (v * e) % m == 0)


@cache
def cost(xs, m):
    return sum((Q(1, order(m, e)) for e in xs), Q())


def ram(xs):
    return sum(e - 1 for e in xs)


def excess(xs, m):
    return Q(sum(xs), m) - cost(xs, m)


def classify():
    primes = [p for p in range(2, 19) if all(p % d for d in range(2, isqrt(p) + 1))]
    expected = (1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385)
    collisions = []
    for degree, count in enumerate(expected, 1):
        fibres = list(partitions(degree))
        check("partition count", len(set(fibres)), count)
        groups = defaultdict(list)
        for xs in fibres:
            sig = [response(xs, 1)]
            for p in primes:
                q = 1
                while q <= degree:
                    delta = response(xs, q * p) - response(xs, q)
                    check("prime band", delta, q * (p - 1) * sum(e % (q * p) == 0 for e in xs))
                    sig.append(response(xs, q * p))
                    q *= p
            groups[tuple(sig)].append(xs)
            checks["partitions"] += 1
        for group in groups.values():
            if len(group) > 1:
                collisions.append((degree, sorted(group)))
            check("repair", len({response(xs, 6) for xs in group}), len(group))
    check("unique collision", collisions, [(18, sorted((A, B)))])
    for m in range(1, 361):
        check("mixed orders", response(A, m) - response(B, m),
              4 * ((m % 10 == 0) - (m % 6 == 0)))
    reject("single-prime data reconstruct", A, B)
    reject("order ten has the same orientation as six", response(A, 10) < response(B, 10), True)
    reject("two-prime response is additive", response(B, 6),
           response(B, 2) + response(B, 3) - len(B))
    reject("degree is dispensable", sum((1, 6)), sum((2, 3)))
    check("unequal degree alias", [response((1, 6), q) for q in (1, 2, 3, 4, 5, 9)],
          [response((2, 3), q) for q in (1, 2, 3, 4, 5, 9)])


def tower_checks():
    for m, e, f in product(range(1, 25), range(1, 17), range(1, 12)):
        check("residual composition", order(order(m, e), f), order(m, e * f))
        check("orbit to valuation", components(e, m) * order(m, e), m)
        for v in (0, 1, 2, m - 1, m, m + 1):
            check("divisibility", v % order(m, e) == 0, e * v % m == 0)
    for degree, d in product(range(1, 6), range(1, 5)):
        for xs in partitions(degree):
            for children in product(tuple(partitions(d)), repeat=len(xs)):
                pairs = tuple(zip(xs, children))
                zs = tuple(e * f for e, ys in pairs for f in ys)
                check("tower mass", sum(zs), degree * d)
                check("tower ramification", ram(zs), d * ram(xs) + sum(map(ram, children)))
                for m in (2, 3, 4, 6, 12):
                    check("tower weight", cost(zs, m),
                          sum(cost(ys, order(m, e)) for e, ys in pairs))
                    check("tower correction", excess(zs, m),
                          d * excess(xs, m) + sum(excess(ys, order(m, e)) for e, ys in pairs))
                    check("exact tower", excess(zs, m) == 0, all(m % j == 0 for j in zs))
    reject("omit multiplicity", ram((6,)), ram((2,)) + ram((3,)))
    reject("retain the original order at stage two", order(12, 6), order(12, 3))
    reject("divide by index without cancellation", order(6, 4), 6 // 4)
    reject("swap divisibility", excess((4,), 2), 0)
    reject("ignore the first correction", excess((6,), 2), excess((2,), order(2, 3)))


def genus_checks():
    # Solve the integer genus equation before testing any rational identity.
    for degree in range(1, 5):
        for orders in ((2, 3, 6), (2, 3, 7), (2, 2, 2, 2), (1, 4, 6, 10), (2,) * 5):
            for rows in product(tuple(partitions(degree)), repeat=len(orders)):
                fibres = tuple(zip(orders, rows))
                w = sum(cost(xs, m) for m, xs in fibres)
                reduced = sum(map(len, rows))
                r = sum(map(ram, rows))
                err = sum(excess(xs, m) for m, xs in fibres)
                bad = sum(e % m != 0 for m, xs in fibres for e in xs)
                exact = all(e == m for m, xs in fibres for e in xs)
                for h, outside in product(range(3), range(3)):
                    twice_g = 2 + degree * (2*h - 2) + r + outside
                    if twice_g < 0 or twice_g % 2:
                        continue
                    slope = degree * (2*h - 2 + len(rows))
                    base = slope - degree * sum(Q(1, m) for m in orders)
                    check("conservation", slope - w, reduced - w + twice_g - 2 - outside)
                    check("correction", slope - w, base + err)
                    check("quality", slope / w > 1, reduced - w + twice_g > 2 + outside)
                    check("exception inequality", base + outside <= twice_g - 2 + bad, True)
                    check("equality rigidity", base + outside == twice_g - 2 + bad, exact)
                    checks["genus profiles"] += 1
    # A double cover with four simple branch points and four order-two marks.
    check("sharp genus one", 2 * (4 - 2 - 4 * Q(1, 2)), 0)
    reject("omit source genus", 4 * cost((2,), 2), 2 * (4 - 2) + 2)
    reject("forget off-mark ramification", 3 * cost((1, 1), 1), 2 + 2)
    reject("charge infinity twice", 3 * cost((1,), 1), 4 * cost((1,), 1))


def tree_power(xs, t):
    # Label sheets in t blocks. The black permutation wraps by the base
    # permutation. Only the first block sees the white branch cycle.
    n = sum(xs)
    base = []
    ends = []
    for size in xs:
        start = len(base)
        base.extend(range(start + 1, start + size))
        base.append(start)
        ends.append(len(base) - 1)
    black = list(range(n, n*t)) + base
    white = list(range(n*t))
    for i, end in enumerate(ends):
        white[end] = ends[(i + 1) % len(ends)]
    joint = [black[white[i]] for i in range(n*t)]
    return cycles(black), cycles(white), cycles(joint)


def power_checks():
    for t in range(1, 31):
        x, y = tree_power(A, t), tree_power(B, t)
        for base, lifted in ((A, x), (B, y)):
            check("connected cyclic lift", lifted,
                  (tuple(t * e for e in base), (1,) * (18*t - 4) + (4,), (18*t,)))
            check("genus zero", sum(map(ram, lifted)), 2 * 18*t - 2)
        for p, k in product((2, 3, 5, 7, 11, 13, 17, 19), range(8)):
            check("blind lift", response(x[0], p**k), response(y[0], p**k))
        for m in range(1, 12*t + 1):
            margins = tuple(18*t - cost(z[0], m) - cost(z[1], 1) - cost(z[2], 1) for z in (x, y))
            check("opposite strictness", (margins[0] > 0) != (margins[1] > 0), order(m, t) == 6)
            if order(m, t) == 6:
                check("exact signed gap", margins, (Q(1, 3), Q(-1, 3)))
            check("lifted response", response(x[0], m), gcd(t, m) * response(A, order(m, t)))
    reject("raw order six survives doubling", order(6, 2), 6)
    check("non-diagonal separation", order(6, 5), 6)
    reject("only the diagonal order separates", 6, 6 * 5)
    reject("constant signed gap for every mixed order", 2 - cost(A, 10), Q(1, 3))
    reject("count multiplicities as independent modes", response(A, 6), sum(A))


if __name__ == "__main__":
    classify()
    tower_checks()
    genus_checks()
    power_checks()
    for key in sorted(checks):
        print(key, checks[key])
    print("comparisons", sum(checks.values()) - checks["partitions"] - checks["genus profiles"])
