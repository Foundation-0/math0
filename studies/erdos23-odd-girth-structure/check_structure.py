#!/usr/bin/env python3
"""Rational arithmetic from Uniform.md and checks of the combinatorial reductions.

The finite graph examples exercise the construction. They do not certify
theorems for all weights or all graphs.
"""

from fractions import Fraction as Q
from itertools import combinations, product


def require(test, explanation):
    if not test:
        raise ValueError(explanation)


def constants():
    # The series is a lower bound for the natural logarithm.
    h, c, z = Q(7, 10), Q(13, 200), Q(169, 250)
    a = Q(11, 7) - c - h/2 - (h/2)**3/6
    u, v = Q(1873, 100), Q(936, 1000)
    require(u*u < 351 and v*v < (1-c)/(1+c), "radical lower bounds")
    require((20+u)*v/7 > (1+z)/(1-z) == Q(419, 81), "log argument")
    require(2*h*sum(z**n/n for n in range(1, 14, 2)) > a, "log series")
    require(1-3*c-h*a == Q(241, 480000), "J minimum")
    require(246023*(22+33+Q(200, 22)) < 16_000_000, "k=5 rounding")
    print("analytic scalar comparisons pass, final margin", 1-3*c-h*a)


def profile(k):
    # Generate the layers from edge counts rather than the formula for x.
    n = 100*(2*k+1)
    r = (k-1)//2
    y = [1, 198] + [75]*(r-1) + [101]*(k-1-r)
    x = [1] + [u+v for u, v in zip(y, y[1:])]
    x.append(n-sum(x))
    terminal = 199*(x[-1]-y[-1])
    require(0 <= 2*terminal <= x[-1]**2 and terminal % 2 == 0, "terminal")
    s = 0
    for i in range(k):
        s += x[i]
        require(x[i]*x[i+1] >= 199*y[i], "capacity")
        require(n*n*199*y[i] > 20000*s*(2*n-s), "sharp test must fail")


def circle(k, ell, weights):
    # Natural grid labelling of the Andrásfai graph.
    m = 2*k-1
    n = m*(ell-1)+2
    q = (k-1)*(ell-1)+1
    edges = [(i, j) for i in range(n) for j in range(i+1, n)
             if q <= j-i <= n-q]
    inv = pow(k-1, -1, m)
    slots = [(m*i//n*inv % m, m*i % n) for i in range(n)]
    require(len(set(t for _, t in slots)) == n, "distinct remainders")
    w = [weights(i) for i in range(n)]
    require(all(x > 0 for x in w), "positive weights")
    early = [0]*m
    late = [0]*m
    for a, i in zip(slots, w):
        late[(a[0]-1) % m] += i
    for t, i in sorted((t, i) for i, (_, t) in enumerate(slots)):
        j = slots[i][0]
        early[j] += w[i]
        late[(j-1) % m] -= w[i]
        if sum(a >= b for a, b in zip(early, late)) >= 5:
            break
    require(5 <= sum(a >= b for a, b in zip(early, late)) <= m-5, "vote balance")
    cells = [((j-(r > t)) % m, int(r > t)) for j, r in slots]
    for i, j in edges:
        (a, x), (b, y) = cells[i], cells[j]
        require((a == b and x != y) or
                (x == y and (a-b) % m in (1, m-1)), "prism embedding")

    # Directly evaluate actual graph edges under seam and one-cell flips.
    best = sum(w)**2
    for seam in range(m):
        for flip in [None] + list(product((seam, (seam-1) % m), (0, 1))):
            labels = [((j-seam) % m) % 2 ^ bit ^ ((j, bit) == flip)
                      for j, bit in cells]
            cost = sum(w[i]*w[j] for i, j in edges if labels[i] == labels[j])
            best = min(best, cost)
    require(best*(m+2)**2 <= sum(w)**2, "circular cut")
    if ell == 2 and len(set(w)) == 1:
        require(best*(m+2)**2 == sum(w)**2, "cycle sharpness")


def routing(length):
    """Build the weighted K5 subdivision in Packing.md and route every demand."""
    weights = [3, 1, 1, 1, 1]
    color = [0, 1, 1, 1, 1]
    paths = {}
    for a, b in combinations(range(5), 2):
        path = [a]
        for i in range(1, length):
            path.append(len(weights))
            weights.append(1 if a else 3)
            # Leave just the first edge of each noncentral path monochromatic.
            color.append(i % 2)
        paths[a, b] = list(zip(path, path[1:]+[b]))
    supplied = {}
    demands = []
    for edges in paths.values():
        for a, b in edges:
            if color[a] == color[b]:
                demands.append((a, b))
            else:
                supplied.setdefault(a, []).append(b)
                supplied.setdefault(b, []).append(a)
    require(len(demands) == 6 and len(supplied) == len(weights), "tree vertices")
    require(sum(map(len, supplied.values())) == 2*(len(weights)-1), "tree edges")
    loads = {}
    for a, b in demands:
        prev = {a: None}
        queue = [a]
        for v in queue:
            for w in supplied[v]:
                if w not in prev:
                    prev[w] = v
                    queue.append(w)
        require(len(prev) == len(weights), "connected supply")
        x = b
        while x != a:
            y = prev[x]
            edge = tuple(sorted((x, y)))
            loads[edge] = loads.get(edge, 0) + weights[a]*weights[b]
            require(loads[edge] <= weights[x]*weights[y], "routing capacity")
            x = y
    for costs, target in ((weights, 6), ([1]*len(weights), 4)):
        # An odd path with identically colored ends costs its cheapest edge.
        cheapest = {pair: min(costs[x]*costs[y] for x, y in edges)
                    for pair, edges in paths.items()}
        optimum = min(sum(c for (a, b), c in cheapest.items() if chi[a] == chi[b])
                      for chi in product((0, 1), repeat=5))
        require(optimum == target, "subdivision optimum")


def main():
    constants()
    for length in range(3, 30, 2):
        routing(length)
    print("14 weighted K5 routings and both cut optima pass")
    for k in range(6, 1001):
        profile(k)
    print("995 scalar profiles pass")
    count = 0
    for k, ell, weights in product(range(6, 23), range(2, 10),
                                   (lambda i: 1, lambda i: (17*i*i+29*i) % 41 + 1)):
        circle(k, ell, weights)
        count += 1
    print(count, "weighted circular examples pass")


if __name__ == "__main__":
    main()
