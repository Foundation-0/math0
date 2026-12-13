"""Integer polynomial operations and elementary graph invariants."""


class Invalid(ValueError):
    """A certificate failed a required check."""


def require(ok, message):
    if not ok:
        raise Invalid(message)


def components(n, edges, omit=None):
    labels = list(range(n))
    for u, v in edges:
        if omit in (u, v):
            continue
        a, b = labels[u], labels[v]
        if a != b:
            labels = [a if x == b else x for x in labels]
    return len(set(labels)) - (omit is not None)


def bridges(n, edges):
    c = components(n, edges)
    return [i for i in range(len(edges))
            if components(n, edges[:i] + edges[i+1:]) > c]


def degrees(n, edges):
    return sorted(sum((u == i) + (v == i) for u, v in edges) for i in range(n))


def evaluate(t, x, y):
    return sum(a * x**i * y**j for (i, j), a in t.items())


def value(p, k):
    return sum(a * k**i for i, a in enumerate(p))


def multiply(p, q):
    result = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            result[i+j] += a * b
    return result


def specialize(t, c, rank, nullity):
    """Restrict to each axis and substitute 1-k by polynomial Horner."""
    def transform(axis, degree, shift):
        p = [0]
        for power in range(degree, -1, -1):
            if p != [0]:
                p = multiply(p, [1, -1])
            p[0] += axis.get(power, 0)
        if p == [0]:
            return p
        return [0] * shift + [(-1)**degree * a for a in p]

    chi = transform({i: a for (i, j), a in t.items() if j == 0}, rank, c)
    phi = transform({j: a for (i, j), a in t.items() if i == 0}, nullity, 0)
    return chi, phi


def colour_errors(edges, labels):
    return sum(labels[u] == labels[v] for u, v in edges)


def flow_errors(n, edges, k, labels):
    out = [0] * n
    for (u, v), a in zip(edges, labels, strict=True):
        out[u] += a
        out[v] -= a
    return labels.count(0) + sum(b % k != 0 for b in out)
