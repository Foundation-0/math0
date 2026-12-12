"""Finite simplicial complexes and acyclic matchings, with ordinary H_0."""

from collections import deque
from fractions import Fraction
from itertools import combinations


def require(condition, message):
    if not condition:
        raise ValueError(message)


def rank(columns, mod_two=False):
    """Sparse column elimination over Q or F_2. Empty matrices have rank zero."""
    basis = {}
    for vector in columns:
        col = {i: x % 2 if mod_two else Fraction(x) for i, x in vector.items()}
        col = {i: x for i, x in col.items() if x}
        while col:
            j = min(col)
            if j not in basis:
                basis[j] = col if mod_two else {i: x / col[j] for i, x in col.items()}
                break
            scale = col[j]
            for i, x in basis[j].items():
                value = col.get(i, 0) - scale * x
                if mod_two:
                    value %= 2
                if value:
                    col[i] = value
                else:
                    col.pop(i, None)
    return len(basis)


def euler(vector):
    return sum(vector[::2]) - sum(vector[1::2])


def inequalities(counts, betti):
    """Return the alternating partial sums, including the last equality."""
    require(len(counts) == len(betti), "wrong dimension")
    partial = []
    value = 0
    for c, b in zip(counts, betti):
        require(c >= b >= 0, "weak Morse bound")
        value = c - b - value
        require(value >= 0, "strong Morse bound")
        partial.append(value)
    require(value == 0, "critical Euler sum")
    return partial


class Complex:
    """Take the non-empty downward closure and orient by increasing labels."""

    def __init__(self, facets):
        simplices = set()
        for facet in facets:
            face = tuple(facet)
            require(face and all(type(v) is int and v >= 0 for v in face)
                    and tuple(sorted(set(face))) == face, "bad simplex")
            for size in range(1, len(face) + 1):
                simplices.update(combinations(face, size))
        require(simplices, "empty complex")
        self.cells = sorted(simplices, key=lambda s: (len(s), s))
        self.index = {s: i for i, s in enumerate(self.cells)}
        self.ids = range(len(self.cells))
        self.degree = [len(s) - 1 for s in self.cells]
        self.levels = range(1 + max(self.degree))
        self.f = self.counts(self.ids)
        self.d = {i: {} for i in self.ids}
        self.covers = []
        for b, s in enumerate(self.cells):
            if len(s) > 1:
                for j in range(len(s)):
                    a = self.index[s[:j] + s[j+1:]]
                    self.d[b][a] = (-1)**j
                    self.covers.append((a, b))

    def counts(self, subset):
        counts = [0] * len(self.levels)
        for i in subset:
            counts[self.degree[i]] += 1
        return counts

    def homology(self, boundary, mod_two=False):
        f = self.counts(boundary)
        ranks = [rank((boundary[i] for i in boundary if self.degree[i] == p), mod_two)
                 for p in self.levels] + [0]
        b = [f[p] - ranks[p] - ranks[p+1] for p in self.levels]
        require(min(b) >= 0 and euler(f) == euler(b) == euler(self.f), "Euler or Betti")
        return {"ranks": ranks[:-1], "betti": b}

    def pairs(self, matching):
        return sorted((self.index[tuple(a)], self.index[tuple(b)]) for a, b in matching)

    def partners(self, pairs):
        """Check local axioms only. The unmatched sentinel is outside self.ids."""
        mate = [-1] * len(self.cells)
        for a, b in pairs:
            require(type(a) is int and type(b) is int and b in self.ids
                    and a in self.d[b], "non-cover")
            require(mate[a] == mate[b] == -1, "reused cell")
            mate[a], mate[b] = b, a
        return mate

    def graph(self, mate):
        edges = [[] for _ in self.ids]
        for a, b in self.covers:
            if mate[a] == b:
                edges[a].append(b)
            else:
                edges[b].append(a)
        return edges

    def classify(self, mate):
        """Return either a topological order or an explicit directed cycle."""
        edges = self.graph(mate)
        indegree = [0] * len(edges)
        for dst in edges:
            for y in dst:
                indegree[y] += 1
        queue = deque(i for i in self.ids if indegree[i] == 0)
        order = []
        while queue:
            x = queue.popleft()
            order.append(x)
            for y in edges[x]:
                indegree[y] -= 1
                if not indegree[y]:
                    queue.append(y)
        if len(order) == len(edges):
            return order, []
        # Every remaining vertex has a predecessor in the remainder.
        pred = {y: x for x in self.ids if indegree[x] for y in edges[x]}
        chain = []
        x = min(pred)
        while x not in chain:
            chain.append(x)
            x = pred[x]
        return [], [x] + chain[chain.index(x):][::-1]

    def paths(self, mate):
        """Yield all alternating paths from critical cells, and their signs.

        Call on acyclic fields. A direct critical incidence is one path.
        """
        for start in self.ids:
            if mate[start] != -1 or not self.degree[start]:
                continue
            stack = [([start], 1)]
            while stack:
                prefix, sign = stack.pop()
                b = prefix[-1]
                for a, coefficient in self.d[b].items():
                    if mate[a] == -1:
                        yield prefix + [a], sign * coefficient
                    elif mate[a] > a and mate[a] != b:
                        c = mate[a]
                        require(c not in prefix, "closed path")
                        stack.append((prefix + [a, c], -sign * coefficient * self.d[c][a]))

    def reverse(self, pairs, path):
        """Flip an alternating path, even if the result would be cyclic."""
        mate = self.partners(pairs)
        require(len(path) >= 2 and len(path) % 2 == 0 and len(set(path)) == len(path)
                and all(type(x) is int and x in self.ids for x in path), "bad path")
        require(mate[path[0]] == mate[path[-1]] == -1, "non-critical endpoint")
        revised = set(pairs)
        for i in range(0, len(path), 2):
            b, a = path[i:i+2]
            require(a in self.d[b], "bad downward step")
            if i:
                require((path[i-1], b) in revised, "bad upward step")
                revised.remove((path[i-1], b))
            revised.add((a, b))
        self.partners(revised)
        return sorted(revised)

    def cancel(self, pairs, beta, alpha):
        """Require uniqueness for these endpoints before reversing the path."""
        mate = self.partners(pairs)
        require(not self.classify(mate)[1], "cyclic input")
        paths = [p for p, _ in self.paths(mate) if (p[0], p[-1]) == (beta, alpha)]
        require(len(paths) == 1, "expected one gradient path")
        new = self.reverse(pairs, paths[0])
        after = self.partners(new)
        require(not self.classify(after)[1], "cyclic result")
        before_critical = {i for i in self.ids if mate[i] == -1}
        remaining = {i for i in self.ids if after[i] == -1}
        require(remaining == before_critical - {alpha, beta}, "incorrect cancellation")
        return new, paths[0]
