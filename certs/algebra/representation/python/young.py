"""Integer certificates for symmetric groups up to degree eight."""

from bisect import bisect_left
from collections import Counter
from functools import cache
from itertools import permutations
from math import factorial, prod


def _divide(a, b):
    q, r = divmod(a, b)
    if r:
        raise ValueError("inexact symmetric group quotient")
    return q


def _partitions(n, limit):
    if n == 0:
        yield ()
    for k in range(min(n, limit), 0, -1):
        for tail in _partitions(n - k, k):
            yield (k,) + tail


def _cells(shape):
    return {(r, c) for r, width in enumerate(shape) for c in range(width)}


@cache
def _strips(shape, length):
    """Test each possible residual diagram for a connected, square-free strip."""
    outer = _cells(shape)
    strips = []
    for inner in _partitions(len(outer) - length, shape[0]):
        remaining = _cells(inner)
        if not remaining <= outer:
            continue
        strip = outer - remaining
        if any({(r + 1, c), (r, c + 1), (r + 1, c + 1)} <= strip
               for r, c in strip):
            continue
        reached = {min(strip)}
        stack = list(reached)
        while stack:
            r, c = stack.pop()
            for cell in ((r - 1, c), (r + 1, c), (r, c - 1), (r, c + 1)):
                if cell in strip and cell not in reached:
                    reached.add(cell)
                    stack.append(cell)
        if reached == strip:
            height = len({r for r, _ in strip}) - 1
            strips.append((inner, (-1) ** height))
    return tuple(strips)


@cache
def _mn(shape, cycles):
    if not cycles:
        return int(not shape)
    return sum(sign * _mn(inner, cycles[1:])
               for inner, sign in _strips(shape, cycles[0]))


def _character_table(emit, n, shapes, degrees, sizes):
    order = factorial(n)
    rows = [tuple(_mn(shape, cycle) for cycle in shapes) for shape in shapes]
    for i, row in enumerate(rows):
        if row[-1] != degrees[i]:
            raise ValueError("character degree and hook count disagree")
        emit("YCHAR", n, i, *row)
    columns = list(zip(*rows))
    for i, row in enumerate(rows):
        for j, other in enumerate(rows):
            target = order if i == j else 0
            if sum(w * a * b for w, a, b in zip(sizes, row, other)) != target:
                raise ValueError("symmetric group row orthogonality")
            dot = sum(a * b for a, b in zip(columns[i], columns[j]))
            if sizes[i] * dot != target:
                raise ValueError("symmetric group column orthogonality")

            product = [w * a * b for w, a, b in zip(sizes, row, other)]
            coeffs = [_divide(sum(x * y for x, y in zip(product, third)), order)
                      for third in rows]
            if min(coeffs) < 0:
                raise ValueError("negative Kronecker multiplicity")
            if sum(c * d for c, d in zip(coeffs, degrees)) != degrees[i] * degrees[j]:
                raise ValueError("tensor product dimension mismatch")
            emit("YKRON", n, i, j, *coeffs)


def _insert(word):
    p, q = [], []
    for time, value in enumerate(word, 1):
        for i, row in enumerate(p):
            j = bisect_left(row, value)
            if j == len(row):
                row.append(value)
                q[i].append(time)
                break
            value, row[j] = row[j], value
        else:
            p.append([value])
            q.append([time])
    return tuple(map(tuple, p)), tuple(map(tuple, q))


def _reverse_insert(p, q):
    p, q = list(map(list, p)), list(map(list, q))
    word = []
    for time in range(sum(map(len, q)), 0, -1):
        i = next(i for i, row in enumerate(q) if row and row[-1] == time)
        q[i].pop()
        value = p[i].pop()
        for row in reversed(p[:i]):
            j = bisect_left(row, value) - 1
            if j < 0:
                raise ValueError("invalid reverse bump")
            value, row[j] = row[j], value
        word.append(value)
    return tuple(reversed(word))


def _read_standard(tableau, shape):
    if tuple(map(len, tableau)) != shape:
        raise ValueError("wrong RSK shape")
    result = []
    for r, row in enumerate(tableau):
        for c, x in enumerate(row):
            if (c and x <= row[c - 1]) or (r and x <= tableau[r - 1][c]):
                raise ValueError("nonstandard RSK tableau")
            result.append(x)
    if sorted(result) != list(range(1, sum(shape) + 1)):
        raise ValueError("invalid tableau labels")
    return result


def _rsk(emit, shapes, degrees):
    labels = tuple(range(1, 7))
    seen = set()
    pairs, diagonal = Counter(), Counter()
    for rank, word in enumerate(permutations(labels)):
        p, q = _insert(word)
        shape = tuple(map(len, p))
        i = shapes.index(shape)
        contents = _read_standard(p, shape) + _read_standard(q, shape)
        if (p, q) in seen or _reverse_insert(p, q) != word:
            raise ValueError("RSK failed to invert uniquely")
        seen.add((p, q))
        pairs[i] += 1
        inverse = tuple(word.index(x) + 1 for x in labels)
        if _insert(inverse) != (q, p) or (word == inverse) != (p == q):
            raise ValueError("RSK transpose or involution mismatch")
        if p == q:
            diagonal[i] += 1
        emit("YRSK", rank, i, *word, *contents)
    for i, d in enumerate(degrees):
        if pairs[i] != d * d or diagonal[i] != d:
            raise ValueError("RSK shape multiplicity mismatch")


def young(emit):
    """Emit one block of hook, character and tensor witnesses for each n."""
    for n in range(1, 9):
        order = factorial(n)
        shapes = tuple(_partitions(n, n))
        degrees, sizes = [], []
        for i, shape in enumerate(shapes):
            cells = _cells(shape)
            hooks = [shape[r] - c + sum((k, c) in cells for k in range(r + 1, n))
                     for r, c in sorted(cells)]
            degree = _divide(order, prod(hooks))
            if degree <= 0:
                raise ValueError("nonpositive hook degree")
            degrees.append(degree)
            z = prod(k ** m * factorial(m) for k, m in Counter(shape).items())
            sizes.append(_divide(order, z))
            emit("YHOOK", n, i, len(shape), *shape, *hooks, degree, sizes[-1])

        if sum(sizes) != order or sum(d * d for d in degrees) != order:
            raise ValueError("class sizes or Plancherel identity")
        involutions = sum(all(w[w[i]] == i for i in range(n))
                          for w in permutations(range(n)))
        if sum(degrees) != involutions:
            raise ValueError("involution sum mismatch")
        emit("YSUM", n, len(shapes), order, involutions)
        _character_table(emit, n, shapes, degrees, sizes)
        if n == 6:
            _rsk(emit, shapes, degrees)
