"""Sparse Q[x, exp(Q-linear forms)] and exact argument-relation certificates."""

import ast
from fractions import Fraction as Q
from math import gcd, lcm


def dot(a, b):
    return sum((x * y for x, y in zip(a, b, strict=True)), Q(0))


def unit(n, i):
    return tuple(int(j == i) for j in range(n))


def add(a, b):
    return tuple(x + y for x, y in zip(a, b, strict=True))


def rref(rows):
    """Return pivot -> normalized row. All operations take place over Q."""
    pivots = {}
    for row in rows:
        v = list(map(Q, row))
        for i, w in pivots.items():
            if v[i]:
                v = [a - v[i] * b for a, b in zip(v, w, strict=True)]
        if not any(v):
            continue
        j = next(i for i, a in enumerate(v) if a)
        v = [a / v[j] for a in v]
        for i, w in pivots.items():
            if w[j]:
                pivots[i] = [a - w[j] * b for a, b in zip(w, v)]
        pivots[j] = v
    return pivots


def kernel(rows, n):
    pivots = rref(rows)
    return [tuple(-pivots[i][j] if i in pivots else int(i == j) for i in range(n))
            for j in range(n) if j not in pivots]


def scale(poly, c):
    return {m: a * c for m, a in poly.items()} if c else {}


def plus(a, b):
    out = a.copy()
    for m, c in b.items():
        out[m] = out.get(m, 0) + c
        if not out[m]:
            del out[m]
    return out


def mul(a, b):
    out = {}
    for (p, k), c in a.items():
        for (r, s), d in b.items():
            key = add(p, r), add(k, s)
            out[key] = out.get(key, 0) + c * d
    return {m: c for m, c in out.items() if c}


def const(n, c):
    return {((0,) * n, (0,) * n): Q(c)} if c else {}


def parse(expression, n):
    """x0, e0 = exp(x0), ..., rational arithmetic and natural powers."""
    zero = (0,) * n

    def read(a):
        if isinstance(a, ast.Constant) and type(a.value) is int:
            return const(n, a.value)
        if isinstance(a, ast.Name) and a.id[0] in 'xe' and a.id[1:].isdigit():
            i = int(a.id[1:])
            if i >= n:
                raise ValueError("coordinate outside box")
            u = unit(n, i)
            return {(u, zero) if a.id[0] == 'x' else (zero, u): Q(1)}
        if isinstance(a, ast.UnaryOp) and isinstance(a.op, ast.USub):
            return scale(read(a.operand), -1)
        if isinstance(a, ast.BinOp):
            f = read(a.left)
            if isinstance(a.op, ast.Pow) and isinstance(a.right, ast.Constant):
                power = a.right.value
                if type(power) is not int or power < 0:
                    raise ValueError("expected natural power")
                result = const(n, 1)
                while power:
                    if power & 1:
                        result = mul(result, f)
                    power //= 2
                    if power:
                        f = mul(f, f)
                return result
            g = read(a.right)
            if isinstance(a.op, ast.Add):
                return plus(f, g)
            if isinstance(a.op, ast.Sub):
                return plus(f, scale(g, -1))
            if isinstance(a.op, ast.Mult):
                return mul(f, g)
            if isinstance(a.op, ast.Div) and set(g) == {(zero, zero)}:
                return scale(f, 1 / g[zero, zero])
        raise ValueError(f"invalid polynomial {expression!r}")

    return read(ast.parse(expression, mode="eval").body)


def derivative(poly, j):
    out = {}
    for (p, k), c in poly.items():
        if p[j]:
            q = list(p)
            q[j] -= 1
            out = plus(out, {(tuple(q), k): c * p[j]})
        if k[j]:
            out = plus(out, {(p, k): c * k[j]})
    return out


def substitute(f, columns):
    """Pull back by the nullspace chart x = B t (columns of B supplied)."""
    m = len(columns)
    out = {}
    for (p, k), c in f.items():
        term = {((0,) * m, tuple(dot(k, u) for u in columns)): c}
        for i, power in enumerate(p):
            if power:
                linear = {(unit(m, j), (0,) * m): u[i]
                          for j, u in enumerate(columns) if u[i]}
                for _ in range(power):
                    term = mul(term, linear)
        out = plus(out, term)
    return out


def factor_vectors(numbers):
    """GCD splitting gives independent, pairwise coprime log generators."""
    parts = {a for x in numbers for a in (x.numerator, x.denominator) if a > 1}
    while True:
        pair = next(((a, b, gcd(a, b)) for a in parts for b in parts
                     if a < b and gcd(a, b) > 1), None)
        if pair is None:
            break
        a, b, g = pair
        parts.difference_update((a, b))
        parts.update(t for t in (g, a // g, b // g) if t > 1)
    for base in sorted(parts):
        vector = []
        for x in numbers:
            a, b = x.numerator, x.denominator
            count = 0
            while a % base == 0:
                a //= base
                count += 1
            while b % base == 0:
                b //= base
                count -= 1
            vector.append(count)
        yield vector


def relations(equations, n):
    """Extract u.x=0 and exp(v.x)=c. Return consequences, never PSLQ guesses."""
    linear, logs, values, keep = [], [], [], []
    for f in equations:
        if f and all(sum(p) == 1 and not any(k) for p, k in f):
            linear.append([sum(c * p[i] for (p, _), c in f.items()) for i in range(n)])
        if len(f) == 2 and all(not any(p) for p, k in f):
            ((_, k), a), ((_, s), b) = f.items()
            if a * b < 0:
                v = tuple(x - y for x, y in zip(k, s))
                if len(rref(logs + [v])) > len(rref(logs)):
                    keep.append(f)
                logs.append(v)
                values.append(-b / a)
                continue
        keep.append(f)
    factors = list(factor_vectors(values))
    for row in kernel(factors, len(logs)):
        linear.append([dot(row, v) for v in zip(*logs)])
    pivots = rref(linear)
    rows = []
    for i in sorted(pivots):
        v = pivots[i]
        denominator = lcm(*(x.denominator for x in v))
        rows.append(tuple(int(x * denominator) for x in v))
    # A left-kernel vector of the log arguments must annihilate
    # the valuation columns too. Otherwise even the real log system
    # is inconsistent. On consistency only independent rows are needed.
    consistent = len(rref([*zip(*logs), *factors])) == len(rref(logs))
    return rows, len(rref(factors)), keep if consistent else [const(n, 1)]


def independent_equations(polys):
    """Preserve the input rows selected as a basis of the polynomial row space."""
    pivots = {}
    for f in polys:
        g = f
        for m, p in pivots.items():
            if m in g:
                g = plus(g, scale(p, -g[m]))
        if g:
            m = next(iter(g))
            pivots[m] = scale(g, 1 / g[m])
            yield f


def binary_homogeneous_graph(equations):
    """Can we solve for both exponentials as homogeneous forms of equal degree?"""
    rows = {}
    for f in equations:
        exp_row = [Q(0), Q(0)]
        degrees = set()
        for (p, k), c in f.items():
            if not any(k):
                degrees.add(sum(p))
            elif not any(p) and sum(k) == 1:
                exp_row[k.index(1)] = c
            else:
                break
        else:
            if len(degrees) == 1 and 0 not in degrees:
                rows.setdefault(degrees.pop(), []).append(exp_row)
    return any(len(rref(group)) == 2 for group in rows.values())
