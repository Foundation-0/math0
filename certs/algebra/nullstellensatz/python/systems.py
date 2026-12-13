"""Root-of-unity encodings, their dual obstructions, and polynomial systems."""

from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product

from core import (Poly, check, coefficient, const, fmt, modulus, nat, nvars,
                  parse, ring, var)


def cycle(k):
    return [(i, (i + 1) % k) for i in range(k)]


def diamond(a, b, c, d):
    return [(a, c), (a, d), (b, c), (b, d), (c, d)]


# Arity, number of colors, edges, characteristic, cofactor degree (0 for SAT).
GRAPHS = {
    "k4": (4, 3, list(combinations(range(4), 2)), 0, 4),
    "w5": (6, 3, cycle(5) + [(i, 5) for i in range(5)], 0, 4),
    "moser": (7, 3, diamond(0, 1, 2, 3) + diamond(0, 4, 5, 6) + [(1, 4)], 0, 4),
    "k4_f2": (4, 3, list(combinations(range(4), 2)), 2, 1),
    **{f"c{k}": (k, 2, cycle(k), 0, 1) for k in (3, 5, 7)},
    "c6": (6, 3, cycle(6), 0, 0),
    "petersen": (10, 3, cycle(5) + [(i, i + 5) for i in range(5)]
                 + [(i + 5, (i + 2) % 5 + 5) for i in range(5)], 0, 0),
    "k33": (6, 3, list(product(range(3), range(3, 6))), 0, 0),
}


def generators(k, edges):
    x = [var(i) for i in range(nvars())]
    vertices = [v**k - 1 for v in x]
    return vertices + [sum(x[a]**j * x[b]**(k - 1 - j) for j in range(k))
                       for a, b in edges]


def monomials(d):
    for t in range(d + 1):
        for indices in combinations_with_replacement(range(nvars()), t):
            yield tuple(indices.count(i) for i in range(nvars()))


def reduce_roots(poly, k):
    """Lift a quotient-ring equality by recording every x_i^k -> 1."""
    remainder = {}
    quotients = [{} for _ in range(nvars())]
    for exp, c in poly.items():
        e = list(exp)
        for i, q in enumerate(quotients):
            while e[i] >= k:
                e[i] -= k
                q[tuple(e)] = q.get(tuple(e), 0) + c
        remainder[tuple(e)] = remainder.get(tuple(e), 0) + c
    return Poly(remainder), [Poly(q) for q in quotients]


def accumulate(row, other, factor):
    for j, v in other.items():
        w = coefficient(row.get(j, 0) + factor * v)
        if w:
            row[j] = w
        else:
            row.pop(j, None)


def solve(f, k, d):
    # Column echelon form modulo the vertex equations. Only columns of
    # weight 0 mod k contribute to the constant term in this grading.
    basis = {}
    edges = f[nvars():]
    for e in monomials(d):
        if sum(e) % k != 1 or max(e) >= k:
            continue
        for i, edge in enumerate(edges):
            col = dict(reduce_roots(Poly({e: 1}) * edge, k)[0])
            rep = {(i, e): Fraction(1)}
            while col:
                top = max(col)
                if top not in basis:
                    basis[top] = col, rep
                    break
                row, r = basis[top]
                a = coefficient(-col[top] / row[top])
                accumulate(col, row, a)
                accumulate(rep, r, a)
            if col and not any(top):
                q = [{} for _ in edges]
                for (j, exp), v in rep.items():
                    q[j][exp] = coefficient(v / col[top])
                cofs = list(map(Poly, q))
                rest = 1 - sum(a * b for a, b in zip(cofs, edges))
                rem, lift = reduce_roots(rest, k)
                check(not rem, "failed lift")
                return lift + cofs
    raise ValueError("degree insufficient")


def dual(d):
    z = const(1)
    if d == 4:
        for e in monomials(3):
            if sum(e) == 3 and max(e) < 3:
                z[e] = Fraction(-1, 2) if max(e) == 2 else Fraction(1)
    return z


def lower_bound(functional, k, d, edges):
    # Work in the quotient by the vertex polynomials. Its monomials have
    # exponents below k, so every multiple of a vertex equation maps to 0.
    check(functional.get((0,) * nvars()) == 1 and
          all(max(e) < k for e in functional), "dual normalization")
    for e in monomials(d - 1):
        for edge in edges:
            value = 0
            for b, c in edge.items():
                residue = tuple((x + y) % k for x, y in zip(e, b))
                value += c * functional.get(residue, 0)
            check(coefficient(value) == 0, "dual obstruction")


def evaluate_colors(colors, f):
    # omega^0 = 1, omega^1 = omega, omega^2 = -1-omega.
    for polynomial in f:
        coeffs = [0, 0, 0]
        for e, c in polynomial.items():
            coeffs[sum(i * j for i, j in zip(e, colors)) % 3] += c
        check(coeffs[0] == coeffs[1] == coeffs[2], "color witness")


def nonlinear(name):
    x, y = var(0), var(1)
    if name == "hyperbola_axis":
        return [x*y - 1, x], [const(-1), y]
    z = var(2)
    if name == "circle_isotropic":
        # z is a square root of -1, hence x = zy is isotropic.
        return [x*x + y*y - 1, x - z*y, z*z + 1], [const(-1), x + z*y, y*y]
    if name == "twisted_patch":
        # [s^3:s^2 t:s t^2:t^3] in the open set s^2 t != 0.
        return [x*y - 1, z - y*y, z], [-x*y-1, -x*x, x*x]
    if name == "skew_conics":
        # A parabola in z=0 and a hyperbola in z=y-x+1.
        half = Fraction(1, 2)
        return [y-x*x, z, x*y-1, z-y+x-1], [
            const(-half), half*(x+1), const(-half), -half*(x+1)]
    check(name == "twisted_skew", "unknown system")
    return [y - x*x, z - x**3, y - x, z - x - 1], [-x-1, const(1), x+1, const(-1)]


def radical(m):
    x, y = var(0), var(1)
    return [y - x*x, x**m], x + y


def row(label, values):
    return label + " " + " ".join(map(fmt, values))


def generate():
    for name, (n, k, edges, p, d) in GRAPHS.items():
        ring(n, p)
        f = generators(k, edges)
        lines = [row("system", f)]
        if d:
            lines += [f"degree {d}", row("cof", solve(f, k, d)), row("dual", [dual(d)])]
        else:
            coloring = next(c for c in product(range(k), repeat=n)
                            if all(c[a] != c[b] for a, b in edges))
            lines += ["colors " + " ".join(map(str, coloring))]
        yield "graph", name, n, p, lines
    for name, n in (("hyperbola_axis", 2), ("circle_isotropic", 3),
                    ("twisted_skew", 3), ("twisted_patch", 3), ("skew_conics", 3)):
        ring(n)
        f, g = nonlinear(name)
        yield "unit", name, n, 0, [row("system", f), row("cof", g)]
    for m in (2, 3):
        ring(2)
        f, h = radical(m)
        x = var(0)
        g = [sum(h**(m-1-j) * (x+x*x)**j for j in range(m)), (1+x)**m]
        yield "radical", f"radical{m}", 2, 0, [
            row("system", f), f"power {m} {fmt(h)}", row("cof", g),
            row("jet", [x, x*x])]


def jet(poly, images, m):
    result = const(0)
    for e, c in poly.items():
        term = const(c)
        for exponent, image in zip(e, images):
            term *= image**exponent
        result += term
    return Poly({e: c for e, c in result.items() if e[0] < m})


def check_combination(f, g, target):
    check(len(f) == len(g) and sum(a*b for a, b in zip(f, g)) == target, "ideal identity")


def verify(kind, name, reader):
    target = const(1)
    if kind == "graph":
        check(name in GRAPHS, "graph name")
        n, k, edges, p, d = GRAPHS[name]
        check(nvars() == n and modulus() == p, "graph ring")
        f = generators(k, edges)
    elif kind == "unit":
        check(not modulus() and nvars() == (2 if name == "hyperbola_axis" else 3),
              "system ring")
        f = nonlinear(name)[0]
    else:
        check(kind == "radical" and name in ("radical2", "radical3")
              and not modulus() and nvars() == 2, "radical instance")
        m = int(name[-1])
        f, h = radical(m)
    check(list(map(parse, reader.next("system", len(f)))) == f, "generators")
    if kind == "graph":
        if not d:
            return evaluate_colors([nat(s, 2) for s in reader.next("colors", n)], f)
        check(nat(reader.next("degree", 1)[0], 4) == d, "degree claim")
    if kind == "radical":
        exponent, poly = reader.next("power", 2)
        check(nat(exponent, 3) == m and parse(poly) == h, "radical claim")
        target = h**m
    g = list(map(parse, reader.next("cof", len(f))))
    check_combination(f, g, target)
    if kind == "graph":
        check(max(q.degree() for q in g) == d, "cofactor degree")
        lower_bound(parse(reader.next("dual", 1)[0]), k, d, f[n:])
    if kind == "radical":
        images = list(map(parse, reader.next("jet", 2)))
        check(all(e[1] == 0 and e[0] <= m for a in images for e in a), "univariate jet")
        check(not any(jet(a, images, m) for a in f), "jet on ideal")
        check(jet(h**(m-1), images, m), "minimal exponent")


def field_examples():
    for p in (5, 65521):
        ring(2, p)
        x, y = var(0), var(1)
        # xy-1 = 0 and xy+1 = 0 cannot hold simultaneously.
        g = [const(Fraction(-1, 2)), const(Fraction(1, 2))]
        yield "identity", f"field{p}", 2, p, [
            "size 2", row("system", [x*y-1, x*y+1]), row("target", [const(1)]), row("cof", g)]


def verify_identity(reader):
    m = nat(reader.next("size", 1)[0], 64)
    check(m > 0, "empty system")
    f = list(map(parse, reader.next("system", m)))
    target = parse(reader.next("target", 1)[0])
    g = list(map(parse, reader.next("cof", m)))
    check_combination(f, g, target)
