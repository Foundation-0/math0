#!/usr/bin/env python3
"""Independent finite certificates over the rationals. No data files required."""

from fractions import Fraction as Q
from itertools import product


def require(truth, reason):
    if not truth:
        raise ArithmeticError(reason)


def grid(height, width, entry):
    return tuple(tuple(entry(i, j) for j in range(width)) for i in range(height))


def unit(size):
    return grid(size, size, lambda i, j: int(i == j))


def dual(matrix):
    return tuple(zip(*matrix, strict=True))


def pair(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def act(matrix, vector):
    return tuple(pair(row, vector) for row in matrix)


def compose(left, right):
    columns = dual(right)
    return tuple(tuple(pair(row, col) for col in columns) for row in left)


def add(left, right, weight=1):
    return grid(len(left), len(left[0]), lambda i, j: left[i][j] + weight * right[i][j])


def restrict(form, columns):
    return compose(dual(columns), compose(form, columns))


def square(form, vector):
    return pair(vector, act(form, vector))


def coefficients(matrix):
    """Coefficients of det(I+tM), by the adjugate identity, constant first."""
    n = len(matrix)
    ident = unit(n)
    adj = ident
    result = [1]
    for k in range(1, n + 1):
        step = compose(matrix, adj)
        ck = Q(sum(step[i][i] for i in range(n)), k)
        result.append(ck)
        adj = add(tuple(tuple(-x for x in row) for row in step), ident, ck)
    require(not any(map(any, adj)), "terminal adjugate coefficient")
    return tuple(result)


def signature(form):
    """Return positive index, negative index, nullity without pivot choices.

    All roots are real and nonzero after dropping trailing zero coefficients.
    Descartes on both signs is exact here. A gap of d degrees contributes
    at most d variations in total, and the two root counts sum to the degree.
    """
    require(dual(form) == form, "asymmetric form")
    poly = coefficients(form)
    signs = [a > 0 for a in poly if a]
    neg = sum(x != y for x, y in zip(signs, signs[1:]))
    degree = max(i for i, a in enumerate(poly) if a)
    return degree - neg, neg, len(form) - degree


def dimension(rows):
    """Rank from a smaller Euclidean Gram matrix, including an empty family."""
    if not rows or not rows[0]:
        return 0
    small = rows if len(rows) <= len(rows[0]) else dual(rows)
    pos, neg, _ = signature(compose(small, dual(small)))
    require(neg == 0, "negative Euclidean Gram matrix")
    return pos


def silent(rows, n):
    """Orthogonal projector onto ker(rows) via the top adjugate coefficient.

    For A = rows^t rows, adj(I+tA) / det(I+tA) tends to the projector.
    A zero coefficient of the numerator at the denominator degree is allowed.
    """
    ident = unit(n)
    if not rows:
        return ident
    gram = compose(dual(rows), rows)
    poly = coefficients(gram)
    r = max(k for k, c in enumerate(poly) if c)
    part = ident
    for c in poly[1:r + 1]:
        part = add(grid(n, n, lambda i, j: c * ident[i][j]), compose(gram, part), -1)
    proj = grid(n, n, lambda i, j: part[i][j] / Q(poly[r]))
    require(compose(proj, proj) == proj and dual(proj) == proj, "projector")
    require(not any(map(any, compose(rows, proj))), "projector image")
    require(sum(proj[i][i] for i in range(n)) == n - r, "projector trace")
    return proj


def price(h, seen=(), demand=()):
    """Compare the restricted obstruction with a padded bordered pencil.

    The projectors pad restricted forms by orthogonal zero directions. Dual
    demand coordinates are retained even when some demand rows are redundant.
    """
    n = len(h)
    p = silent(seen, n)
    z = silent(seen + demand, n)
    e = compose(demand, p)
    corner = restrict(h, p)
    border = tuple(row + tuple(v[i] for v in e) for i, row in enumerate(corner))
    border += tuple(v + (0,) * len(e) for v in e)
    first = dimension(e)
    second = signature(restrict(h, z))[1]
    require(signature(border)[1] == first + second, "bordered inertia")
    return first, second


def attainable(h, seen, demand, allowed):
    return price(h, seen + allowed, demand) == (0, 0)


def certify(h, seen, demand, repair, bad):
    """Upper certificate by rows and lower certificate by an all-bad basis."""
    d = len(repair)
    require(sum(price(h, seen, demand)) == d, "wrong repair length")
    require(attainable(h, seen, demand, repair), "unsafe repaired kernel")
    require(len(bad) == d == dimension(bad), "dependent bad directions")
    if d:
        frame = dual(bad)
        require(not any(map(any, compose(seen, frame))), "bad space already seen")
        hidden = silent(compose(demand, frame), d)
        subform = restrict(restrict(h, frame), hidden)
        require(signature(subform)[1] == dimension(hidden), "safe nonzero bad combination")


def plane_checks():
    # Determine the primal optimum directly on all small binary forms.
    # For the full plane with zero demands and negative diagonal entries,
    # both are -1. A safe line then exists only at |off-diagonal| = 1.
    # Thus axes and diagonals suffice. Any pre-existing line is on that list.
    lines = ((1, 0), (0, 1), (1, 1), (1, -1))
    families = ((), *((v,) for v in lines), unit(2))
    purchases = ((),) + tuple((v,) for v in lines) + tuple(product(lines, repeat=2))
    trials = 0
    for a, b, c in product(range(-1, 2), repeat=3):
        h = ((a, b), (b, c))
        for seen, demand in product(families, repeat=2):
            def safe(rows):
                if not rows:
                    return not demand and min(a, c, a * c - b * b) >= 0
                x, y = rows[0]
                if any(u*y != v*x for u, v in rows[1:]):
                    return True
                return (all(u*y == v*x for u, v in demand)
                        and a*y*y - 2*b*x*y + c*x*x >= 0)

            answer = sum(price(h, seen, demand))
            for pool in families:
                trials += 1
                if safe(seen):
                    least = 0
                elif any(safe(seen + (row,)) for row in (lines if len(pool) == 2 else pool)):
                    least = 1
                elif len(pool) == 2:
                    least = 2
                else:
                    least = None
                require(least == (answer if safe(seen + pool) else None), "plane optimum")
                # Now give access to the full dual at a second level. The first
                # pool is cheap. Enumerate actual lists, including repetitions.
                tail = 0 if safe(seen + pool) else (1 if pool else answer)
                feasible = [(len(order), sum(v not in pool and len(pool) < 2 for v in order))
                            for order in purchases if safe(seen + order)]
                require((answer, tail) in feasible and min(t for _, t in feasible) == tail
                        and min(k for k, _ in feasible) == answer, "simultaneous tails")
    return trials


def mixed():
    x, y, z = unit(3)
    form = ((-1, 0, 0), (0, -1, 0), (0, 0, 1))
    good = (x, (0, 1, -1))
    require(price(form, (), (x,)) == (1, 1), "mixed splitting")
    certify(form, (), (x,), good, (x, y))
    require(square(form, (0, 1, 1)) == 0, "isotropic extension")
    require(not attainable(form, (), (x,), (x, z)), "forbidden row ignored")
    require(square(form, y) < 0 and not any(act((x, z), y)), "missed obstruction")
    # Repeated demands, a non-orthogonal frame, and a redundant observation.
    change = ((1, Q(1, 3), 1), (1, 1, 0), (0, -1, 2))
    require(dimension(change) == 3, "frame")
    transformed = restrict(form, change)
    require(price(transformed, (), compose((x, x), change)) == (1, 1), "congruence")
    require(price(form, (x, x), (x,)) == (0, 1), "seen demand double counted")
    # A span is essential. Neither element of a given basis is an optimal row.
    h = ((-1, 1), (1, -1))
    certify(h, (), (), ((1, -1),), ((1, 0),))
    require(all(not attainable(h, (), (), (v,)) for v in unit(2)), "row menu")
    # Negative on basis vectors is insufficient for a negative plane.
    require(signature(((-1, 2), (2, -1))) == (1, 1, 0), "span test")


def diagonal(values):
    return grid(len(values), len(values), lambda i, j: values[i] if i == j else 0)


def path_data(rows):
    """Propagate labelled heights in order. Keep every intermediate slot."""
    current = (0,) * len(rows[0])
    history = [current]
    for jump in rows:
        current = tuple(a + b for a, b in zip(current, jump, strict=True))
        history.append(current)
    prefix = tuple(x for level in history[1:-1] for x in level)
    form = diagonal((0,) * len(current) + prefix)
    terminal = diagonal(current + (0,) * len(prefix))[:len(current)]
    cost = price(form, (), terminal)
    require(cost == (sum(t != 0 for t in current), sum(x < 0 for x in prefix)),
            "independent leg slots")
    if cost == (0, 0):
        for before, after, row in zip(history, history[1:], rows):
            def meet(i, j):
                return sum(a >= i and b >= j for a, b in zip(before, after))
            types = []
            for i, j in product(range(max(before) + 1), range(max(after) + 1)):
                count = meet(i, j) + meet(i+1, j+1) - meet(i+1, j) - meet(i, j+1)
                require(count >= 0, "negative rectangle")
                types.extend([j - i] * count)
            require(sorted(types) == sorted(row), "flag orientation")
    return form, terminal, cost


def legs():
    bad = ((-1,), (1,))
    h, e, cost = path_data(bad)
    require(cost == (0, 1) and path_data(bad[::-1])[2] == (0, 0), "prefix reversal")
    certify(h, (), e, ((0, 1),), ((0, 1),))
    require(sum(row[0] for row in bad) == 0, "endpoint balance")
    # In one slot, a single nonzero leg never returns. Check both unit signs
    # and their dilates, including the value used in the joint example.
    for t in (-3, -2, -1, 1, 2, 3):
        require(path_data(((t,),))[2] == (1, 0), "single leg")
        require(path_data(((t,), (-t,)))[2] == (0, int(t < 0)), "ordered pair")
    # In the split square at 2 the paths coincide and each determinant is 1.
    l = diagonal((Q(1, 2), 2))
    other = ((Q(1, 2), 0), (0, 2))
    require(compose(unit(2), l) == compose(unit(2), other), "square holonomy")
    require(all(coefficients(edge)[-1] == 1 for edge in (l, other, unit(2))), "unit determinant")
    require(compose(unit(2), l) != compose(unit(2), unit(2)), "unit but nonflat")
    require(coefficients(diagonal((1, 2)))[-1] == 2, "nonunit edge")
    first = min(k for k in range(4) if all((Q(u) * 2**k).denominator == 1
                                         for row in l for u in row))
    spectrum = (-first, first)
    require(spectrum == (-1, 1), "measured edge")
    require(path_data(((1, 0), spectrum, (0, -1)))[2] == (0, 0), "shared leg")
    require(path_data(((1, 1), spectrum, (0, -2)))[2] == (0, 0), "split flag chain")
    require(path_data((spectrum,))[2] == (2, 0), "balanced single edge")
    moment = grid(3, 3, lambda i, j: sum(s**(i+j) for s in spectrum))
    require(signature(moment) == (2, 0, 1) and act(moment, (-1, 0, 1)) == (0,)*3,
            "trace test can be singular")
    for last, expected in (((-2, 0), 0), ((-1, -1), 2)):
        choices = [tuple(sorted({row, row[::-1]})) for row in ((0, 2), spectrum, last)]
        require(sum(path_data(a)[2] == (0, 0) for a in product(*choices)) == expected,
                "existential assignment differs from total balance")
    return path_data(((-2,), (2,)))[:2]


def surface():
    # Basis 1,h,e,t. Build forms from the ring multiplication itself.
    one, h, e, t = basis = unit(4)
    zero = (0,) * 4

    def multiply(a, b):
        return (a[0]*b[0], a[0]*b[1] + a[1]*b[0], a[0]*b[2] + a[2]*b[0],
                a[0]*b[3] + a[3]*b[0] + a[1]*b[1] - a[2]*b[2])

    for a, b, c in product(basis, repeat=3):
        require(multiply(a, b) == multiply(b, a), "surface commutativity")
        require(multiply(multiply(a, b), c) == multiply(a, multiply(b, c)),
                "surface associativity")
    upper = dual(tuple(multiply(h, a) for a in basis))
    lower = dual((zero, tuple(2*x for x in one), zero, tuple(2*x for x in h)))
    cup = grid(4, 4, lambda i, j: multiply(basis[i], basis[j])[-1])
    require(dimension(cup) == 4 and signature(cup) == (2, 2, 0), "perfect raw duality")
    require(act(compose(upper, upper), one) == t and act(upper, e) == zero, "primitive split")
    require(pair(one, act(cup, t)) == -square(cup, e) == 1, "primitive signs")
    star = dual((t, tuple(2*x for x in h), tuple(-x for x in e), tuple(4*x for x in one)))
    metric = compose(cup, star)
    require(metric == diagonal((1, 2, 1, 4)), "string weights")
    require(compose(dual(upper), metric) == compose(metric, lower), "positive adjoint")
    require(add(compose(lower, upper), compose(upper, lower), -1) == diagonal((2, 0, 0, -2)),
            "degree commutator")
    for image in ((one, h, t), basis):
        require(all(multiply(a, b) in image + (zero, tuple(-x for x in t))
                    for a, b in product(image, repeat=2)), "image multiplication")
        p = compose(image, cup)
        require(dimension(compose(p, dual(image))) == len(image), "complementary tests")
        omitted = (e,) if len(image) == 3 else ()
        certify(metric, p, basis, omitted, omitted)
        require(price(restrict(metric, dual(image)), compose(p, dual(image)), unit(len(image)))
                == (0, 0), "image radical")
    degree_one = (h, e)
    tests = compose((h,), compose(cup, dual(degree_one)))
    signed = restrict(metric, dual(degree_one))
    extra = compose(((0, 0, -1, 0),), compose(cup, dual(degree_one)))
    require(extra == ((0, 1),), "complementary test against minus e")
    certify(signed, tests, unit(2), extra, ((0, 1),))
    require(act(diagonal((1, 3, 3, 9)), e) == (0, 0, 3, 0), "fixed target")
    require(signature(restrict(cup, dual(degree_one))) == (1, 1, 0), "raw sign mutation")
    # Below rank four, the two end dimensions must both be 1, and every
    # grade already contains a nonzero polarisation power. No spare slot.
    for total in (1, 2, 3):
        for top in range(total):
            for dims in product(range(1, total+1), repeat=top+1):
                if sum(dims) == total and dims[0] == dims[-1] == 1 and dims == dims[::-1]:
                    require(max(dims) == 1, "smaller missing class")
    return signed, tests


def traces_of_powers(a, limit):
    x = unit(len(a))
    result = []
    for _ in range(limit+1):
        result.append(sum(x[i][i] for i in range(len(a))))
        x = compose(x, a)
    return tuple(result)


def weil_matrix(q, polynomial, limit):
    """Use multiplication in Q[X]/(X^m P(1/X)), even for repeated roots."""
    m = len(polynomial)-1
    require(m > 0 and m % 2 == 0 and q > 1 and polynomial[0] == 1, "normalisation")
    require(all(polynomial[m-j] == q**(m//2-j)*polynomial[j] for j in range(m//2+1)),
            "reciprocity")
    x = grid(m, m, lambda i, j: int(i == j+1) if j < m-1 else -polynomial[m-i])
    inverse = grid(m, m, lambda i, j: int(i == j-1) if j else
                   -Q(polynomial[m-i-1], polynomial[m]))
    require(compose(x, inverse) == unit(m), "companion inverse")
    reflected = grid(m, m, lambda i, j: q * inverse[i][j])
    require(coefficients(x) == tuple((-1)**i * v for i, v in enumerate(polynomial)),
            "characteristic coefficients")
    table = []
    start = unit(m)
    for _ in range(limit+1):
        row = []
        state = start
        for _ in range(limit+1):
            row.append(sum(state[i][i] for i in range(m)))
            state = compose(state, x)
        table.append(tuple(row))
        start = compose(start, reflected)
    moments = traces_of_powers(x, limit)
    require(tuple(table) == grid(limit+1, limit+1,
                                 lambda i, j: q**min(i,j) * moments[abs(i-j)]),
            "trace of reflected product")
    return tuple(table)


def principal(matrix, indices):
    return tuple(tuple(matrix[i][j] for j in indices) for i in indices)


def weil():
    w = weil_matrix(2, (1, -3, 4, -6, 4), 4)
    require(w[0] == (4, 3, 1, 9, 25), "quartic traces")
    for n, expected in ((1, Q(7, 2)), (2, Q(-9, 4))):
        difference = tuple(int(i == 0) - Q(int(i == 2*n), 2**n) for i in range(5))
        require(square(w, difference) == 2*expected, "Li square")
        require(4 - Q(w[0][2*n], 2**n) == expected, "Li value")
    form = principal(w, range(4))
    require(tuple(coefficients(principal(w, range(n)))[-1] for n in (1, 2, 3))
            == (4, 23, 252), "shorter truncations")
    f, g = (-6, 4, -3, 2), (2, -3, 1, 0)
    require(restrict(form, dual((f, g))) == diagonal((-36, 36)), "joint directions")
    certify(form, (), (), (act(form, f),), (f,))
    certify(form, (), (), (unit(4)[3],), (f,))
    require(signature(form) == (3, 1, 0), "quartic index")
    circle = weil_matrix(2, (1, -2, 4, -4, 4), 3)
    require(signature(circle) == (4, 0, 0), "matched circle example")
    # Traces on the quotient must see the reduced representative of v_2.
    require(square(form, (2, Q(-3, 2), 1, Q(-3, 4))) == Q(-9, 2), "reduced probe")
    short = weil_matrix(2, (1, -6, 16, -12, 4), 4)
    probes = ((1, 0, Q(-1, 2), 0, 0), (1, 0, 0, 0, Q(-1, 4)))
    gram = restrict(short, dual(probes))
    require(gram == ((4, 60), (60, 120)) and coefficients(gram)[-1] == -3120,
            "two positive probes need not span a nonnegative plane")
    # Hermite windows of degree two, distinct real, repeated and nonreal.
    for a, b, c in ((1, 2, 1), (1, 1, 1), (2, 1, 1)):
        trace = Q(-2*b, c)
        hermite = ((2, trace), (trace, trace*trace - Q(2*a, c)))
        require(signature(hermite)[1] == int(b*b < a*c), "Jensen window")
    for q, a in product(range(2, 6), range(-6, 7)):
        smaller = weil_matrix(q, (1, -a, q), 2)
        det = coefficients(principal(smaller, range(2)))[-1]
        require(det == 4*q - a*a == q*2 - smaller[0][2], "degree two identity")
        require(signature(principal(smaller, range(2)))[1] == int(det < 0),
                "degree two cannot separate the signs")
    require(signature(weil_matrix(4, (1, -4, 4), 1)) == (1, 0, 1), "repeated node")
    return form, f, g


def ordered_move(a, b, u, v):
    """Recognise an edge by *testing* source and proposed target together."""
    for i in range(3):
        j, k = (i+1) % 3, (i+2) % 3
        if a[i] == b[i] == u[i] == v[i] and u[k] == a[k] and v[j] == b[j]:
            for sign in (-1, 1):
                if u[j]-a[j] == sign*b[j] and b[k]-v[k] == sign*a[k]:
                    return True
    return False


def scalar_graph():
    atoms = {"X": (1, 1, 1), "U": (1, 1, 2), "V": (1, 1, 3), "Y": (1, 2, 1)}
    values = tuple(a*b*c for a, b, c in atoms.values())
    observation = ((1,)*4, values)
    null = diagonal((0,)*4)
    edges = set()
    for source in product(atoms, repeat=2):
        for target in product(atoms, repeat=2):
            if ordered_move(*(atoms[k] for k in source+target)):
                left, right = (''.join(sorted(word)) for word in (source, target))
                edges.add((left, right))
    require(all((b, a) in edges for a, b in edges), "irreversible move")
    require(all("UU" not in edge for edge in edges), "isolation")
    require({("UX", "XY"), ("VX", "UY")} <= edges, "missing cancellation")
    require(len(edges) == 4, "complete directed graph")
    for i, sign in product(range(3), (-1, 1)):
        triple = atoms["U"]
        require((1+sign)*triple[(i+1) % 3] == 0 or (1-sign)*triple[(i+2) % 3] == 0,
                "identical terms force zero outside the library too")
    require(tuple(c for a, b, c in atoms.values() if a == b == 1) == (1, 2, 3),
            "canonical endpoints")
    require(len(set(values)) < len(values), "rescaling control")
    require(("VX", "UY") in edges and ("XY", "UX") in edges, "extra X moves")
    def follows(before, after):
        return any(sorted(before) == sorted(a + extra) and sorted(after) == sorted(b + extra)
                   for (a, b), extra in product(edges, atoms))
    require(follows("XXV", "XYU") and follows("XYU", "XUU"), "extra copy path")
    # At length two and value four, enumerate states as vertices, retaining
    # even ones with the same numeric evaluation but unequal labels.
    states = sorted({''.join(sorted((a, b))) for a, b in product(atoms, repeat=2)
                     if pair(observation[1], tuple((a, b).count(k) for k in atoms)) == 4})
    require(states == ["UU", "UY", "VX", "YY"], "state fibre")
    cut = {state: int(state == "UU") for state in states}
    require(all(cut[a] == cut[b] for a, b in edges if a in cut)
            and cut["VX"] != cut["UU"], "whole-state invariant")

    def vector(word):
        return tuple(word.count(letter) for letter in atoms)

    def change(a, b):
        return tuple(i-j for i, j in zip(vector(a), vector(b)))

    relations = tuple(change(a, b) for a, b in sorted(edges))
    require(not any(map(any, compose(observation, dual(relations)))), "flip invariant")
    delta = change("XV", "UU")
    r, s = change("XU", "YX"), change("XV", "YU")
    require(tuple(v-u for u, v in zip(r, s)) == delta, "signed move identity")
    require(act(observation, vector("XV")) == act(observation, vector("UU")) == (2, 4),
            "same length and tensor")
    require(dimension(relations) == dimension((r, s)) == 2, "relation span")
    # Identify the quotient with the orthogonal complement of the relations.
    # This is a concrete representation and needs no preferred quotient basis.
    quotient = silent(relations, 4)
    require(price(null, observation, quotient) == (0, 0), "full library")
    first = silent((r,), 4)
    charge = act(first, delta)
    require(any(charge) and not any(act(quotient, delta)), "change of graph")
    certify(null, observation, first, ((1, 0, 0, 0),), (delta,))
    require(dimension((r, delta)) == 2, "restricted quotient direction")
    return null, observation, first, delta, sorted(edges)


def tensor_rank():
    # Restrict the three matrices in tr(ABC) to the stated two-dimensional legs.
    a = (((0, 1), (1, 0)), ((1, 0), (0, 0)))
    b = (((1, 0), (0, 0)), ((0, 0), (1, 0)))
    c = (((1, 0), (0, 0)), ((0, 1), (0, 0)))
    w = {}
    for triple in product(range(2), repeat=3):
        i, j, k = triple
        abc = compose(a[i], compose(b[j], c[k]))
        w[triple] = abc[0][0] + abc[1][1]
        require(w[triple] == int(sum(triple) == 1), "trace restriction")
    require(sum(w.values()) == 3, "three simple terms")
    for mode in range(3):
        def entry(i, j):
            t = (i, j//2, j % 2)
            return w[t[-mode:] + t[:-mode]]
        flat = grid(2, 4, entry)
        require(dimension(flat) == 2, "flattening")
        require(price(diagonal((0, 0)), (), dual(flat)) == (2, 0), "contraction grade")
    # Cyclically align the last factor and shear the first two terms.
    flipped = (((1, 1), (1, 0), (1, 0)), ((1, 0), (-1, 1), (1, 0)),
               ((1, 0), (1, 0), (0, 1)))
    require(all(sum(x[i]*y[j]*z[k] for x, y, z in flipped) == value
                for (i, j, k), value in w.items()), "W flip")
    require(any(sum(x[i]*y[j]*z[k] for x, y, z in flipped[:1]+
                    (((1, 0), (0, 1), (1, 0)), flipped[2])) != value
                for (i, j, k), value in w.items()), "one-sided shear")
    # Compute all three coefficients of det(sA+tB) by polarisation.
    u, v = a
    ds = coefficients(u)[-1]
    dt = coefficients(v)[-1]
    middle = coefficients(add(u, v))[-1] - ds - dt
    require((ds, middle, dt) == (-1, 0, 0), "two independent rank-one slices impossible")


def pullback(leg, cycle, spectrum, library):
    leg_form, terminal = leg
    metric, tests = cycle
    w, f, g = spectrum
    null, obs, quotient, difference, _ = library
    x, y, z = unit(3)
    zero = (0,)*3
    legs_map = (zero, x)
    image_map = (zero, x)
    li_map = tuple((0, Q(a, 6), Q(b, 6)) for a, b in zip(f, g))
    state_map = tuple((c, 0, 0) for c in difference)
    p = compose(tests, image_map) + compose(obs, state_map)
    e = compose(terminal, legs_map) + image_map + compose(quotient, state_map)
    h = diagonal(zero)
    for form, arrow in ((leg_form, legs_map), (metric, image_map), (w, li_map),
                        (null, state_map)):
        h = add(h, restrict(form, arrow))
    require(not any(map(any, p)) and dimension(e) == 1, "combined observations")
    require(not any(map(any, compose(e, dual((y, z))))), "joint demand kernel")
    require(h == diagonal((-1, -1, 1)), "pullback signs")
    level = (0, 1, -1)
    certify(h, p, e, (level, x), (x, y))
    certify(h, p + (level,), e, (x,), (x,))
    certify(h, p + (z,), e, (x, y), (x, y))
    certify(h, p + (z, x), e, (y,), (y,))
    profiles = tuple(tuple(sum(price(h, p + buy, e)) for buy in ((), (v,), (v, x)))
                     for v in (level, z))
    require(profiles == ((2, 1, 0), (2, 2, 1)), "nested costs")
    d, r, s = profiles[0]
    require((d-r) + 3*(r-s) == d + 2*r == 4, "weighted optimum")
    require(square(h, (0, 1, 1)) == 0 and any(act(h, (0, 1, 1))), "nonradical contact")
    restored = profiles[1] + (sum(price(h, p + unit(3), e)),)
    require(restored == (2, 2, 1, 0), "third level")
    certify(h, p, e, (x, y), (x, y))
    require(sum((a-b)*fee for a, b, fee in zip(restored, restored[1:], (1, 3, 5))) == 8,
            "expensive recovery")
    # No individual sign condition on the pullback components.
    require(square(leg_form, act(legs_map, x)) == -2 and square(metric, act(image_map, x)) == 1,
            "balance and primitive contributions")


def intertwines(source, target, maps):
    h, p, e = source
    k, q, d = target
    a, b, c = maps
    return (restrict(k, a) == h and compose(q, a) == compose(b, p)
            and compose(d, a) == compose(c, e))


def transport_tests():
    # Rigid source arrows and two successive choices of coordinates.
    shift = (unit(3)[2], unit(3)[0], unit(3)[1])
    slots = tuple(row+(0,)*3 for row in shift) + tuple((0,)*3+row for row in shift)
    jumps = ((1, -1, 2), (1, 1, -2))
    a, b, c = (path_data(arr)[:2] for arr in
               (jumps, tuple(act(shift, r) for r in jumps),
                tuple(act(compose(shift, shift), r) for r in jumps)))
    left, mid, right = ((h, (), e) for h, e in (a, b, c))
    maps = (slots, (), shift)
    require(intertwines(left, mid, maps) and intertwines(mid, right, maps)
            and intertwines(left, right, tuple(compose(v, v) for v in maps)), "column action")
    require(not intertwines(left, mid, (slots, (), unit(3))), "output labels dropped")

    problem = (diagonal((2, 1)), ((1, 0),), unit(2))
    sign = diagonal((1, -1))
    require(intertwines(problem, problem, (sign, unit(1), sign)), "primitive involution")
    sub = (((2,),), unit(1), ((1,), (0,)))
    require(intertwines(sub, problem, (((1,), (0,)), unit(1), unit(2))), "image inclusion")

    old = weil_matrix(2, (1, -3, 4, -6, 4), 3)
    frame = ((1, 1, 1, 1), (0, 1, 2, 3), (0, 0, 1, 3), (0, 0, 0, 1))
    shifted = restrict(old, frame)
    require(intertwines((shifted, (), ()), (old, (), ()), (frame, (), ())), "Weil basis")
    require(act(frame, (-1, 1, 0, 0)) == (0, 1, 0, 0), "mark transport")
    require(square(shifted, (0, 1, 0, 0)) != square(old, (0, 1, 0, 0)), "stale mark")

    # Scaling a scalar leg transports the library and the tensor coordinate.
    p = ((1,)*4, (1, 2, 3, 2))
    q = ((1,)*4, (2, 4, 6, 4))
    e = silent(((0, 1, 0, -1), (1, -1, 1, -1)), 4)
    zero = diagonal((0,)*4)
    require(intertwines((zero, p, e), (zero, q, e), (unit(4), diagonal((1, 2)), unit(4))),
            "tensor coordinate transport")


def main():
    mixed()
    trials = plane_checks()
    first = legs()
    second = surface()
    third = weil()
    fourth = scalar_graph()
    tensor_rank()
    transport_tests()
    pullback(first, second, third, fourth)
    print("Exact plane cases =", trials)
    print("Legs | reversed unit pair costs 1 and 0")
    print("Cycles | surface image defect 0, ambient defect 1")
    print("Weil | Li sums 7/2 and -9/4, negative square -36")
    print("Tensor | two undirected flips, UU isolated, rank 3 versus flattenings 2")
    print("Combined | profiles (2,1,0) and (2,2,1), optimum 4 and infeasible")
    print("Restored | profile (2,2,1,0), optimum 8")
    print("Independent finite checks passed")


if __name__ == "__main__":
    main()
