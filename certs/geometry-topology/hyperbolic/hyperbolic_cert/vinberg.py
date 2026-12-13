"""Integral reflection chambers in the odd unimodular Lorentzian lattice."""

from itertools import combinations, product

Vector = tuple[int, ...]
Matrix = tuple[Vector, ...]


def dot(x: Vector, y: Vector) -> int:
    """Lorentzian pairing, time coordinate first."""
    return sum(a * b for a, b in zip(x, y, strict=True)) - 2 * x[0] * y[0]


def vinberg_roots(n: int) -> Matrix:
    """Run the first positive height step from the signed permutation chamber."""
    if not 2 <= n <= 9:
        raise ValueError("unsupported dimension")
    basis = tuple(tuple(int(i == j) for j in range(n + 1)) for i in range(n + 1))
    simple = tuple(
        tuple(b - a for a, b in zip(basis[i], basis[i + 1]))
        for i in range(1, n)
    ) + (tuple(-x for x in basis[n]),)

    # At time one the spatial square is 2 or 3. Sort by decreasing norm
    # to visit candidates in increasing order of squared height t^2 / norm.
    candidates = ((1, *x) for x in product((0, 1), repeat=n) if sum(x) in (2, 3))
    for root in sorted(candidates, key=lambda r: -dot(r, r)):
        if all(dot(root, e) <= 0 for e in simple):
            simple += (root,)
    if len(simple) != n + 1:
        raise ValueError("first height search did not close")
    return simple


def reflection(root: Vector) -> Matrix:
    """Matrix acting on columns by x -> x - 2 <x,e> e / <e,e>."""
    norm = dot(root, root)
    if norm not in (1, 2):
        raise ValueError("non-reflecting root")
    covector = (-root[0], *root[1:])
    return tuple(
        tuple(int(i == j) - (2 // norm) * a * b for j, b in enumerate(covector))
        for i, a in enumerate(root)
    )


def _multiply(a: Matrix, b: Matrix) -> Matrix:
    cols = tuple(zip(*b))
    return tuple(tuple(sum(x * y for x, y in zip(row, col)) for col in cols)
                 for row in a)


def _order(x: Vector, y: Vector) -> int:
    inner = dot(x, y)
    if inner > 0:
        raise ValueError("acute chamber inequality failed")
    ratio, remainder = divmod(4 * inner * inner, dot(x, x) * dot(y, y))
    if remainder or ratio not in (0, 1, 2, 3, 4):
        raise ValueError("unsupported angle invariant")
    return (2, 3, 4, 6, 0)[ratio]


def _check_words(roots: Matrix, orders: Vector) -> None:
    dim = len(roots[0])
    unit = tuple(tuple(int(i == j) for j in range(dim)) for i in range(dim))
    mirrors = tuple(reflection(e) for e in roots)
    for r in mirrors:
        if r[0][0] <= 0 or _multiply(r, r) != unit:
            raise ValueError("invalid time orientation or involution")
        cols = tuple(zip(*r))
        if any(dot(cols[i], cols[j]) != (-1 if i == 0 else 1) * unit[i][j]
               for i in range(dim) for j in range(dim)):
            raise ValueError("failed Lorentz form preservation")

    for (i, j), m in zip(combinations(range(len(roots)), 2), orders, strict=True):
        if m != _order(roots[i], roots[j]):
            raise ValueError("incorrect Coxeter order")
        pair = _multiply(mirrors[i], mirrors[j])
        if m:
            power = unit
            for step in range(1, m + 1):
                power = _multiply(power, pair)
                if (power == unit) != (step == m):
                    raise ValueError("incorrect reflection word")
        else:
            delta = tuple(tuple(a - b for a, b in zip(row, one))
                          for row, one in zip(pair, unit))
            square = _multiply(delta, delta)
            if not any(map(any, square)) or any(map(any, _multiply(square, delta))):
                raise ValueError("expected parabolic word")


def _det(rows: Matrix) -> int:
    """Bareiss determinant with row pivoting."""
    work = [list(row) for row in rows]
    previous = sign = 1
    for i in range(len(work) - 1):
        if not work[i][i]:
            pivot = next((j for j in range(i + 1, len(work)) if work[j][i]), None)
            if pivot is None:
                return 0
            work[i], work[pivot] = work[pivot], work[i]
            sign = -sign
        for row in work[i + 1:]:
            for j in range(i + 1, len(work)):
                q, rem = divmod(work[i][i] * row[j] - row[i] * work[i][j], previous)
                if rem:
                    raise ValueError("nonexact determinant division")
                row[j] = q
        previous = work[i][i]
    return sign * work[-1][-1]


def vertices(roots: Matrix) -> Matrix:
    """Check every facet deletion and return future generators of the cone."""
    gram = tuple(tuple(dot(x, y) for y in roots) for x in roots)
    if _det(gram) >= 0:
        raise ValueError("roots do not span Lorentz space")
    result = []
    for omit, root in enumerate(roots):
        rest = roots[:omit] + roots[omit + 1:]
        minor = tuple(row[:omit] + row[omit + 1:]
                      for row in gram[:omit] + gram[omit + 1:])
        # A positive definite leading block of size n-1 and a nonnegative
        # determinant give either inertia (n,0,0) or (n-1,0,1).
        for size in range(1, len(rest)):
            if _det(tuple(row[:size] for row in minor[:size])) <= 0:
                raise ValueError("nonspherical proper face")
        determinant = _det(minor)
        if determinant < 0:
            raise ValueError("hyperideal vertex")

        # Signed maximal minors of the n by n+1 wall equations.
        equations = tuple((-x[0], *x[1:]) for x in rest)
        ray = tuple((-1) ** j * _det(tuple(row[:j] + row[j + 1:] for row in equations))
                    for j in range(len(roots)))
        if ray[0] < 0:
            ray = tuple(-a for a in ray)
        if (ray[0] <= 0 or dot(ray, root) >= 0 or any(dot(ray, e) for e in rest)
                or dot(ray, ray) != -determinant):
            raise ValueError("inconsistent dual cone")
        result.append(ray)
    return tuple(result)


def _witness_ray(n: int, punctured: bool) -> Vector:
    spatial = tuple(range(n, 0, -1))
    if not punctured:
        return (1 + sum(spatial[:3]), *spatial)
    m = 4 * n * n
    s = sum(k * k for k in spatial[1:])
    return (m * m + s + 1, m * m - s, *(2 * m * k for k in spatial[1:]))


def witnesses():
    """Emit a closed chamber and a punctured chamber in each dimension."""
    for n in range(2, 10):
        full = vinberg_roots(n)
        ideals = sum(dot(v, v) == 0 for v in vertices(full))
        for punctured in (False, True):
            roots = full[:-1] if punctured else full
            orders = tuple(_order(x, y) for x, y in combinations(roots, 2))
            yield (n, len(roots), -1 if punctured else ideals,
                   *(a for x in roots for a in x), *orders, *_witness_ray(n, punctured))


def verify(args: tuple[int, ...]) -> None:
    """Check one V record, including the finite or infinite volume claim."""
    if type(args) is not tuple or len(args) < 3 or any(type(x) is not int for x in args):
        raise ValueError("expected integral chamber data")
    n, k, ideals = args[:3]
    if not 2 <= n <= 9 or k not in (n, n + 1):
        raise ValueError("unsupported chamber size")
    end = 3 + k * (n + 1)
    if len(args) != end + k * (k - 1) // 2 + n + 1:
        raise ValueError("incorrect chamber length")
    if any(abs(x) > 1 for x in args[3:end]):
        raise ValueError("root outside first height step")
    roots = tuple(args[i:i + n + 1] for i in range(3, end, n + 1))
    v = args[-n - 1:]
    if (any(abs(x) > 2**30 for x in v) or v[0] <= 0 or dot(v, v) >= 0
            or any(dot(v, e) >= 0 for e in roots)):
        raise ValueError("missing strict future interior ray")
    _check_words(roots, args[end:-n - 1])
    full = vinberg_roots(n)
    if roots != full[:k]:
        raise ValueError("incorrect Vinberg walls")
    if k == n + 1:
        if ideals != sum(dot(x, x) == 0 for x in vertices(roots)):
            raise ValueError("wrong cusp count")
    else:
        u = (v[0] - 1, *v[1:])
        if (ideals != -1 or u[0] <= 0 or dot(u, u) != 0
                or any(dot(u, e) >= 0 for e in roots)
                or min(dot(x, full[-1]) for x in (u, v)) <= 0):
            raise ValueError("no open patch at infinity")
