"""Exact modal and time-stepping certificates.

For the scalar one-step schemes we work on translation-invariant periodic
grids. For the two-step wave scheme we certify the modal roots separately
from power boundedness. All matrix identities below are over the rationals.
"""

import re
from fractions import Fraction as Q
from math import isqrt, lcm


def _check(condition, message):
    if not condition:
        raise ValueError(message)


def _pack(x):
    if isinstance(x, Q):
        return str(x)
    if isinstance(x, list):
        return [_pack(v) for v in x]
    return x


def _same(raw, expected, label):
    if type(expected) is list:
        _check(type(raw) is list and len(raw) == len(expected), label)
        for a, b in zip(raw, expected):
            _same(a, b, label)
    else:
        ref = _pack(expected)
        _check(type(raw) is type(ref) and raw == ref, label)


def _rational(s):
    _check(type(s) is str and len(s) <= 1024
           and re.fullmatch(r"-?[0-9]+(?:/[1-9][0-9]*)?", s), "invalid rational")
    value = Q(s)
    _same(s, value, "noncanonical rational")
    return value


def _vector(raw, size):
    _check(type(raw) is list and len(raw) == size, "invalid vector")
    return [_rational(x) for x in raw]


# Stencils use the order west, center, east, south, north.
_SCHEMES = ("ftcs1", "ftcs2", "upwind", "lf", "leapfrog")


def _squares(weight):
    """Represent p/q as a sum of rational squares by splitting pq."""
    q = weight.denominator
    left = weight.numerator * q
    roots = []
    while left > 0:
        k = isqrt(left)
        roots.append(Q(k, q))
        left -= k * k
    return roots


def _check_squares(data, weight):
    _check(type(data) is list, "square list")
    q = weight.denominator
    remaining = weight
    for term in data:
        x = _rational(term)
        _check((q * x).denominator == 1 and x > 0, "invalid square")
        _check(x**2 <= remaining < (x + Q(1, q))**2, "noncanonical square")
        remaining -= x**2
    _check(remaining == 0, "incomplete sum of squares")


def _lr_bound(scheme, a):
    """[order, constant] in the global error bound C h^order.

    Assume T <= 1, exact initial samples, smooth periodic data, unit
    diffusivity or speed of magnitude one, and derivative sup norms <= 1
    for u_tt and each pure fourth (heat) or second (transport) derivative.
    Time Taylor remainder divided by dt contributes dt/2. Each centered
    second difference contributes h^2/12. Transport's displacement term
    contributes (west+east) h^2/(2 dt). A convex stencil contracts the
    sup norm, so summing the defects costs at most T times this total.
    """
    if a == 0:
        return []
    if scheme.startswith("ftcs"):
        return [2, a / 2 + Q(int(scheme[-1]), 12)]
    if scheme == "upwind":
        return [1, (1 + abs(a)) / 2]
    if scheme == "lf":
        return [1, (abs(a) + 1 / abs(a)) / 2]
    return []


def cfl(scheme, ratio):
    """Construct a modal proof for a rational ratio on a uniform grid.

    With s the mean of sin²(theta_j/2), the certified gap is
    A s(1-s) + B s². For leapfrog it is 1-m² for half-trace m, since
    the roots solve z²-2mz+1=0. The witness contains s and the squared
    gain, or a strict lower bound m² for the growing leapfrog root.
    Ratios use at most 128 characters in reduced form.
    """
    _check(scheme in _SCHEMES and type(ratio) in (int, Q), "invalid scheme or ratio")
    a = Q(ratio)
    _check(len(str(a)) <= 128, "oversized ratio")
    zero = Q(0)
    if scheme.startswith("ftcs"):
        d = int(scheme[-1])
        stencil = [a, 1 - 2 * d * a, a] + [a, a] * (d - 1)
        coeff = 8 * d * a
        weights = [coeff, coeff * (1 - 2 * d * a)]
    elif scheme == "lf":
        stencil = [(1 + a) / 2, zero, (1 - a) / 2]
        weights = [4 * (1 - a * a), zero]
    elif scheme == "upwind":
        stencil = [max(a, zero), 1 - abs(a), max(-a, zero)]
        weights = [4 * abs(a) * (1 - abs(a))] * 2
    else:
        stencil = [a * a, 2 - 2 * a * a, a * a]
        weights = [4 * a * a, 4 * a * a * (1 - a * a)]

    left, _, right, down, up = (stencil + [zero, zero])[:5]
    moments = [sum(stencil), right - left, up - down, left + right, zero, up + down]
    first, second = weights
    stable = min(weights) >= 0
    witness = []
    if not stable:
        s = Q(1, 2) if scheme == "lf" else Q(1)
        witness = [s, 1 - first * s * (1 - s) - second * s * s]
    resonance = []
    if scheme == "leapfrog" and abs(a) == 1:
        resonance = [Q((-1) ** n * n) for n in range(9)]
    return {
        "scheme": scheme,
        "ratio": str(a),
        "stencil": _pack(stencil),
        "moments": _pack(moments),
        "gap": _pack([zero, first, second - first]),
        "weights": _pack(weights),
        "sos": _pack([_squares(w) for w in weights]) if stable else [],
        "stable": stable,
        "witness": _pack(witness),
        "resonance": _pack(resonance),
        "lr": _pack(_lr_bound(scheme, a)) if stable else [],
    }


def verify_cfl(record):
    """Recover the symbol from stencil moments and check the polynomial identity."""
    fields = {"scheme", "ratio", "stencil", "moments", "gap", "weights", "sos",
              "stable", "witness", "resonance", "lr"}
    _check(type(record) is dict and record.keys() == fields, "invalid CFL fields")
    scheme = record["scheme"]
    _check(scheme in _SCHEMES, "invalid scheme")
    a = _rational(record["ratio"])
    _check(len(record["ratio"]) <= 128, "oversized ratio")
    d = 2 if scheme == "ftcs2" else 1
    weights = _vector(record["stencil"], 1 + 2 * d)
    offsets = [(-1, 0), (0, 0), (1, 0), (0, -1), (0, 1)]
    moments = [sum(w * x**i * y**j for w, (x, y) in zip(weights, offsets))
               for i, j in ((0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2))]
    _same(record["moments"], moments, "stencil moments")
    wave = scheme == "leapfrog"
    heat = scheme.startswith("ftcs")
    if heat:
        target = [1, 0, 0, 2 * a, 0, 2 * a if d == 2 else 0]
        stable = 0 <= a <= Q(1, 2 * d)
    else:
        if wave:
            target = [2, 0, 0, 2 * a * a, 0, 0]
        else:
            target = [1, -a, 0, abs(a) if scheme == "upwind" else 1, 0, 0]
        stable = abs(a) <= 1
    _check(moments == target, "inconsistent stencil")
    _same(record["stable"], stable, "incorrect modal verdict")

    # Real part = b - 2 t s. Imaginary part squared = 4 r² s(1-s).
    # Isotropy and zero first moments reduce the 2D case to the same form.
    scale = 2 if wave else 1
    b = moments[0] / scale
    r = moments[1] / scale
    t = (moments[3] + moments[5]) / scale
    gap = [1 - b * b, 4 * (b * t - r * r), 4 * (r * r - t * t)]
    _same(record["gap"], gap, "Fourier polynomial")
    first, second = _vector(record["weights"], 2)
    _check(gap == [0, first, second - first], "interval factorization")
    if stable:
        # With A=sum(a_i²) and B=sum(b_i²), the exact interval proof is
        # s sum((a_i(1-s))²) + (1-s) sum((a_i s)²) + sum((b_i s)²).
        _check(min(first, second) >= 0, "negative weight")
        sos = record["sos"]
        _check(type(sos) is list and len(sos) == 2, "missing squares")
        _check_squares(sos[0], first)
        _check_squares(sos[1], second)
        _same(record["witness"], [], "unexpected obstruction")
    else:
        _same(record["sos"], [], "spurious positivity proof")
        s, gain = _vector(record["witness"], 2)
        _check(s == (Q(1, 2) if scheme == "lf" else 1), "wrong mode")
        square = (b - 2 * t * s)**2 + 4 * r * r * s * (1 - s)
        _check(gain == square and gain > 1, "no expanding mode")

    if wave and abs(a) == 1:
        # At the alternating mode the repeated root -1 admits linear growth.
        z = _vector(record["resonance"], 9)
        _check(z[:2] == [0, -1] and abs(z[-1]) == 8, "missing resonance")
        for i in range(2, len(z)):
            _check(z[i] == 2 * (b - 2 * t) * z[i-1] - z[i-2], "wave recurrence")
    else:
        _same(record["resonance"], [], "unexpected resonance")

    if stable and not wave and a != 0:
        _check(sum(abs(w) for w in weights) == 1, "no contraction")
        # Divide the local Taylor bound by dt and telescope to T <= 1.
        dt_scale = abs(a)
        space = Q(d, 12) if heat else moments[3] / (2 * dt_scale)
        bound = [2 if heat else 1, dt_scale / 2 + space]
        _same(record["lr"], bound, "error bound")
    else:
        _same(record["lr"], [], "unsupported convergence claim")


def _catalogue():
    cases = {}
    for scheme in _SCHEMES:
        heat = scheme.startswith("ftcs")
        edge = Q(1, 2 * int(scheme[-1])) if heat else Q(1)
        for suffix, a in (("inside", edge / 2), ("edge", edge), ("beyond", edge + Q(1, 1000))):
            cases[f"time-{scheme}-{suffix}"] = scheme, a
            if not heat:
                cases[f"time-{scheme}-negative-{suffix}"] = scheme, -a
    return cases


# Small dense rational matrix operations. A complex matrix X + iY acts on
# stacked real and imaginary components through the real blocks [X,-Y;Y,X].
def _identity(n):
    return [[Q(i == j) for j in range(n)] for i in range(n)]


def _transpose(a):
    return [list(row) for row in zip(*a)]


def _mul(a, b):
    columns = _transpose(b)
    return [[sum(x * y for x, y in zip(row, col)) for col in columns] for row in a]


def _scale(k, a):
    return [[k * x for x in row] for row in a]


def _add(a, b):
    return [[x + y for x, y in zip(row, col)] for row, col in zip(a, b)]


def _block(a, b, c, d):
    return [x + y for x, y in zip(a + c, b + d)]


def _solve(a, b):
    """Solve with a matrix right hand side by exact elimination."""
    n = len(a)
    rows = [x + y for x, y in zip(a, b)]
    for j in range(n):
        pivot = next((i for i in range(j, n) if rows[i][j]), None)
        _check(pivot is not None, "singular solve")
        rows[j], rows[pivot] = rows[pivot], rows[j]
        rows[j] = [x / rows[j][j] for x in rows[j]]
        for i, row in enumerate(rows):
            if i != j:
                rows[i] = [x - row[j] * y for x, y in zip(row, rows[j])]
    return [row[n:] for row in rows]


def _complex_data(a):
    n = len(a) // 2
    return [[[a[i][j], a[i + n][j]] for j in range(n)] for i in range(n)]


def _complex_block(data, n):
    _check(type(data) is list and len(data) == n, "invalid complex matrix")
    for row in data:
        _check(type(row) is list and len(row) == n, "invalid complex row")
    entries = [[_vector(z, 2) for z in row] for row in data]
    re = [[z[0] for z in row] for row in entries]
    im = [[z[1] for z in row] for row in entries]
    return _block(re, _scale(-1, im), im, re)


def _complex_vector(x):
    n = len(x) // 2
    return [[x[i], x[i + n]] for i in range(n)]


def _matrix_size(a):
    _check(type(a) in (list, tuple) and a, "nonempty matrix required")
    n = len(a)
    _check(all(type(row) in (list, tuple) and len(row) == n for row in a),
           "square matrix required")
    return n


def _exact(x):
    _check(type(x) in (int, Q), "exact input required")
    return Q(x)


def cayley(hamiltonian, dt):
    """Return the exact Cayley transform for a Hermitian Hamiltonian.

    Entries may be integers, Fractions or pairs of such values representing
    real and imaginary parts. Output entries are [real, imaginary] pairs.
    The numerator is I + i dt H/2.
    """
    n = _matrix_size(hamiltonian)
    re = _scale(0, _identity(n))
    im = _scale(0, _identity(n))
    for i, row in enumerate(hamiltonian):
        for j, value in enumerate(row):
            if type(value) in (list, tuple):
                _check(len(value) == 2, "invalid complex entry")
                re[i][j], im[i][j] = map(_exact, value)
            else:
                re[i][j] = _exact(value)
    _check(_transpose(re) == re and _transpose(im) == _scale(-1, im),
           "Hamiltonian must be Hermitian")
    return _complex_data(_cayley_block(re, im, _exact(dt)))


def _cayley_block(re, im, dt):
    d = _scale(dt / 2, _block(_scale(-1, im), _scale(-1, re), re, _scale(-1, im)))
    ident = _identity(2 * len(re))
    return _solve(_add(ident, _scale(-1, d)), _add(ident, d))


def verlet(stiffness, step):
    """Return (velocity Verlet map, invariant metric) for x = [q, p].

    The invariant xᵀGx/2 can be indefinite. Positive definiteness requires
    0 < step² λ < 4 at each stiffness eigenvalue for a nonzero step.
    """
    n = _matrix_size(stiffness)
    k = [list(map(_exact, row)) for row in stiffness]
    _check(k == _transpose(k), "symmetric stiffness required")
    h = _exact(step)
    eye = _identity(n)
    zero = _scale(0, eye)
    kick = _block(eye, zero, _scale(-h / 2, k), eye)
    drift = _block(eye, _scale(h, eye), zero, eye)
    matrix = _mul(_mul(kick, drift), kick)
    shadow = _mul(k, _add(eye, _scale(-h**2 / 4, k)))
    return matrix, _block(shadow, zero, zero, eye)


def _advance(matrix, x, steps):
    """Generate the endpoint by binary powering."""
    v = _transpose([x])
    while steps:
        if steps & 1:
            v = _mul(matrix, v)
        steps //= 2
        if steps:
            matrix = _mul(matrix, matrix)
    return _transpose(v)[0]


def _quadratic(metric, x):
    return _mul(_mul([x], metric), _transpose([x]))[0][0]


def _integer_matrix(a):
    den = lcm(*(x.denominator for row in a for x in row))
    return den, [[int(x * den) for x in row] for row in a]


def _rollout(matrix, x, steps, metric, factor):
    """Check every step using a single common denominator for the state."""
    step_den, m = _integer_matrix(matrix)
    den, (nums,) = _integer_matrix([x])
    _, g = _integer_matrix(metric)

    def energy(values):
        return sum(v * sum(p * q for p, q in zip(row, values))
                   for v, row in zip(values, g))

    before = energy(nums)
    for _ in range(steps):
        nums = [sum(p * q for p, q in zip(row, nums)) for row in m]
        den *= step_den
        after = energy(nums)
        if factor is not None:
            _check(after == before * step_den**2 * factor, "step energy")
        before = after
    return [Q(x, den) for x in nums]


def _string():
    return [[Q(x) for x in row] for row in ((2, -1, 0), (-1, 2, -1), (0, -1, 2))]


def _initial_cn():
    return [Q(1), Q(0), Q(1, 2), Q(0), Q(1), Q(-1, 2)]


def _cayley(forged):
    h = _string()
    zero = _scale(0, h)
    ident = _identity(6)
    dt = Q(1, 2)
    u = _cayley_block(h, zero, dt)
    if forged:
        u[0][0] += Q(1, 1000)
        u[3][3] += Q(1, 1000)
    x = _initial_cn()
    steps = 1 if forged else 128
    y = _advance(u, x, steps)
    return {
        "id": "time-forged" if forged else "time-cayley",
        "dt": str(dt),
        "h": _pack(_complex_data(_block(h, zero, zero, h))),
        "u": _pack(_complex_data(u)),
        "gram": _pack(_complex_data(_mul(_transpose(u), u))),
        "unitary": not forged,
        "steps": steps,
        "initial": _pack(_complex_vector(x)),
        "final": _pack(_complex_vector(y)),
        "norm2": _pack([_quadratic(ident, x), _quadratic(ident, y)]),
    }


def _verify_cayley(record, forged):
    fields = {"id", "dt", "h", "u", "gram", "unitary", "steps", "initial", "final", "norm2"}
    _check(record.keys() == fields, "invalid Cayley fields")
    dt = _rational(record["dt"])
    h = _complex_block(record["h"], 3)
    u = _complex_block(record["u"], 3)
    ident = _identity(6)
    z = _scale(0, _identity(3))
    _check(dt == Q(1, 2) and h == _block(_string(), z, z, _string()), "wrong Hamiltonian")
    _check(_transpose(h) == h, "Hamiltonian is not Hermitian")
    # (U-I) = i dt H (I+U) / 2 also uniquely binds the operator.
    corrected = [row[:] for row in u]
    if forged:
        for i in (0, 3):
            corrected[i][i] -= Q(1, 1000)
    rhs = _scale(dt / 2, _mul(h, _add(ident, corrected)))
    rotated = _scale(-1, rhs[3:]) + rhs[:3]
    _check(_add(corrected, _scale(-1, ident)) == rotated, "Cayley residual")
    gram = _mul(_transpose(u), u)
    _check(gram == _complex_block(record["gram"], 3), "wrong Gram matrix")
    _check((gram == ident) == (not forged), "unexpected unitary status")
    _same(record["unitary"], not forged, "unitarity verdict")
    x = _initial_cn()
    steps = 1 if forged else 128
    _same(record["steps"], steps, "step count")
    _same(record["initial"], _complex_vector(x), "initial state")
    y = _rollout(u, x, steps, ident, None if forged else Q(1))
    _same(record["final"], _complex_vector(y), "Cayley endpoint")
    norms = [sum(t * t for t in v) for v in (x, y)]
    _same(record["norm2"], norms, "norm witness")
    _check((norms[0] == norms[1]) == (not forged), "wrong drift")


def _mechanical_case(name):
    if name == "time-verlet-string":
        return _string(), [Q(1), Q(0), Q(1, 2), Q(0), Q(1), Q(0)]
    return _identity(1), [Q(1), Q(0)]


def _mechanical(name):
    k, x = _mechanical_case(name)
    h, steps = Q(1, 2), 128
    if name == "time-euler":
        eye = _identity(len(k))
        matrix = _block(eye, _scale(h, eye), _scale(-h, k), eye)
        metric = _identity(2)
    else:
        matrix, metric = verlet(k, h)
    y = _advance(matrix, x, steps)
    return {
        "id": name,
        "step": str(h),
        "steps": steps,
        "stiffness": _pack(k),
        "map": _pack(matrix),
        "metric": _pack(metric),
        "initial": _pack(x),
        "final": _pack(y),
        "energy": _pack([_quadratic(metric, v) / 2 for v in (x, y)]),
    }


def _verify_mechanical(record):
    fields = {"id", "step", "steps", "stiffness", "map", "metric", "initial", "final", "energy"}
    _check(record.keys() == fields, "invalid mechanical fields")
    k, x = _mechanical_case(record["id"])
    h, steps = Q(1, 2), 128
    _same(record["stiffness"], k, "stiffness")
    _same(record["step"], h, "step")
    _same(record["steps"], steps, "step count")
    _same(record["initial"], x, "initial state")
    n = len(k)
    eye = _identity(n)
    zero = _scale(0, eye)
    euler = record["id"] == "time-euler"
    if euler:
        diag, shadow, factor = eye, k, 1 + h**2
    else:
        diag = _add(eye, _scale(-h**2 / 2, k))
        shadow = _add(k, _scale(-h**2 / 4, _mul(k, k)))
        factor = Q(1)
    matrix = _block(diag, _scale(h, eye), _scale(-h, shadow), diag)
    metric = _block(shadow, zero, zero, eye)
    _same(record["map"], matrix, "step matrix")
    _same(record["metric"], metric, "energy metric")
    _check(metric == _transpose(metric), "asymmetric energy")
    for i, row in enumerate(metric):
        _check(row[i] > sum(abs(v) for j, v in enumerate(row) if i != j), "indefinite metric")
    omega = _block(zero, eye, _scale(-1, eye), zero)
    for form in (omega, metric):
        pullback = _mul(_transpose(matrix), _mul(form, matrix))
        _check(pullback == _scale(factor, form), "incorrect quadratic or symplectic identity")
    y = _rollout(matrix, x, steps, metric, factor)
    _same(record["final"], y, "mechanical endpoint")
    start = _quadratic(metric, x) / 2
    _check(start > 0 and (not euler or factor > 1), "missing energy witness")
    _same(record["energy"], [start, start * factor**steps], "energy")


_MECHANICAL = ("time-verlet-oscillator", "time-verlet-string", "time-euler")
_CASES = _catalogue()
CASE_IDS = tuple(_CASES) + ("time-cayley", "time-forged") + _MECHANICAL


def records():
    """Yield the reproducible temporal corpus."""
    for name, parameters in _CASES.items():
        yield {"id": name, **cfl(*parameters)}
    yield _cayley(False)
    yield _cayley(True)
    for name in _MECHANICAL:
        yield _mechanical(name)


def verify(record):
    """Check an entire record against the case named by its identifier."""
    _check(type(record) is dict and type(record.get("id")) is str, "invalid record")
    name = record["id"]
    if name in _CASES:
        scheme, ratio = _CASES[name]
        _same(record.get("scheme"), scheme, "wrong scheme")
        _same(record.get("ratio"), ratio, "wrong ratio")
        verify_cfl({k: v for k, v in record.items() if k != "id"})
    elif name in ("time-cayley", "time-forged"):
        _verify_cayley(record, name == "time-forged")
    elif name in _MECHANICAL:
        _verify_mechanical(record)
    else:
        raise ValueError("unknown temporal case")
