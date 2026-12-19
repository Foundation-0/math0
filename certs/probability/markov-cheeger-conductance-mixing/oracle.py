"""Rational certificates and the byte-level reference for the integer kernels."""

from fractions import Fraction as F
from hashlib import sha256
import json
import struct


def require(ok, message):
    if not ok:
        raise ValueError(message)


def graphs():
    def clique(start, stop):
        return [(i, j) for i in range(start, stop) for j in range(start, i)]

    def adjacency(n, edges):
        rows = [[] for _ in range(n)]
        for i, j in edges:
            require(i != j and j not in rows[i], "simple graph")
            rows[i].append(j)
            rows[j].append(i)
        return [sorted(row) for row in rows]

    for n in (*range(2, 11), 16):
        yield f"K{n}", adjacency(n, clique(0, n))
    for n in (*range(3, 13), 16):
        yield f"C{n}", adjacency(n, [(i, (i + 1) % n) for i in range(n)])
    for m in (*range(2, 7), 8):
        edges = clique(0, m) + clique(m, 2*m) + [(m - 1, m)]
        yield f"B{m}", adjacency(2*m, edges)
    for d in range(1, 5):
        edges = [(i, i ^ (1 << k)) for i in range(1 << d)
                 for k in range(d) if i & (1 << k)]
        yield f"Q{d}", adjacency(1 << d, edges)
    outer = [(i, (i+1) % 5) for i in range(5)]
    inner = [(i+5, (i+2) % 5 + 5) for i in range(5)]
    yield "Petersen", adjacency(10, outer + inner + [(i, i+5) for i in range(5)])


def law(mu):
    require(all(isinstance(x, F) and x >= 0 for x in mu) and sum(mu) == 1,
            "probability law")


def act(mu, P):
    require(len(mu) == len(P) and all(len(row) == len(P) for row in P),
            "walk dimensions")
    return [sum(x*y for x, y in zip(mu, column)) for column in zip(*P)]


def flow(P, pi):
    law(pi)
    require(len(pi) >= 2 and min(pi) > 0 and len(P) == len(pi), "state space")
    for row in P:
        require(len(row) == len(pi), "row width")
        law(row)
    require(act(pi, P) == pi, "stationarity")
    return [[p*x for x in row] for p, row in zip(pi, P)]


def reversible(P, pi):
    Q = flow(P, pi)
    for i, row in enumerate(Q):
        for j, q in enumerate(row):
            require(q == Q[j][i], "detailed balance")
            # S is non-negative, so equality of the squared entries suffices.
            require(pi[i]*P[i][j]**2/pi[j] == pi[j]*P[j][i]**2/pi[i],
                    "symmetric similarity")
    return Q


def dirichlet(f, P, pi, Q):
    n = range(len(f))
    mean = sum(pi[i]*f[i] for i in n)
    variance = sum(pi[i]*(f[i] - mean)**2 for i in n)
    energy = sum(Q[i][j]*(f[i] - f[j])**2 for i in n for j in n) / 2
    direct = sum(pi[i]*f[i]*(f[i] - sum(P[i][j]*f[j] for j in n)) for i in n)
    require(energy == direct >= 0 and (energy == 0) == (variance == 0),
            "Dirichlet identity on a connected chain")
    return energy, variance


def tv(mu, nu):
    require(len(mu) == len(nu), "TV dimensions")
    law(mu)
    law(nu)
    return sum(abs(x-y) for x, y in zip(mu, nu)) / 2


def trajectory(mu, P, pi, steps):
    values = [tv(mu, pi)]
    for _ in range(steps):
        mu = act(mu, P)
        values.append(tv(mu, pi))
        require(values[-1] <= values[-2], "TV increased")
    return values


def distances(rows, start):
    dist = {start: 0}
    queue = [start]
    for i in queue:
        for j in rows[i]:
            if j not in dist:
                dist[j] = dist[i] + 1
                queue.append(j)
    require(len(dist) == len(rows), "disconnected graph")
    return [dist[i] for i in range(len(rows))]


def contraction(rows, P, lazy, pi):
    n = len(pi)
    d = distances(rows, 0)
    signs = [(-1)**x for x in d]
    bipartite = all(signs[i] != signs[j] for i, row in enumerate(rows) for j in row)
    start = [F(i == 0) for i in range(n)]
    diameter = max(max(distances(rows, i)) for i in range(n))
    plain = trajectory(start, P, pi, diameter + 2)
    slow = trajectory(start, lazy, pi, diameter + 2)
    if bipartite:
        require(sum(s*x for s, x in zip(signs, pi)) == 0, "colour masses")
        for i in range(n):
            require(sum(x*s for x, s in zip(P[i], signs)) == -signs[i] and
                    sum(x*s for x, s in zip(lazy[i], signs)) == 0, "parity mode")
        require(min(plain) >= F(1, 2), "periodic TV obstruction")

    # A common subprobability across all rows gives a uniform TV bound
    # for every pair of initial distributions on this graph.
    power = [[F(i == j) for j in range(n)] for i in range(n)]
    for _ in range(diameter):
        power = [act(row, lazy) for row in power]
    lower = [min(column) for column in zip(*power)]
    factor = 1 - sum(lower)
    require(min(lower) > 0 and 0 <= factor < 1 and slow[diameter] <= factor*slow[0],
            "lazy block contraction")
    return {"bipartite": bipartite, "parity": signs if bipartite else [],
            "diameter": diameter, "column_minima": list(map(str, lower)),
            "block_factor": str(factor), "tv": list(map(str, plain)),
            "lazy_tv": list(map(str, slow))}


def bridge(P, lazy, pi, phi):
    m = len(pi)//2
    volume = m*(m-1) + 1
    mu = [2*x if i < m else F(0) for i, x in enumerate(pi)]
    law(mu)
    require(phi == F(1, volume), "bridge conductance")
    result = {}
    for name, chain, den in (("simple", P, volume), ("lazy", lazy, 2*volume)):
        t = (den - 1)//4
        rate = sum(mu[i]*sum(chain[i][m:]) for i in range(m))
        require(rate == F(1, den), "one-way bridge flux")
        values = trajectory(mu, chain, pi, t)
        for s, v in enumerate(values):
            require(v >= F(1, 2) - s*rate > F(1, 4), "bridge TV lower bound")
        result[name] = {"exit": str(rate), "last_step": t, "tv": str(values[-1]),
                        "lower": str(F(1, 2) - t*rate), "mixing_lower": t+1}
    return result


def irreversible():
    P = [[F((i+1) % 3 == j) for j in range(3)] for i in range(3)]
    pi = [F(1, 3)]*3
    Q = flow(P, pi)
    current = [Q[i][(i+1) % 3] - Q[(i+1) % 3][i] for i in range(3)]
    require(current == pi, "directed current")
    try:
        reversible(P, pi)
    except ValueError as exc:
        require(str(exc) == "detailed balance", "unexpected rejection")
    else:
        raise ValueError("accepted irreversible walk")

    # P acts on (1, z, z^2) in Q[z]/(z^2 + z + 1).
    v = [(1, 0), (0, 1), (-1, -1)]
    image = [tuple(sum(x*y for x, y in zip(row, column)) for column in zip(*v))
             for row in P]
    disc = 1**2 - 4*1*1
    require(image == [(-b, a-b) for a, b in v] and disc < 0, "complex eigenpair")
    return {"transition": [list(map(str, row)) for row in P], "pi": list(map(str, pi)),
            "current": list(map(str, current)), "quadratic": [1, 1, 1],
            "discriminant": disc, "eigenvector": v}


def plateau():
    # The excess and deficit have disjoint one-step neighbourhoods on C6.
    pi = [F(1, 6)]*6
    mu = pi.copy()
    mu[0] += pi[3]
    mu[3] -= pi[3]
    lazy = [[F(1, 2) if i == j else F((i-j) % 6 in (1, 5), 4)
             for j in range(6)] for i in range(6)]
    reversible(lazy, pi)
    values = trajectory(mu, lazy, pi, 3)
    require(values[0] == values[1] > values[2] > values[3], "one-step equality")
    return {"initial": list(map(str, mu)), "lazy_tv": list(map(str, values))}


def _denominator(values):
    d = 1
    for value in values:
        a, b = d, value.denominator
        while b:
            a, b = b, a % b
        d = d // a * value.denominator
    return d


def _characteristic(A):
    """Faddeev–LeVerrier on an integer matrix, highest power first."""
    n = len(A)
    rows = [[(j, x) for j, x in enumerate(row) if x] for row in A]
    B = [[int(i == j) for j in range(n)] for i in range(n)]
    coeff = [1]
    for k in range(1, n + 1):
        B = [[sum(x * B[j][col] for j, x in row) for col in range(n)]
             for row in rows]
        c, r = divmod(-sum(B[i][i] for i in range(n)), k)
        require(r == 0, "nonintegral characteristic coefficient")
        coeff.append(c)
        for i in range(n):
            B[i][i] += c
    require(not any(any(row) for row in B), "Cayley–Hamilton residual")
    return coeff


def _polydiv(p, q):
    rem = list(p)
    quot = []
    while len(rem) >= len(q):
        t = F(rem[0], q[0])
        quot.append(t)
        for i, c in enumerate(q):
            rem[i] -= t * c
        rem.pop(0)
    while rem and not rem[0]:
        rem.pop(0)
    return quot, rem


def _sturm(p):
    degree = len(p) - 1
    chain = [p, [c * (degree - i) for i, c in enumerate(p[:-1])]]
    while len(chain[-1]) > 1:
        _, rem = _polydiv(chain[-2], chain[-1])
        if not rem:
            break
        # Clear denominators with a positive multiplier to preserve signs.
        d = _denominator(rem)
        chain.append([-int(d * c) for c in rem])
    return chain


def _scaled_value(p, x):
    """Return denominator(x)**degree times p(x), without rational divisions."""
    value, scale = 0, 1
    for c in p:
        value = value * x.numerator + c * scale
        scale *= x.denominator
    return value


def _variations(chain, x):
    values = [_scaled_value(p, x) for p in chain]
    signs = [v > 0 for v in values if v]
    return sum(a != b for a, b in zip(signs, signs[1:]))


def _eigenvalues(coeff, d):
    # Each gcd strips one copy of every distinct root. Layer k has the
    # square-free polynomial for the roots of multiplicity at least k.
    layers = []
    p = coeff
    while len(p) > 1:
        common = _sturm(p)[-1]
        distinct, rem = _polydiv(p, common)
        require(not rem, "polynomial gcd")
        scale = _denominator(distinct)
        layer = _sturm([int(c * scale) for c in distinct])
        require(len(layer[-1]) == 1, "repeated root in Sturm layer")
        layers.append(layer)
        p = common

    chain = layers[0]
    a, b = F(-d - 1), F(d + 1)
    stack = [(a, b, _variations(chain, a), _variations(chain, b))]
    roots = []
    while stack:
        a, b, va, vb = stack.pop()
        # Sturm counts roots in (a, b], even when a division point is a root.
        require(va >= vb, "Sturm count")
        if va == vb:
            continue
        # Every rational root of the monic integer polynomial is integral.
        z = b.numerator // b.denominator
        if va - vb == 1 and a < z and _scaled_value(chain[0], z) == 0:
            a = b = F(z)
            count = sum(_scaled_value(layer[0], z) == 0 for layer in layers)
        elif va - vb == 1 and b - a <= F(1, 1 << 48) and _scaled_value(chain[0], a):
            count = sum(_variations(layer, a) - _variations(layer, b)
                        for layer in layers)
        else:
            m = (a + b) / 2
            vm = _variations(chain, m)
            stack.extend([(m, b, vm, vb), (a, m, va, vm)])
            continue
        require(count > 0 and (not roots or roots[-1][1] < a / d), "root separation")
        roots.append((a / d, b / d, count))
    require(len(roots) == len(chain[0]) - 1 and
            sum(m for _, _, m in roots) == len(coeff) - 1, "incomplete spectrum")
    return roots


def spectrum(P, phi, rayleigh, bipartite):
    n = len(P)
    d = _denominator(x for row in P for x in row)
    A = [[int(x * d) for x in row] for row in P]
    coeff = _characteristic(A)
    # Check the spectral shift on the actual scaled lazy matrix. Equality
    # of two polynomials of degree n at n + 1 distinct points is exact.
    lazy = _characteristic([[v + d * (i == j) for j, v in enumerate(row)]
                            for i, row in enumerate(A)])
    require(all(_scaled_value(lazy, x) == _scaled_value(coeff, x - d)
                for x in range(n + 1)), "lazy characteristic polynomial")
    roots = _eigenvalues(coeff, d)
    require(roots[-1] == (1, 1, 1) and roots[0][0] >= -1, "spectral endpoints")
    require((roots[0][:2] == (-1, -1)) == bipartite, "periodicity")
    lo, hi, _ = roots[-2]
    gap = (1 - hi, 1 - lo)
    require(0 < phi <= 1 and phi * phi / 2 <= gap[0] <= gap[1] <= rayleigh <= 2 * phi,
            "Cheeger and cut Rayleigh bounds")
    return {
        "characteristic": [str(F(c, d ** k)) for k, c in enumerate(coeff)],
        "roots": [{"lo": str(a), "hi": str(b), "multiplicity": m} for a, b, m in roots],
        "gap": [str(t) for t in gap],
        "relaxation": [str(1 / t) for t in reversed(gap)],
        "lazy_gap": [str(t / 2) for t in gap],
        "lazy_relaxation": [str(2 / t) for t in reversed(gap)],
    }


def _binary32(x):
    """Nearest binary32, ties to even, on the non-negative dyadics used here."""
    if x == 0:
        return F(0)
    n, d = x.numerator, x.denominator
    require(n > 0 and d & (d - 1) == 0, "positive dyadic expected")
    e = n.bit_length() - d.bit_length()
    require(-126 <= e <= 127, "outside the normal exponent range")
    # The denominator is a power of two. Keep the leading 24 numerator
    # bits, including the hidden bit, and test the discarded part exactly.
    unit = 1 << max(0, n.bit_length() - 24)
    q, r = divmod(n, unit)
    if 2 * r > unit or (2 * r == unit and q % 2):
        q += 1
    result = F(q * unit, d)
    require(result < 1 << 128, "rounded overflow")
    return result


def _drift_step(rows, p, rnd):
    """Apply a row-vector update to each start, with separate multiply and add."""
    def dot(row, column):
        acc = F(0)
        for x, y in zip(row, column):
            acc = rnd(acc + rnd(x * y))
        return acc

    return [[dot(row, column) for column in zip(*p)] for row in rows]


def rounding_example():
    # A symmetric chain with distinct singleton exits. Every input is exactly
    # representable, so even the first discrepancy requires arithmetic.
    u = F(1, 1 << 24)
    require(_binary32(1 + u) == 1 and _binary32(1 + 3*u) == 1 + 4*u
            and _binary32(1 - u/2) == 1, "ties to even and exponent carry")
    a, b = F(3, 128), F(25, 128)
    c = b + u
    p = [[1 - a - b, a, b], [a, 1 - a - c, c], [b, c, 1 - b - c]]
    states = range(3)
    require(all(x > 0 and x == _binary32(x) for row in p for x in row),
            "input precision")
    exact = stored = [[F(i == j) for j in states] for i in states]
    trace = []
    for step in range(1, 5):
        exact = _drift_step(exact, p, lambda x: x)
        stored = _drift_step(stored, p, _binary32)
        require(all(sum(row) == 1 for row in exact)
                and all(exact[i][j] == exact[j][i] for i in states for j in states),
                "symmetric stochastic power")
        # Uniform pi makes the three singletons the entire cut search.
        # The mass cancels in Q({i}, complement) / pi(i).
        exits = [1 - exact[i][i] for i in states]
        mass = [sum(row) for row in stored]
        rounded_mass = [_binary32(_binary32(x + y) + z) for x, y, z in stored]
        raw = [mass[i] - stored[i][i] for i in states]
        rounded = [_binary32(x) for x in raw]  # one sum of two off-diagonals
        require(exits[0] < exits[1] < exits[2], "exact cut ranking")
        if step < 4:
            require(rounded[0] < rounded[1] < rounded[2], "premature reversal")
        trace.append({
            "step": step,
            "exact_exit": list(map(str, exits)),
            "stored_mass": list(map(str, mass)),
            "binary32_mass": list(map(str, rounded_mass)),
            "stored_exit": list(map(str, raw)),
            "binary32_exit": list(map(str, rounded)),
        })

    require(mass == [1 + u/2, 1 - 7*u/4, 1] and rounded_mass[1] == 1 - 2*u,
            "lost row normalisation")
    require(raw[1] - raw[0] == -u/4 and rounded[1] - rounded[0] == -u/2
            and rounded[0] < rounded[2], "strict cut reversal")
    # The stored rows are no longer stochastic. Dividing each exit by its
    # own row mass restores the order here, as does using 1 - diagonal.
    normalised = [raw[i] / mass[i] for i in states]
    require(normalised[0] < normalised[1] < normalised[2]
            and stored[0][0] > stored[1][1] > stored[2][2], "drift attribution")
    # One more product distinguishes two ways of summing the same row.
    fifth = _drift_step(stored, p, _binary32)
    left = [_binary32(_binary32(x + y) + z) for x, y, z in fifth]
    right = [_binary32(x + _binary32(y + z)) for x, y, z in fifth]
    require(left[1] == 1 - 3*u and right[1] == 1 - 2*u, "addition order")
    return {
        "transition": [list(map(str, row)) for row in p],
        "mass_5_left": list(map(str, left)),
        "mass_5_right": list(map(str, right)),
        "stationary": ["1/3"] * 3,
        "powers": trace,
        "stored_power_4": [list(map(str, row)) for row in stored],
        "normalised_exit_4": list(map(str, normalised)),
    }


def cuts(rows):
    masks = [sum(1 << j for j in row) for row in rows]
    degrees = list(map(len, rows))
    total = sum(degrees)
    phi = F(2)
    eligible = ties = 0
    records = []
    for mask in range(1, (1 << len(rows)) - 1):
        vol = boundary = 0
        for i, neighbours in enumerate(masks):
            if (mask >> i) & 1:
                vol += degrees[i]
                boundary += (neighbours & ~mask).bit_count()
        records.append((mask, vol, boundary))
        if 2 * vol <= total:
            eligible += 1
            ratio = F(boundary, vol)
            if ratio < phi:
                phi, best, ties = ratio, mask, 1
            elif ratio == phi:
                ties += 1
    return records, best, phi, eligible, ties


def certify(name, rows):
    indices = range(len(rows))
    W = sum(map(len, rows))
    pi = [F(len(row), W) for row in rows]
    P = [[F(j in row, len(row)) for j in indices] for row in rows]
    lazy = [[(P[i][j] + (i == j))/2 for j in indices] for i in indices]
    Q = reversible(P, pi)
    reversible(lazy, pi)
    require(dirichlet([1]*len(rows), P, pi, Q) == (0, 0), "constant mode")

    records, best, phi, eligible, ties = cuts(rows)
    f = [(best >> i) & 1 for i in indices]
    e, var = dirichlet(f, P, pi, Q)
    mass = sum(x*y for x, y in zip(f, pi))
    require(0 < mass <= F(1, 2) and var == mass*(1-mass) and e == mass*phi,
            "cut identity")
    rayleigh = e / var
    walk = contraction(rows, P, lazy, pi)
    spec = spectrum(P, phi, rayleigh, walk["bipartite"])
    result = {
        "name": name, "neighbours": rows, "pi": list(map(str, pi)),
        "minimum": {"mask": best, "phi": str(phi), "eligible": eligible, "ties": ties,
                    "mass": str(mass), "energy": str(e), "variance": str(var),
                    "rayleigh": str(rayleigh)},
        "walk": walk, "spectrum": spec,
    }
    if name.startswith("B"):
        result["bridge"] = bridge(P, lazy, pi, phi)
    return result, records


def batch(rows, result, records):
    """Ten signed little-endian words per nonempty proper subset."""
    n = len(rows)
    vertices = range(n)
    deg = list(map(len, rows))
    W = sum(deg)
    masks = [sum(1 << j for j in row) for row in rows]
    edges = [(i, j) for i, row in enumerate(rows) for j in row if i < j]
    phi = F(result["minimum"]["phi"])
    gap = F(result["spectrum"]["gap"][1])
    # Round the full Sturm enclosure outwards onto a small grid. The
    # native checker derives these endpoints directly from graph structure.
    scale = {"K": n-1, "Q": n.bit_length()-1, "C": 120, "B": 120,
             "P": 3}[result["name"][0]]
    low = int(F(result["spectrum"]["gap"][0]) * scale)
    high = -(-gap * scale // 1)
    require(0 < low <= high <= low + 1, "gap grid")
    pack = struct.Struct("<10i").pack
    data = bytearray()
    for mask, v, b in records:
        bits = [(mask >> i) & 1 for i in vertices]
        f = [(i+1)*(2*bits[i]-1) for i in vertices]
        energy = sum((f[i]-f[j])**2 for i, j in edges)
        mean = sum(d*x for d, x in zip(deg, f))
        var = W*sum(d*x*x for d, x in zip(deg, f)) - mean**2
        margin = phi.denominator*b - phi.numerator*v
        spread = v*(W-v)
        tv1 = tv_lazy = 0
        for i, d in enumerate(deg):
            incoming = (masks[i] & mask).bit_count()
            tv1 += abs(W*incoming - v*d)
            tv_lazy += abs(W*(incoming + d*bits[i]) - 2*v*d)
        require(2*v > W or margin >= 0, "better bottleneck")
        require(tv1 <= 2*spread and tv_lazy <= 4*spread, "conditional TV bound")
        require(energy*W*gap.denominator >= var*gap.numerator and
                b*W*gap.denominator >= spread*gap.numerator, "Rayleigh tests")
        lower = 2*low*v*v - scale*b*b
        upper = scale*b*W - high*spread
        require(upper >= 0 and (2*v > W or margin != 0 or lower >= 0),
                "scaled Cheeger bounds")
        data.extend(pack(v, b, spread, margin, tv1, tv_lazy, energy, var, lower, upper))
    return data


def examples():
    return {"irreversible": irreversible(), "one_step": plateau(),
            "binary32": rounding_example()}


def encode(value):
    return (json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + "\n").encode()


def digest(data, filename):
    return f"{sha256(data).hexdigest()}  {filename}\n".encode()


def rounding_words(example):
    # All 39 values are positive, normal, exactly representable dyadics.
    values = []
    for step in example["powers"]:
        values.extend(step["binary32_mass"] + step["binary32_exit"])
    for row in example["stored_power_4"]:
        values.extend(row)
    values.extend(example["mass_5_left"] + example["mass_5_right"])
    words = []
    for value in values:
        x = F(value)
        exponent = x.numerator.bit_length() - x.denominator.bit_length()
        mantissa = x * (1 << (23 - exponent))
        require(mantissa.denominator == 1 and 2**23 <= mantissa < 2**24, "significand")
        words.append(((exponent + 127) << 23) | (int(mantissa) - 2**23))
    return struct.pack("<39I", *words)


def artifacts():
    table = bytearray(b"MCWALK01")
    graphs_json = []
    for index, (name, rows) in enumerate(graphs()):
        result, records = certify(name, rows)
        graphs_json.append(result)
        table.extend(struct.pack("<3I", index, len(rows), len(records)))
        table.extend(batch(rows, result, records))
    witnesses = examples()
    table.extend(rounding_words(witnesses["binary32"]))
    files = {"certs/graphs.json": encode(graphs_json),
             "certs/examples.json": encode(witnesses),
             "certs/batch.sha256": digest(table, "build/batch.bin")}
    files["SHA256SUMS"] = b"".join(digest(files[k], k) for k in sorted(files))
    return files, table


def verify(files):
    for name, data in files.items():
        with open(name, "rb") as stream:
            require(stream.read() == data, "certificate differs: " + name)


if __name__ == "__main__":
    verify(artifacts()[0])
    print("All rational certificates and batch digest reproduced.")
