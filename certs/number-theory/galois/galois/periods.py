"""Cyclotomic identities and the full quadratic period tree for a 17th root."""

from .poly import add, divexact, mul, trim


def cyclotomics(limit=30):
    """Compute Phi_1 through Phi_limit and check Möbius inversion without fractions."""
    if type(limit) is not int or limit < 1:
        raise ValueError("positive integer limit required")
    phi, mu = {}, {}
    powers = {n: (-1,) + (0,) * (n - 1) + (1,) for n in range(1, limit + 1)}
    for n in range(1, limit + 1):
        divisors = [d for d in range(1, n + 1) if n % d == 0]
        mu[n] = 1 if n == 1 else -sum(mu[d] for d in divisors[:-1])
        proper = numerator = denominator = (1,)
        for d in divisors:
            if d != n:
                proper = mul(proper, phi[d])
            if mu[n // d] == 1:
                numerator = mul(numerator, powers[d])
            elif mu[n // d] == -1:
                denominator = mul(denominator, powers[d])
        phi[n] = divexact(powers[n], proper)
        if phi[n][-1] != 1 or mul(phi[n], proper) != powers[n]:
            raise ValueError(f"cyclotomic product at {n}")
        if mul(denominator, phi[n]) != numerator:
            raise ValueError(f"Möbius identity at {n}")
    return phi


def _reduce(f):
    """Canonical coordinates on 1, z, ..., z^15, where Phi_17(z) = 0."""
    c = [0] * 17
    for i, a in enumerate(f):
        c[i % 17] += a
    return trim(tuple(a - c[16] for a in c[:16]))


def _cosets(t):
    """The t-element cosets of <3^(16/t)> in the units modulo 17."""
    d = 16 // t
    return [tuple(pow(3, k, 17) for k in range(j, 16, d)) for j in range(d)]


def _period(coset):
    return _reduce(tuple(int(i in coset) for i in range(17)))


def _minimal(orbit):
    """Recover the monic conjugate polynomial from traces by Newton's identities."""
    if len(set(orbit)) != len(orbit):
        raise ValueError("coincident periods")
    powers = [(1,)] * len(orbit)
    traces = []
    descending = [1]
    for k in range(1, len(orbit) + 1):
        powers = [_reduce(mul(x, y)) for x, y in zip(powers, orbit)]
        trace = (0,)
        for power in powers:
            trace = add(trace, power)
        if len(trace) != 1:
            raise ValueError("nonconstant period trace")
        traces.append(trace[0])
        total = sum(a * b for a, b in zip(descending, reversed(traces)))
        coefficient, rem = divmod(-total, k)
        if rem:
            raise ValueError("nonintegral Newton coefficient")
        descending.append(coefficient)
    for root in orbit:
        value = (0,)
        for c in descending:
            value = add(_reduce(mul(value, root)), (c,))
        if value != (0,):
            raise ValueError("conjugate polynomial failed substitution")
    return tuple(reversed(descending))


def _product_coordinates(product, cosets, parents):
    """Express a sibling product in 1 and all but the last parent period."""
    # Pad the canonical polynomial with a zero coefficient at z^16. The
    # nonconstant coefficients must be constant on each parent coset.
    c = product + (0,) * (17 - len(product))
    weights = [c[coset[0]] for coset in cosets]
    # Eliminate the last parent with sum(parents) = -1.
    result = tuple(a - weights[-1] for a in [c[0], *weights[:-1]])
    rebuilt = (result[0],)
    for a, parent in zip(result[1:], parents[:-1]):
        rebuilt = add(rebuilt, mul((a,), parent))
    if rebuilt != product:
        raise ValueError("sibling product outside parent field")
    return result


def _line(*items):
    return " ".join(map(str, items))


def rows():
    """Yield canonical PHI, PERIOD and SPLIT records in ascending coefficient order."""
    phi = cyclotomics()
    for n, f in phi.items():
        yield _line("PHI", n, len(f) - 1, *f)

    if phi[17] != (1,) * 17 or set(_cosets(16)[0]) != set(range(1, 17)):
        raise ValueError("invalid cyclotomic basis or generator")
    if _cosets(2)[0] != (1, 16):
        raise ValueError("first real period must be z + z^-1")
    parents = [(-1,)]
    for t in (8, 4, 2, 1):
        orbit = [_period(coset) for coset in _cosets(t)]
        f = _minimal(orbit)
        if t == 1 and f != phi[17]:
            raise ValueError("tower did not reach Phi_17")
        yield _line("PERIOD", t, len(orbit), *f)
        cosets = _cosets(2 * t)
        for j, parent in enumerate(parents):
            left, right = orbit[j], orbit[j + len(parents)]
            if add(left, right) != parent:
                raise ValueError("period pair has incorrect sum")
            product = _reduce(mul(left, right))
            coords = _product_coordinates(product, cosets, parents)
            yield _line("SPLIT", t, j, *coords)
        parents = orbit
