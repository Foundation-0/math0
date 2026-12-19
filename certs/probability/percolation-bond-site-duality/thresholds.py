"""Local connectivity, branching thresholds and exact counterexamples.

Power coefficients appear in increasing degree. All computations use integers
and fractions except the two explicit binary32 rounding experiments.
"""

from fractions import Fraction as Q
from math import comb, isqrt
from struct import pack, unpack


class CertificateError(ValueError):
    """A proposed witness contradicts its defining equation or sign test."""


def _check(condition, message):
    if not condition:
        raise CertificateError(message)


def _value(coeffs, x):
    return sum(c * x**i for i, c in enumerate(coeffs))


def _partitions(edges):
    """Count terminal partitions by open-edge count, forgetting the star centre."""
    counts = {key: [0] * 4 for key in ("a|b|c", "ab|c", "ac|b", "a|bc", "abc")}
    for mask in range(8):
        groups = [{v} for v in "abcx"]
        for i, edge in enumerate(edges):
            if mask & (1 << i):
                touched = [g for g in groups if not g.isdisjoint(edge)]
                groups = [g for g in groups if g.isdisjoint(edge)]
                groups.append(set().union(*touched))
        blocks = ["".join(sorted(g - {"x"})) for g in groups]
        key = "|".join(sorted(filter(None, blocks)))
        counts[key][mask.bit_count()] += 1
    return counts


def _expand(counts):
    # Coefficient of p^j in sum_k counts[k] p^k (1-p)^(3-k).
    return [sum((-1)**(j-k) * comb(3-k, j-k) * counts[k] for k in range(j+1))
            for j in range(4)]


def _match(triangle, star):
    """Compare each labelled partition after substituting q = 1-p."""
    for counts in (triangle, star):
        _check([sum(row) for row in zip(*counts.values())] == [1, 3, 3, 1],
               "partitions must exhaust all eight states")
    differences = {}
    for key in triangle:
        # Reversing the counts interchanges p and 1-p.
        lhs, rhs = _expand(triangle[key]), _expand(star[key][::-1])
        differences[key] = [a-b for a, b in zip(lhs, rhs)]
    cubic = differences["a|b|c"]
    _check(cubic == [1, -3, 0, 1], "wrong no-connection polynomial")
    _check(differences["abc"] == [-v for v in cubic], "wrong all-connected law")
    for pair in ("ab|c", "ac|b", "a|bc"):
        _check(differences[pair] == [0]*4, "labelled pair probabilities differ")
    return {"kind": "star_triangle", "triangle": triangle, "star": star,
            "triangle_minus_star_at_complement": differences}


def _identities(cubic, dual):
    # The binomial expansion computes -C(1-q) in increasing powers of q.
    reflected = [(-1)**(j+1) * sum(comb(i, j)*cubic[i] for i in range(j, 4))
                 for j in range(4)]
    _check(reflected == dual == [1, 0, -3, 1], "dual substitution failed")
    # sin(pi/18) lies strictly between sin(0) and sin(pi/6).
    # Thus 2 sin(pi/18) lies in the isolating domain (0,1), and the
    # triple-angle identity gives C(2x) = 1 - 2 sin(3 theta) = 0 there.
    scaled = [v * 2**j for j, v in enumerate(cubic)]
    sin3 = [0, 3, 0, -4]
    _check(scaled == [1] + [-2*v for v in sin3[1:]], "triple-angle mismatch")
    return {"kind": "cubic_identities", "minus_reflected": reflected,
            "triangle_at_twice_sine": scaled, "root_sum": 1}


def _sturm(poly):
    chain = [list(map(Q, poly)), [Q(i*c) for i, c in enumerate(poly) if i]]
    while len(chain[-1]) > 1:
        remainder, divisor = chain[-2].copy(), chain[-1]
        while len(remainder) >= len(divisor):
            ratio = remainder[-1] / divisor[-1]
            for offset, c in enumerate(reversed(divisor), 1):
                remainder[-offset] -= ratio * c
            while remainder and remainder[-1] == 0:
                remainder.pop()
        _check(remainder, "cubic has a repeated root")
        chain.append([-v for v in remainder])
    return chain


def _isolation(name, poly, lo, hi):
    _check(0 < lo < hi < 1 and hi-lo < Q(1, 10**15), "invalid bracket width")
    _check(_value(poly, lo) > 0 > _value(poly, hi), "missing sign change")
    chain = _sturm(poly)
    variations = []
    for x in (0, lo, hi, 1):
        values = [_value(f, x) for f in chain]
        signs = [v > 0 for v in values if v]
        variations.append(sum(a != b for a, b in zip(signs, signs[1:])))
    a, b, c, d = variations
    _check(a-d == b-c == 1, "Sturm count must be one in both intervals")
    return {"kind": name, "polynomial": poly, "bracket": [str(lo), str(hi)],
            "sturm": [list(map(str, row)) for row in chain],
            "variations_0_lo_hi_1": variations}


def _star_triangle():
    delta = _partitions(("ab", "ac", "bc"))
    star = _partitions(("ax", "bx", "cx"))
    match = _match(delta, star)
    cubic = match["triangle_minus_star_at_complement"]["a|b|c"]
    dual = [1, 0, -3, 1]
    identities = _identities(cubic, dual)
    lo, hi = Q(0), Q(1)
    for _ in range(56):
        mid = (lo+hi)/2
        if _value(cubic, mid) > 0:
            lo = mid
        else:
            hi = mid
    return [match, identities, _isolation("triangular_bond", cubic, lo, hi),
            _isolation("hexagonal_bond", dual, 1-hi, 1-lo)]


def _surfaces(triangle, hexagon):
    """Specialise the three critical surfaces in Theorem 1.1 cited in PROOFS.md.

    Four distinct values determine each homogeneous specialisation, since
    all have degree at most three. The infinite-volume theorem is an input.
    """
    square = [-1, 2]
    pc = Q(-square[0], square[1])
    _check(_value(square, pc) == 0 and pc == 1-pc, "square self-dual point")

    def triangular(a, b, c):
        return a + b + c - a*b*c - 1

    for p in (Q(0), Q(1, 4), Q(1, 2), Q(1)):
        q = 1-p
        _check(_value(square, p) == p+p-1, "square surface")
        _check(-_value(triangle, p) == triangular(p, p, p), "triangular surface")
        _check(-_value(hexagon, p) == -triangular(q, q, q), "hexagonal surface")
    return {"kind": "bond_surfaces", "square": square, "square_pc": str(pc),
            "triangle": [-c for c in triangle], "hexagon": [-c for c in hexagon]}


def _tree(d, pc):
    """Extinction in a forward subtree with d = z-1 potential children.

    Iterating F(q) = (1-p+pq)^d from zero gives the probabilities of
    extinction by successive generations. Continuity and monotonicity make
    their limit the least fixed point in [0,1]. The initial vertex has d+1
    branches, with extinction probability (1-p+pq)^(d+1).

    Set t=1-p+pq. Then F(q)-q = (1-q) (1-p S(t)) with S(t)=sum_{i<d} t^i.
    For d>=2 and p>0 the second factor decreases strictly with q, from
    (1-p)^d to 1-dp. It therefore has a root in [0,1) exactly for p>1/d.
    For p=0 extinction is certain. For d=1 the factor is identically 1-p,
    so extinction is certain below p=1 and the least fixed point at 1 is 0.
    """
    # Expand S(1-x) independently and check 1-x S(1-x) = (1-x)^d
    # coefficient by coefficient, where x=p(1-q).
    series = [(-1)**k * sum(comb(i, k) for i in range(k, d)) for k in range(d)]
    offspring = [(-1)**k * comb(d, k) for k in range(d+1)]
    _check([1] + [-a for a in series] == offspring, "factorisation failed")
    _check(pc*series[0] == 1 and series[0] == d, "incorrect critical mean")
    return {"kind": "regular_tree", "z": d+1, "pc": str(pc),
            "one_minus_x_power_d": offspring, "geometric_at_one_minus_x": series}


def _irrational(a, b, c):
    # z=4, p=1/2. Remove q-1 from (1+q)^3-8q.
    _check([-c, c-b, b-a, a] == [1, -5, 3, 1], "wrong quadratic factor")
    discriminant = b*b - 4*a*c
    _check(c < 0 < a+b+c and isqrt(discriminant)**2 < discriminant,
           "expected an irrational root in (0,1)")
    return {"kind": "irrational_extinction", "z": 4, "p": "1/2",
            "quadratic": [c, b, a], "discriminant": discriminant, "q": "sqrt(5)-2"}


def line_length(p, epsilon):
    """Return a positive L with p**L < epsilon, using exact rational inputs.

    Bernoulli's inequality gives p^(-L) >= 1+L(1-p)/p. This construction
    avoids forming huge powers even for p near one. For a real tolerance
    one can take any smaller positive rational. Every infinite cluster on
    the line contains a ray from some integer. Each such ray has probability
    zero by this bound, and there are only countably many rays.
    """
    if not all(isinstance(x, (int, Q)) for x in (p, epsilon)):
        raise TypeError("expected integer or rational parameters")
    p, epsilon = Q(p), Q(epsilon)
    if not (0 <= p < 1 and epsilon > 0):
        raise ValueError("need 0 <= p < 1 and epsilon > 0")
    return max(1, 1 + ((1/epsilon - 1)*p // (1-p)))


def _line(p, epsilon, length):
    _check(length > 0 and epsilon*(p + length*(1-p)) > p, "invalid length bound")
    probability = p**length
    _check(probability < epsilon, "line crossing too likely")
    return {"kind": "line", "pc": 1, "p": str(p), "epsilon": str(epsilon),
            "length": length, "crossing": str(probability)}


def _parity(even, odd):
    """Two edges suffice. Both events reverse truth twice along 00 < 01 < 11."""
    _check([i in even for i in (0, 1, 3)] == [True, False, True]
           and [i in odd for i in (0, 1, 3)] == [False, True, False],
           "missing reversal along the inclusion chain")

    def counts(event):
        return [sum(i.bit_count() == k for i in event) for k in range(3)]

    # Each event has positive probability on (0,1), their intersection zero.
    _check(not even & odd and counts(odd) == [0, 2, 0], "invalid parity pair")
    return {"kind": "parity", "even": counts(even), "odd": counts(odd),
            "intersection": counts(even & odd)}


def _binary32(x):
    return Q.from_float(unpack(">f", pack(">f", float(x)))[0])


def _rounding(p, length, expected):
    # For the two inputs, subtraction is exact in the wider intermediate
    # and each product of two binary32 operands also fits exactly there.
    base = _binary32(1 - _binary32(1-p))
    result = Q(1)
    for _ in range(length):
        result = _binary32(result * base)
    # Crossing a chain requires all edges. Independently sum the Bernstein
    # mass of its complement, including every possible count of open bonds.
    a, b = p.as_integer_ratio()
    failed = sum(comb(length, k) * a**k * (b-a)**(length-k) for k in range(length))
    exact = 1 - Q(failed, b**length)
    _check(exact == p**length, "chain probability mismatch")
    _check(result == expected and result != exact, "lost rounding witness")
    if expected:
        _check(1-Q(1, 2**25) < p < base == 1, "outside the rounding cell of one")
    else:
        _check(exact == Q(1, 2**150), "expected half the smallest subnormal")
    return {"kind": "binary32", "p": str(p), "length": length,
            "rounded_base": str(base), "rounded_power": str(result), "exact": str(exact)}


def records():
    p, eps = Q(3, 4), Q(1, 8)
    even = {mask for mask in range(4) if mask.bit_count() % 2 == 0}
    star = _star_triangle()
    return [
        *star,
        *(_tree(d, Q(1, d)) for d in range(1, 6)),
        _irrational(1, 4, -1),
        _line(p, eps, line_length(p, eps)),
        _parity(even, set(range(4))-even),
        _rounding(1-Q(1, 10**8), 100, 1),
        _rounding(Q(1, 2), 150, 0),
        _surfaces(star[2]["polynomial"], star[3]["polynomial"]),
    ]


def mutations():
    """Require each injected fault to fail the corresponding mathematical test."""
    delta = _partitions(("ab", "ac", "bc"))
    star = _partitions(("ax", "bx", "cx"))
    delta["ab|c"][1] -= 1
    delta["ac|b"][1] += 1
    cubic = [1, -3, 0, 1]
    faults = [
        (_match, delta, star),
        (_identities, cubic, [1, 0, -2, 1]),
        (_isolation, "triangle", cubic, Q(1, 3), Q(1, 2)),
        (_isolation, "triangle", cubic, Q(1, 3), Q(1, 3)+Q(1, 10**16)),
        (_surfaces, cubic, [1, 0, 3, 1]),
        (_tree, 3, Q(1, 4)),
        (_irrational, 1, 3, -1),
        (_line, Q(1, 2), Q(1, 2), 1),
        (_parity, {0, 2, 3}, {1, 2}),
        (_rounding, 1-Q(1, 10**6), 100, 1),
        (_rounding, Q(1, 2), 149, 0),
    ]
    for test, *args in faults:
        try:
            test(*args)
        except CertificateError:
            continue
        raise RuntimeError(f"undetected mutation in {test.__name__}")
    return len(faults)
