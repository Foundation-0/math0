"""Check the limits of the representations without importing their producer."""

from copy import deepcopy
from fractions import Fraction as Q
from math import comb


def require(test, message):
    if not test:
        raise ValueError(message)


def rational(s):
    require(type(s) is str and str(Q(s)) == s, "canonical rational")
    return Q(s)


def net_from(strings):
    net = [tuple(map(rational, row)) for row in strings]
    require(len(net) >= 2 and all(len(p) == len(net[0]) >= 2 for p in net),
            "control polygon dimensions")
    return net


def value(net, t):
    n = len(net) - 1
    weights = [comb(n, i) * t**i * (1-t)**(n-i) for i in range(n+1)]
    return tuple(sum(x*w for x, w in zip(axis, weights)) for axis in zip(*net))


def polynomial(row):
    net = net_from(row["controls"])
    n = len(net) - 1
    r = list(map(rational, row["residual"]))
    require(len(net[0]) == 2 and len(r) == 2*n+1, "residual dimension")
    for j in range(n, -1, -1):
        lead = [sum((-1)**(j-i) * comb(n, i) * comb(n-i, j-i) * a[i]
                    for i in range(j+1)) for a in zip(*net)]
        if any(lead):
            break
    require(type(row["degree"]) is int and j == row["degree"] > 0
            and lead == list(map(rational, row["lead"])),
            "actual degree and leading vector")
    require(r[2*j] == sum(a*a for a in lead) == rational(row["top"]) > 0
            and not any(r[2*j+1:]), "leading obstruction")
    # Equality at 2n+1 distinct arguments determines the whole residual.
    for i in range(2*n+1):
        t = Q(i, 2*n)
        x, y = value(net, t)
        h = 0
        for c in reversed(r):
            h = h*t + c
        require(h == x*x + y*y - 1, "circle residual polynomial")


def difference(net):
    return [tuple(b-a for a, b in zip(p, q)) for p, q in zip(net, net[1:])]


def envelope(row):
    previous = None
    radii = []
    for step in row["polygons"]:
        require(step.keys() == {"controls", "radius2", "second2"}, "polygon fields")
        net = net_from(step["controls"])
        n = len(net) - 1
        require(n >= 2, "envelope degree")
        second = difference(difference(net))
        size = max(sum(z*z for z in d) for d in second)
        radius = rational(step["radius2"])
        require(size == rational(step["second2"]) and radius * 64 == n*n*size,
                "second difference radius")
        if previous is not None:
            require(len(previous) == n, "degree step")
            for j in range(n+1):
                t = Q(j, n)
                require(value(net, t) == value(previous, t), "elevation identity")
            # n here is the *new* degree. Check the second-difference map.
            old = difference(difference(previous))
            zero = (0,) * len(net[0])
            for i, d in enumerate(second):
                a = old[i-1] if i else zero
                b = old[i] if i < len(old) else zero
                require(tuple(n*x for x in d) ==
                        tuple(i*x + (n-2-i)*y for x, y in zip(a, b)), "difference map")
            require(radius * (n-1)**2 <= radii[-1] * (n-2)**2, "envelope contraction")
            require(radius < radii[-1] or radius == radii[-1] == 0, "strict bound")
        else:
            first = net
        radii.append(radius)
        previous = net
    require(len(radii) >= 2, "elevation sequence")
    if first == [(-1, 0), (0, 1), (1, 0)]:
        # y(t) = 1/2 - (2t-1)^2/2. The original middle vertex has
        # distance >= 1/2 from the curve. Equality holds at t=1/2.
        require(value(first, Q(1, 2)) == (0, Q(1, 2))
                and radii[0] == Q(1, 4) and radii[1] < Q(1, 4), "strict distance")


def det(a, b):
    return a[0]*b[1] - a[1]*b[0]


def cubic(row):
    net = net_from(row["controls"])
    ts = list(map(rational, row["events"]))
    require(len(net) == 4 and len(net[0]) == 2 and ts and all(0 < t < 1 for t in ts),
            "cubic domain")
    counts = []
    for points in (net, [value(net, Q(i, 3)) for i in range(4)]):
        last = total = 0
        for _, y in points:
            if y:
                total += last*y < 0
                last = y
        counts.append(total)
    require(row["variations"] == counts and counts[1] <= counts[0]
            and all(type(x) is int for x in row["variations"]), "cubic sign changes")
    derivatives = [net]
    for degree in (3, 2, 1):
        derivatives.append([tuple(degree*x for x in p)
                            for p in difference(derivatives[-1])])
    jets = [[value(poly, t) for poly in derivatives] for t in ts]
    require(jets == [[tuple(map(rational, v)) for v in jet] for jet in row["jets"]],
            "position and derivative jets")
    if row["kind"] == "inflection":
        _, v, a, jerk = jets[0]
        # The derivative of det(C', C'') is det(C', C''').
        require(len(ts) == 1 and det(v, a) == 0 and det(v, jerk) != 0,
                "simple sign reversal of curvature")
        return
    # The first and last edges cross properly. The x-coordinate turns back.
    def side(i, j, k):
        a, b = difference([net[i], net[j], net[k]])
        return det(a, b)

    require(side(0, 1, 2)*side(0, 1, 3) < 0 and side(2, 3, 0)*side(2, 3, 1) < 0,
            "crossing control edges")
    velocity = derivatives[1]
    require(velocity[0][0] < 0 < velocity[-1][0], "nonmonotone x")
    if row["kind"] == "loop":
        require(len(ts) == 2 and ts[0] < ts[1] and jets[0][0] == jets[1][0]
                and det(jets[0][1], jets[1][1]) != 0, "transverse intersection")
    else:
        _, v, a, jerk = jets[0]
        require(len(ts) == 1 and v == (0, 0) and det(a, jerk) != 0, "ordinary cusp")


def quantize(x):
    """Round a rational to 24 significant bits, nearest with ties to even.

    These traces only need normal numbers and zero. Reject values outside
    that range so extending the corpus cannot silently change the semantics.
    """
    if not x:
        return Q(0)
    x = Q(x)
    exponent = abs(x.numerator).bit_length() - x.denominator.bit_length()
    if abs(x) < Q(2)**exponent:
        exponent -= 1
    require(-126 <= exponent <= 127, "binary32 normal exponent")
    step = Q(2)**(exponent - 23)
    result = round(x / step) * step
    require(abs(result) < 2**128, "binary32 overflow")
    return result


def decode(bits):
    word = int(bits, 16)
    require(bits == f"{word:08x}" and 0 <= word < 2**32, "binary32 word")
    if word == 0:
        return Q(0)
    exponent = (word >> 23) & 255
    require(0 < exponent < 255, "normal binary32")
    significand = (1 << 23) + (word & 0x7fffff)
    return (-1)**(word >> 31) * significand * Q(2)**(exponent - 150)


def binary32(row):
    p = row["controls"]
    require(all(type(a) is int and abs(a) <= 1 for a in p), "binary32 controls")
    t = rational(row["t"])
    n = len(p)-1
    require(quantize(t) == t and Q(9, 10) < t < 1 and n >= 20, "near-endpoint grid")
    exact, = value([(a,) for a in p], t)
    require(exact == rational(row["exact"]), "exact Bernstein sum")
    coefficients = list(map(decode, row["power_bits"]))
    require(len(coefficients) == n+1, "power vector")
    for j, expected in enumerate(coefficients):
        s = Q(0)
        for i in range(j+1):
            entry = comb(n, i) * comb(n-i, j-i) * (-1)**(j-i)
            s = quantize(s + quantize(p[i] * quantize(entry)))
        require(s == expected, "rounded power conversion")
    h = Q(0)
    for a in reversed(coefficients):
        h = quantize(a + quantize(t*h))
    work = list(map(Q, p))
    for length in range(n, 0, -1):
        for j in range(length):
            work[j] = quantize(quantize(t*work[j+1]) + quantize((1-t)*work[j]))
    require(h == decode(row["horner"]) and work[0] == decode(row["casteljau"]),
            "rounded evaluations")
    require(abs(exact-h) == rational(row["power_error"]) > 1000 * abs(exact) > 0
            and abs(exact-work[0]) == rational(row["casteljau_error"])
            and work[0] == quantize(exact), "cancellation vs correct rounding")
    if not any(p[1:]):
        require(work[0] == exact, "dyadic equality")


def check(row):
    fields = {
        polynomial: {"controls", "degree", "lead", "residual", "top"},
        envelope: {"polygons"},
        cubic: {"controls", "events", "jets", "variations"},
        binary32: {"controls", "t", "exact", "power_bits", "horner", "casteljau",
                   "power_error", "casteljau_error"},
    }
    handlers = {"polynomial": polynomial, "envelope": envelope, "binary32": binary32,
                "loop": cubic, "cusp": cubic, "inflection": cubic}
    try:
        handler = handlers[row["kind"]]
        require(row.keys() == fields[handler] | {"kind"}, "witness fields")
        handler(row)
    except (TypeError, KeyError, IndexError, ZeroDivisionError) as exc:
        raise ValueError("malformed witness") from exc


def mutations(row):
    """Change only well-typed mathematical fields, bypassing file hashes."""
    kind = row["kind"]
    if kind == "polynomial":
        cases = [("top",), ("degree",), ("residual", 1), ("lead", 0)]
    elif kind == "envelope":
        cases = [("polygons", 1, key) for key in ("radius2", "second2")]
        cases.append(("polygons", 1, "controls", 1, 0))
    elif kind == "binary32":
        cases = [("exact",), ("casteljau_error",), ("power_error",),
                 ("power_bits", 2), ("horner",), ("casteljau",)]
    else:
        cases = [("jets", 0, 1, 0), ("events", 0), ("controls", 0, 0), ("variations", 1)]
    for path in cases:
        bad = deepcopy(row)
        node = bad
        for i in path[:-1]:
            node = node[i]
        key = path[-1]
        if path[0] in ("horner", "casteljau", "power_bits"):
            node[key] = f"{int(node[key], 16) ^ 1:08x}"
        elif type(node[key]) is int:
            node[key] += 1
        else:
            node[key] = str(Q(node[key]) + Q(1, 101))
        yield ".".join(map(str, path)), bad
