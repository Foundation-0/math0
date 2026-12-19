"""Check the geometric and rounding witnesses without importing the producer."""

import json
from fractions import Fraction as Q
from pathlib import Path


class Invalid(ValueError):
    """A stated value or property disagrees with the independent calculation."""


def require(ok, label):
    if not ok:
        raise Invalid(label)


def match(given, expected, label):
    # Preserve the distinction between JSON integers, booleans and strings.
    require(json.dumps(given, sort_keys=True) ==
            json.dumps(expected, sort_keys=True, default=str), label)


def apply(rows, x):
    return [sum(a * b for a, b in zip(row, x, strict=True)) for row in rows]


def scale(w, x):
    return [a * b for a, b in zip(w, x, strict=True)]


def check_dual(r):
    require(set(r) == set("kind vertices edges faces W0 W1 W2 symmetric_numerator "
                          "metric_probe metric_eigenvalue metric_numerator".split()), "fields")
    match(r["kind"], "signed_dual", "geometry tag")
    points = [[-1, 0], [1, 0], [0, Q(1, 2)], [0, Q(-1, 2)]]
    match(r["vertices"], points, "coordinates")
    edges = [[i, j] for i in range(4) for j in range(i + 1, 4) if i < 2]
    match(r["edges"], edges, "orientations")
    match(r["faces"], [[0, 1, 2], [1, 0, 3]], "triangles")

    # Each circumcenter is on x=0, equidistant from (-1,0) and its apex.
    # Add the signed areas of the sectors (vertex, midpoint, center)
    # and project the midpoint-to-center vectors onto the left normal.
    area, star, inv = [Q(0)] * 4, [Q(0)] * 5, []
    d1 = []
    for face in r["faces"]:
        height = points[face[2]][1]
        y = (height**2 - 1) / (2 * height)
        require(y * height < 0, "circumcenter outside the base")
        inv.append(1 / abs(height))
        row = [0] * 5
        for i, j in zip(face, face[1:] + face[:1], strict=True):
            k = edges.index(sorted([i, j]))
            row[k] = 1 if i < j else -1
            x0, y0 = points[i]
            x1, y1 = points[j]
            dx, dy = x1 - x0, y1 - y0
            cross = dx * (y - y0) + dy * x0
            area[i] += cross / 4
            area[j] += cross / 4
            star[k] += cross / (dx**2 + dy**2)
        d1.append(row)
    match([r["W0"], r["W1"], r["W2"]], [area, star, inv], "signed dual measures")
    require(star[0] < 0 and min(star[1:]) > 0 and area[0] < 0, "star signs")
    d0 = [[int(j == k) - int(i == k) for k in range(4)] for i, j in edges]

    def symmetric(x, w0, w2):
        div = apply(zip(*d0), scale(star, x))
        lower = scale(star, apply(d0, scale([Q(1) / w for w in w0], div)))
        upper = apply(zip(*d1), scale(w2, apply(d1, x)))
        return [a + b for a, b in zip(lower, upper, strict=True)]

    base = [1, 0, 0, 0, 0]
    numerator = symmetric(base, area, inv)[0]
    require(numerator < 0, "negative symmetric form")
    match(r["symmetric_numerator"], numerator, "signed symmetric numerator")

    # With positive outer stars the symmetric form is a sum of squares.
    # Test the metric operator W1^-1 S separately with only W1 signed.
    reciprocal = [1 / w for w in star]
    u = scale(reciprocal, apply(zip(*d1), [1, -1]))
    match(r["metric_probe"], u, "coexact probe")
    image = scale(reciprocal, symmetric(u, [1] * 4, [1] * 2))
    lam = image[0] / u[0]
    require(lam < 0 and image == [lam * a for a in u], "negative eigenpair")
    match(r["metric_eigenvalue"], lam, "metric eigenvalue")
    match(r["metric_numerator"], sum(scale(image, u)), "metric numerator")


def nearest(x):
    """Round a rational to 24 significant binary digits, ties to even."""
    if not x:
        return Q(0)
    exponent = x.numerator.bit_length() - x.denominator.bit_length()
    if abs(x) < Q(2)**exponent:
        exponent -= 1
    require(-126 <= exponent <= 127, "expected normal binary32 operand")
    unit = Q(2)**(exponent - 23)
    return round(x / unit) * unit


def decode(word):
    require(len(word) == 8 and all(c in '0123456789abcdef' for c in word), "word")
    n = int(word, 16)
    if n == 0:
        return Q(0)
    exponent = (n >> 23) & 255
    require(0 < exponent < 255, "expected finite normal or +0")
    significand = (1 << 23) | (n & 0x7fffff)
    return (-1 if n >> 31 else 1) * significand * Q(2)**(exponent - 150)


def check_cycle(r, power, middle):
    require(set(r) == set("kind epsilon flow condition exact binary32 bits".split()), "fields")
    match(r["kind"], "binary32", "rounding tag")
    eps, flow = Q(2)**(-power), [-5, middle, -4]
    match([r["epsilon"], r["flow"]], [eps, flow], "cycle input")
    w = (eps, Q(1), eps)
    d = [[1, 0], [-1, 1], [0, -1]]  # remove the pinned vertex column

    def transpose(x):
        return apply(zip(*d), scale(w, x))

    (a, b), (c, f) = [transpose(col) for col in zip(*d)]
    x, y = transpose(flow)
    low, high = a + b, a - b
    require(a == f and b == c and high > 10**6 * low > 0, "spectrum")
    match(r["condition"], high / low, "condition number")
    det = a * f - b * c
    potential = [(f * x - b * y) / det, (a * y - c * x) / det]

    # Matrix entries and weighted inputs are representable, but sums on
    # the right side and operations during elimination can lose precision.
    require(all(nearest(z) == z for z in [a, b, c, f, *scale(w, flow)]), "input precision")
    x, y = nearest(x), nearest(y)
    factor = nearest(c / a)
    pivot = nearest(f - nearest(factor * b))
    rhs = nearest(y - nearest(factor * x))
    z2 = nearest(rhs / pivot)
    z1 = nearest(nearest(x - nearest(b * z2)) / a)
    trace = {k: decode(v) for k, v in r["bits"].items()}
    require(trace == dict(diagonal=a, rhs1=x, rhs2=y, multiplier=factor,
                          pivot=pivot, reduced_rhs=rhs, alpha2=z2, alpha1=z1), "binary32 replay")

    def inner(u, v):
        return sum(scale(scale(w, u), v))

    for name, coeff in (("exact", potential), ("binary32", [z1, z2])):
        g = apply(d, coeff)
        h = [x - y for x, y in zip(flow, g, strict=True)]
        if name == "binary32":
            require(all(nearest(z) == z for z in g + h), "exact reconstruction after rounding")
        div1, div2 = transpose(h)
        cross = inner(g, h)
        gap = inner(flow, flow) - inner(g, g) - inner(h, h)
        require(gap == 2 * cross and sum(g) == 0, "gradient and energy identities")
        if name == "exact":
            require(div1 == div2 == cross == gap == 0, "rational projection")
            true_energy = inner(h, h)
        else:
            require((div1 or div2) and cross and inner(h, h) > true_energy, "energy leakage")
        match(r[name], dict(g=g, h=h, divergence=[-div1-div2, div1, div2], cross=cross,
                            energy_gap=gap, h_energy=inner(h, h)), name + " projection")


def mutations(obj, words=False):
    """Change one scalar at a time, including each recorded bit pattern."""
    for key in (obj if isinstance(obj, dict) else range(len(obj))):
        v = obj[key]
        if isinstance(v, (dict, list)):
            yield from mutations(v, key == "bits")
            continue
        if isinstance(v, int):
            obj[key] = v + 1
        elif key == "kind":
            obj[key] = "unknown"
        elif words:
            obj[key] = f"{int(v, 16) ^ 1:08x}"
        else:
            obj[key] = str(Q(v) + 1)
        yield key
        obj[key] = v


def main():
    source = Path(__file__).with_name("data") / "exceptions.jsonl"
    records = source.read_text(encoding="ascii").splitlines()
    checks = [check_dual, lambda r: check_cycle(r, 23, 9), lambda r: check_cycle(r, 22, 10)]
    require(len(records) == len(checks), "witness count")
    rejected = 0
    for line, check in zip(records, checks, strict=True):
        record = json.loads(line)
        require(json.dumps(record, sort_keys=True, separators=(",", ":")) == line, "encoding")
        check(record)
        for key in mutations(record):
            try:
                check(record)
            except Invalid:
                rejected += 1
            else:
                raise Invalid(f"accepted mutation at {key}")
        check(record)
    print(f"Signed dual and two binary32 projections verified, {rejected} mutations rejected")


if __name__ == "__main__":
    main()
