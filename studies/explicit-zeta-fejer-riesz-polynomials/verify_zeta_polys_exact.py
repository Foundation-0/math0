"""Stand-alone audit. No procedures imported from the search."""

import importlib.util
import json
from fractions import Fraction as F
from math import factorial, isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parent
DEGREES = (20, 40, 60, 80, 100, 156)
ORDERS = (2, 3, 4, 6)
BILLION = 10**9
FLOORS = {
    0: "34.48812",
    20: "34.492475",
    40: "34.48845",
    60: "34.48822",
    80: "34.48819",
    100: "34.48818",
    156: "34.488145",
}


def check(test, why):
    if not test:
        raise ValueError(why)


def forbidden(value):
    raise ValueError("nonintegral token " + value)


def unique(items):
    obj = dict(items)
    check(len(obj) == len(items), "duplicate field")
    return obj


def read(name):
    raw = (ROOT / "results" / (name + ".json")).read_bytes()
    return json.loads(
        raw, object_pairs_hook=unique, parse_float=forbidden, parse_constant=forbidden
    )


def module(name):
    spec = importlib.util.spec_from_file_location(name, ROOT / (name + ".py"))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def integers(a):
    check(type(a) is list and all(type(v) is int for v in a), "integer vector required")


def fields(obj, keys):
    check(type(obj) is dict and set(obj) == set(keys), "field set")


def add(a, b, scale=1):
    c = a + [0] * max(0, len(b) - len(a))
    for i, w in enumerate(b):
        c[i] += scale * w
    return c


def square(a):
    c = [0] * (2 * len(a) - 1)
    for k, u in enumerate(a):
        for j, v in enumerate(a):
            c[k + j] += u * v
    return c


def ring_identity(a, terms):
    # Complex Horner evaluation in the monomial basis, with z=x+i sqrt(1-x^2).
    d = len(a) - 1
    check(type(terms) is list and len(terms) > 0, "missing square")
    lhs = [0] * (2 * d + 1)
    for weight, q in terms:
        integers(q)
        check(type(weight) is int and weight > 0, "SOS weight")
        check(len(q) == d + 1 and any(q), "SOS vector")
        A, B = [q[-1]], [0]
        for v in reversed(q[:-1]):
            A, B = add(add([v] + A, B, -1), [0, 0] + B), add(A, [0] + B)
        J = square(B)
        lhs = add(lhs, add(add(square(A), J), [0, 0] + J, -1), weight)
    prev, cur = [1], [0, 1]
    rhs = [a[0]] + [0] * (len(lhs) - 1)
    for w in a[1:]:
        rhs = add(rhs, cur, w)
        prev, cur = cur, add([0] + [2 * u for u in cur], prev, -1)
    check(lhs == rhs, "Chebyshev expansion")


def lower(num, x, y, v):
    # num >= v*(sqrt(x)-sqrt(y))^2.
    check(x >= 0 and y >= 0 and v >= 0, "radical domain")
    h = num - v * (x + y)
    return h >= 0 or h * h <= 4 * x * y * v * v


def score(a, num, floor, stech=False):
    check(type(floor) is int and floor > 0, "score type")
    lo = hi = num
    if stech:
        unit = 10**36
        k = isqrt(5 * unit**2)
        lo = F(num * (5 * unit - k - 1), 10 * unit)
        hi = F(num * (5 * unit - k), 10 * unit)
    check(
        lower(lo, a[1], a[0], F(floor, BILLION))
        and not lower(hi, a[1], a[0], F(floor + 1, BILLION)),
        "false score enclosure",
    )


def polynomial(p, d, first=False):
    fields(p, ["sos", "coeff", "floors"] + (["measure"] if first else []))
    a = p["coeff"]
    integers(a)
    check(len(a) == d + 1 and a[-1] > 0 and min(a) >= 0 and 0 < a[0] < a[1], "coefficient domain")
    ring_identity(a, p["sos"])
    f = p["floors"]
    fields(f, ["first", "landau", "height", "disc", "orders"])
    s = sum(a) - a[0]
    score(a, a[1], f["first"])
    score(a, s, f["landau"])
    score(a, s, f["height"], True)
    score(a, sum(a), f["disc"], True)
    integers(f["orders"])
    check(len(f["orders"]) == 4, "order count")
    for h, v in zip(ORDERS, f["orders"]):
        score(a, s - F(sum(a[h::h]), 2), v)
    if first:
        den = 10**48
        m = integrate(p["measure"], den, d)
        check(m[1] < 0 and max(m[2:]) <= 0, "first-coefficient dual moment")
        x, y = m[0] * den, -m[1]
        check(
            x * a[0] >= y * a[1] and x > y and lower(x, x, y, F(f["first"], BILLION)),
            "first-coefficient bound",
        )
        check(F(x, y) - F(a[1], a[0]) < F(1, 10**23), "wide dual gap")
    return a


def integrate(atoms, den, d):
    # Integer sums of w * den^k T_k(x/den), with no rounding.
    check(type(atoms) is list and 0 < len(atoms) <= 2 * d + 4, "support size")
    M = [0] * (d + 1)
    for pair in atoms:
        integers(pair)
        x, w = pair
        check(-den <= x <= den and w > 0, "measure domain")
        t, u = w, w * x
        M[0] += t
        M[1] += u
        for k in range(2, d + 1):
            t, u = u, 2 * x * u - den * den * t
            M[k] += u
    return M


def dual(w, degree):
    fields(w, ["degree", "bound", "segments"])
    check(
        type(w["degree"]) is int and w["degree"] == degree and w["bound"] == str(F(FLOORS[degree])),
        "dual target",
    )
    v = F(w["bound"])
    unit = 10**11
    left = unit
    S = 1 << 50
    for right, cert in w["segments"]:
        check(type(right) is int and left < right <= 2 * unit, "cover")
        if cert is None:
            A, B = 1, 0
        else:
            fields(cert, ["d", "cap", "atoms"])
            d, c = cert["d"], cert["cap"]
            check(type(d) is int and (d == degree if degree else 1 < d <= 600), "degree coverage")
            check(type(c) is int and c > 0, "moment cap")
            m = integrate(cert["atoms"], S, d)
            rho = [1] * (d + 1)
            if not degree:
                q = [(j * (d + 2 - j)) ** 2 for j in range(1, d + 2)]
                rho = [sum(q[i] * q[i + k] for i in range(d + 1 - k)) for k in range(d + 1)]
            for k in range(2, d + 1):
                check(rho[k] * m[k] <= (rho[0] * c) << (50 * k), "dual moment")
            A = 1 - F(m[1] * rho[1], S * c * rho[0])
            B = -F(m[0], c)
        for t in (left, right):
            check(lower(A * t + B * unit, t, unit, v), "dual endpoint")
        left = right
    check(left == 2 * unit, "uncovered ratios")


def trig_bounds(x, odd):
    terms = [x ** (2 * j + odd) / factorial(2 * j + odd) for j in range(19)]
    low = sum(terms[:18:2]) - sum(terms[1:18:2])
    return low, low + terms[-1]


def vk(a, w):
    fields(w, ["angle", "constant"])
    i, j = w["angle"], w["constant"]
    check(type(i) is type(j) is int and 0 < j and 10**15 < i < 15 * 10**14, "VK box")
    r = F(a[1], a[0])
    b = F(sum(a[1:]), a[0])
    left, right = F(i, 10**15), F(i + 1, 10**15)
    s, S = trig_bounds(left, 1)
    c, C = trig_bounds(left, 0)
    check(s**3 > r * (S - left * c), "angle left sign")
    s, S = trig_bounds(right, 1)
    c, C2 = trig_bounds(right, 0)
    check(S**3 < r * (s - right * C2), "angle right sign")
    t = F(267, 80) ** 2 * b * b * (1 + b)
    check(c > 0 and F(j, BILLION) ** 3 * C**6 < t < F(j + 1, BILLION) ** 3 * c**6, "VK constant")


def applications(comp, dirs, best, tab):
    fields(comp, ["mty", "kv", "dedekind", "rankin", "dirichlet", "repulsion"])
    deg = {
        "kv": 60,
        "disc": 60,
        "quartic": 4,
        "pair": 2,
        "shifts": 2,
        "rational16": 16,
        "kim126": 126,
        **{str(k): 40 for k in ORDERS},
    }
    fields(dirs, deg)
    a = {key: polynomial(dirs[key], d) for key, d in deg.items()}
    check(a["quartic"] == [800844, 1371600, 854600, 360000, 80000], "Khale quartic")
    check(a["shifts"] == [3, 4, 2] and a["pair"] == [6, 8, 2], "pole weights")
    check(sum(a["pair"][::2]) == sum(a["pair"][1::2]), "pair obstruction")
    check(comp["repulsion"] == ["1/4", "1/100", "37/60"], "two-zero data")
    u = F(1, 4)
    check(1 / (u + F(1, 100)) + 1 / (u + F(37, 60)) == 1 + 1 / u, "pair bound")
    kim = a["kim126"]
    check(
        dirs["kim126"]["sos"] == [[1, read("kim126")], [558390045, [1] * 127]]
        and kim[:2] == [100000000068522766698, 173754051432156542910]
        and sum(kim[1:]) == 349104688395918049548
        and min(kim[2:]) == 0,
        "Proposition 6",
    )
    check(
        best["floors"]["landau"] < dirs["kim126"]["floors"]["landau"] < 34488157000,
        "degree 126 comparison",
    )
    p = a["rational16"]
    check(
        F(p[1], p[0]) == F(865534, 497079) and F(sum(p[1:]), p[0]) == F(2919857, 828465),
        "degree 16 reference",
    )
    fields(tab, {"40", "46"})
    fields(comp["mty"], tab)
    ref = {
        "40": ("1.74600190914994", "3.56453965437134"),
        "46": ("1.74708744081848", "3.57440943022073"),
    }
    for k in tab:
        p = comp["mty"][k]
        t = polynomial(p, int(k))
        check(
            len(tab[k]) == len(t) and p["sos"] == [[1, [F(x) * 10**20 for x in tab[k]]]],
            "source squares",
        )
        for v, w in zip((t[1], sum(t[1:])), ref[k]):
            check(abs(F(v, t[0]) - F(w)) < F(1, 10**14), "printed summary")
        check(
            best["floors"]["landau"] < p["floors"]["landau"]
            and dirs["disc"]["floors"]["first"] < p["floors"]["first"],
            "MTY comparison",
        )
    fields(comp["kv"], ["40", "46", "quartic", "new"])
    for k, p in {**comp["mty"], "quartic": dirs["quartic"], "new": dirs["kv"]}.items():
        vk(p["coeff"], comp["kv"][k])
    check(comp["kv"]["new"]["constant"] + 1 <= 48158308000 < 48158800000, "(8.2) comparison")
    for i, h in enumerate(ORDERS):
        check(
            dirs[str(h)]["floors"]["orders"][i] < dirs["quartic"]["floors"]["orders"][i],
            "conductor comparison",
        )
    ded = comp["dedekind"]
    fields(ded, ["disc", "height", "both"])
    for k, p in {"disc": dirs["disc"], "height": best, "both": dirs["kv"]}.items():
        integers(ded[k])
        c1, c2, c3, c4 = ded[k]
        b = p["coeff"]
        check(
            c1 == p["floors"]["disc"] + 1 and c2 == p["floors"]["height"] + 1, "leading constants"
        )
        check(c3 == 102 and c4 == 89 and b[1] * 16 > 25 * b[0], "shift bound")
        check(
            not lower(sum(x * (40 + j) for j, x in enumerate(b)), b[1], b[0], 18 * c3)
            and not lower(2 * sum(b), b[1], b[0], c4),
            "uniform remainders",
        )
    check(
        ded["both"][0] < 12211240000
        and ded["both"][1] < 9541770000
        and ded["disc"][0] < 12211240000
        and ded["height"][1] < 9534660000,
        "Dedekind comparison",
    )

    def ceil_pair(b, num, claimed, scale):
        check(
            type(claimed) is int
            and claimed > 0
            and lower(num * scale, b[1], b[0], 2 * claimed - 2)
            and not lower(num * scale, b[1], b[0], 2 * claimed),
            "conductor or tail",
        )

    fields(comp["dirichlet"], map(str, ORDERS))
    for k, v in comp["dirichlet"].items():
        integers(v)
        q, t, e, c = v
        b = a[k]
        h = int(k)
        check(16 * b[1] > 25 * b[0] and c >= 100, "Dirichlet shift")
        ceil_pair(b, sum(x for i, x in enumerate(b) if i % h), q, BILLION)
        ceil_pair(b, sum(b[1:]), t, BILLION)
        ceil_pair(b, 2 * sum(b[2:]), e, 1)
        ceil_pair(b, 4 * sum(b) + b[0] + sum(i * x for i, x in enumerate(b)), c, 1)
    fields(comp["rankin"], map(str, (2, 3, 4, 5, 6, 8)))
    for k, v in comp["rankin"].items():
        integers(v)
        n = int(k)
        b = best["coeff"]
        old = a["shifts"]
        check(len(v) == 4 and v[3] >= 100, "Rankin tail")
        ceil_pair(b, sum(b), v[2], BILLION)
        ceil_pair(b, 4 * sum(b) + n * n * (b[0] + sum(i * x for i, x in enumerate(b))), v[3], 1)
        check(
            v[0] < v[1]
            and not lower(n * n * sum(b[1:]), b[1], b[0], F(2 * v[0], BILLION))
            and lower(n * n * sum(old[1:]), old[1], old[0], F(2 * v[1], BILLION)),
            "Rankin height",
        )


def harmonic():
    first, landau = read("first"), read("landau")
    fields(first, map(str, DEGREES))
    fields(landau, first)
    dual(read("dual_0"), 0)
    for d in DEGREES:
        k = str(d)
        polynomial(first[k], d, True)
        polynomial(landau[k], d)
        dual(read("dual_" + k), d)
        u = F(landau[k]["floors"]["landau"] + 1, BILLION)
        check(
            F(FLOORS[d]) < u < F("34.49321564" if d == 20 else "34.488992000856"),
            "Landau comparison",
        )
        print(
            "degree",
            d,
            "first floor",
            first[k]["floors"]["first"],
            "Landau floor",
            landau[k]["floors"]["landau"],
            "lower",
            FLOORS[d],
        )
    best = landau["156"]
    check(best["floors"]["landau"] + 1 <= 34488145977, "global upper")
    applications(read("comparisons"), read("directions"), best, read("tables"))
    print("Landau global", FLOORS[0], "<= inf < 34.488145977")
    print("VK asymptotic (8.2) < 48.158308, analytic direction checks passed")


def verify():
    harmonic()
    module("verify_majorants").verify(read("majorants"))
    print("Semicircle, Poisson, exponential and short-interval receipts passed, caps 10 to 60")
    module("verify_primes").verify(read("primes"))
    print("Integer range 1 to 100000000, eight bins, Chebyshev, gaps and Mertens passed")


if __name__ == "__main__":
    verify()
