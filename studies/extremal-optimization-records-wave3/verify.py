"""Exact check of the window certificate for signed autoconvolution."""
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from json import loads
from math import factorial, isqrt
from pathlib import Path
from re import fullmatch, findall

ROOT = Path(__file__).resolve().parent
LIVE = Q(100000000009, 75000000000)
BOUND = Q(10**12, 749999999769)
BUDGET = Q(231, 10**12)
HEADER = "731167e8c8e8236e8fd611fb93341dce31c44076e3c89527c69e9c47940c6987"
BANDS = ((1771,1840,360), (1840,1930,530), (1930,2100,730), (2100,2400,960),
         (2400,3000,1010), (3000,4100,1080), (4100,5700,1080), (5700,7020,1153))


class Failure(ValueError):
    pass


def check(ok, label):
    if not ok:
        raise Failure(label)


def benchmark(target):
    excess = Q(3, 4) - 1 / target
    check(LIVE < target and 0 < excess == BUDGET, "benchmark or mass budget")
    return excess


def pi_check():
    def atan(d):
        terms = [Q((-1)**i, (2*i+1)*d**(2*i+1)) for i in range(22)]
        return sum(terms), sum(terms[:-1])

    a, b = atan(5)
    c, d = atan(239)
    check(Q(PI, UNIT) < 16*a - 4*d < 16*b - 4*c < Q(PI+1, UNIT), "pi enclosure")
    check((2*Q(PI, UNIT))**4 > 24*Q(649, 10), "residual coefficient")
    check(4*Q(PI+1, UNIT) < Q(12567, 1000) and
          8*Q(PI+1, UNIT)**2 < 79, "phase bounds")


UNIT = 10**20
PI = 314159265358979323846
GRID = 512


def kernel(x, y):
    """Millisteps by powers of the degree-ten Taylor polynomial in either direction."""
    def ray(sign):
        a, b = int(Q(2*PI*sign, 1000)*y), int(Q(-2*PI*sign, 1000)*x)
        re, im = UNIT, 0
        for k in range(10, 0, -1):
            re, im = (UNIT + (a*re-b*im)//(UNIT*k), (b*re+a*im)//(UNIT*k))
        u, v = UNIT, 0
        result = []
        for _ in range(500):
            u, v = (u*re-v*im)//UNIT, (u*im+v*re)//UNIT
            result.append((u, v))
        return result
    return ray(-1)[::-1] + [(UNIT, 0)] + ray(1)


def point(side, k):
    # Parametrise each quarter of the upper circle from its real endpoint.
    t = Q(k, GRID)
    return Q(21, 20) + side*Q(3, 5)*(1-t*t)/(1+t*t), Q(6, 5)*t/(1+t*t)


def margin(values, direction, window):
    # Endpoints of each small interval get one unit of capacity each.
    # Pool the two lists after limiting the inside list to its first m entries.
    i, j = direction
    vals = [i*u-j*v for u, v in values]
    nodes = [v for pair in zip(vals, vals[1:]) for v in pair]
    if window:
        b, a, n, m = window
        left, right = 1000+2*b, 1000+2*a
        inside = nodes[left:right]
        outside = nodes[:left] + nodes[right:]
        if n == 2:
            inside += nodes[2000-right:2000-left]
            outside = nodes[:2000-right] + nodes[2000-left:left] + nodes[right:]
        eligible = outside + sorted(inside, reverse=True)[:m]
    else:
        eligible = nodes
    fill = sum(sorted(eligible+[0]*250, reverse=True)[:250])
    # Lower bound on (projected S - fill) / (|i|+|j|), before errors.
    return Q(sum(nodes)-2*fill, 2000*UNIT*(abs(i)+abs(j)))


def primary(rows, sides=(-1, 1)):
    # |K_tt| < 800 and |K_ss| < 160 for the circle parameter s.
    error = (1+Q(251, 1000))*(Q(800, 8*1000**2)+Q(160, 8*GRID**2)
                             +Q(1, 10**12)) + Q(7, 10**9)
    least = 1
    tests = 0
    for side in sides:
        x, y = point(side, 0)
        start = kernel(x, y)
        for k in range(1, GRID+1):
            u, v = point(side, k)
            stop = kernel(u, v)
            low, high = sorted([x*1000, u*1000])
            if low <= 1000:
                # One common separating direction at both ends of the arc.
                choices = [(i, 10) for i in range(11)] + [(10, j) for j in range(10)]
                for d in choices:
                    gap = min(margin(start, d, None), margin(stop, d, None))
                    if gap > error:
                        break
                check(gap > error, f"excluded arc {side} {k} {gap}")
                tests += 1
                least = min(least, gap-error)
            for lo, hi, _, b, a, n, mass, i, j, *_ in rows:
                if high < lo or low > hi:
                    continue
                gap = min(margin(data, (i, j), (b, a, n, mass)) for data in (start, stop))
                check(gap > error, f"window {lo} on arc {side} {k} {gap}")
                least = min(least, gap-error)
                tests += 1
            x, start = u, stop
    return tests, least


def layout(rows):
    check(len(rows) == 26, "window count")
    for idx, row in enumerate(rows):
        check(len(row) == 9+len(BANDS), "row length")
        lo, hi, y, b, a, n, mass, i, j, *cuts = row
        check((lo, hi) == (1000+25*idx, 1025+25*idx), "primary coverage")
        check(0 < y <= 600 and y*y+max(0, lo-1050)**2 >= 360000, "circle height")
        check(0 < b < a <= 500 and n in (1, 2) and 0 < mass < 250, "window")
        check(i or j, "direction")
        check(all(k > 0 and 2*hi*(a-b) < k*10**6 for k in cuts), "phase rotation")


def geometry(data, bands):
    check(sha256(data).hexdigest() == HEADER, "upstream header")
    obj = loads(data)
    check((obj["variant"], obj["tau"], obj["iv_eps"]) == ("Cp", "1/4", "1/1000000")
          and obj["T1"] == ["21/20", "3/5", "3/5"] and len(obj["tiles"]) == 26,
          "nested parameters")
    check(all(x < top and y > 0 for x, top, y in bands)
          and all(g[1] == h[0] for g, h in zip(bands, bands[1:])), "tile coverage")
    check(bands[0][0] > 1650, "disjoint exponents")
    check(len({tuple(map(Q, tile)) for tile in obj["tiles"].values()}) == 23, "tile count")
    for tile in obj["tiles"].values():
        c, d, a, b = [1000*Q(v) for v in tile]
        check(bands[0][0] <= c-a and c+a <= bands[-1][1], "tile extent")
        for x, top, y in bands:
            dist = max(x-c, c-top, 0)
            if dist <= a:
                check(y >= abs(d) and (dist/a)**2+((y-abs(d))/b)**2 >= 1, "band height")
        check((c+a <= 5300 and abs(d)+b <= 1078) or
              any(c <= C and abs(d) <= D and a <= A and b <= B for C,D,A,B in LARGE),
              "older contour")


LARGE = ((6440, 49, 466, 1104), (6350, 0, 670, 1000))


def old_corners():
    # All (|Re p|, |Im p|) lie below these northeast corners.
    corners = {(5300, 1078)}
    for c, d, a, b in LARGE:
        for i in range(256):
            corners.add((c+1+isqrt(a*a*(256**2-i*i))//256, d+(b*(i+1)+255)//256))
    height = 0
    for u, v in sorted(corners, reverse=True):
        if v > height:
            yield u, v
            height = v


CORNERS = tuple(old_corners())
SCALE = 10**10


def distance(u, v, r, height):
    # The squared factor is separately convex in u^2 and 1/r.
    t = v*v+2*v*height
    l = (r+t)**2
    h = (r+t+u*u)**2-4*u*u*(r-height*height)
    return 1+isqrt(max(l, h)*SCALE**2)//r


@cache
def tile_distance(x, y):
    return tuple(max(distance(u, v, x*x+j*j, min(j+5, y)) for j in range(0, y, 5))
                 for u, v in CORNERS)


@cache
def exp_upper(z):
    check(0 <= z <= 4, "exponential range")
    # Upper sum through degree 24, tail bounded by twice its first term.
    a, b = z.numerator, z.denominator
    f = 2
    for j in range(25, 0, -1):
        f = a*f + b**(26-j)*(factorial(25)//factorial(j-1))
    return Q(f, b**25*factorial(25))


@cache
def growth(a, v):
    return 1+int(SCALE*exp_upper(Q(6284*v*a, 10**9)))


def old_limits(row):
    lo, _, y, _, a = row[:5]
    radius = 2100*lo-742500
    common = [growth(a, v)*distance(u, v, radius, y) for u, v in CORNERS]
    return [1+max(g*h for g, h in zip(common, tile_distance(x, Y)))//SCALE**3
            for x, _, Y in BANDS]


def check_cell(row, index, previous, budget=BUDGET):
    lo, hi, y, b, a, n, m, _, _, *cuts = row
    x, top, Y = BANDS[index]
    k = cuts[index]
    h = Q(a-b, 1000*k)
    R = Q(12567*(y+Y), 10**6)
    phase = Q(79*(hi*hi+top*top), 10**6)
    spread = Q(79*(y*y+Y*Y), 10**6)
    z = h*R
    c4 = 1-exp_upper(z/2)*h*h*phase/30
    c5 = 1-exp_upper(3*z/5)*h*h*phase*5/192
    check(min(c4, c5) > 0, "Hermite determinants")
    loss = exp_upper(z/5)*(1+exp_upper(z/2)*h*h*spread/30)
    A = Q(649*(2100*lo-742500)*x*x, 10**13)*c5/loss
    saved = A*Q(m, 1000)**5/(2880*(n*k)**4)
    check(saved > budget, f"mass {lo} {index}")
    check(10**6*budget*previous < c5, f"tube {lo} {index}")
    return c4, c5, saved, budget*previous/c5


def read_witness():
    # Read just the literal rows. No executable definitions are interpreted.
    src = (ROOT/"SignedWindow.lean").read_text(encoding="utf-8")
    band_text = src.split("def bands : List Band := [", 1)[1].split("]", 1)[0]
    check(tuple(tuple(map(int, triple.split(","))) for triple in
                findall(r"⟨([0-9,]+)⟩", band_text)) == BANDS, "band data")
    region = src.split("def windows : List Window := [\n", 1)[1].split("⟩]\n", 1)[0]+"⟩"
    rows, caps = [], []
    for line in region.splitlines():
        match = fullmatch(r"  ⟨([-0-9,]+),\[([0-9,]+)\],\[([0-9,]+)\]⟩,?", line)
        check(match is not None, "window syntax")
        fields, cuts, limits = (list(map(int, g.split(","))) for g in match.groups())
        check(len(fields) == 9 and len(cuts) == len(limits) == len(BANDS), "data shape")
        rows.append(fields+cuts)
        caps.append(limits)
    return rows, caps


def cap_check(row, caps):
    check(caps == old_limits(row), "older factors")


def controls(data, rows, caps):
    rejected = []

    def refuse(label, test):
        try:
            test()
        except Failure as exc:
            check(str(exc).startswith(label), "unexpected rejection for "+label)
            rejected.append(label)
        else:
            raise Failure("accepted mutation "+label)

    def changed(i, j, value):
        copy = [r.copy() for r in rows]
        copy[i][j] = value
        return copy

    refuse("benchmark", lambda: benchmark(LIVE))
    refuse("benchmark", lambda: benchmark(BOUND+Q(1, 10**11)))
    refuse("upstream", lambda: geometry(data.replace(b'1/4', b'1/3'), BANDS))
    refuse("band height", lambda: geometry(data, ((1771,1840,1),)+BANDS[1:]))
    refuse("tile coverage", lambda: geometry(data, BANDS[1:3]+BANDS[4:]))
    refuse("window count", lambda: layout(rows[:-1]))
    refuse("primary coverage", lambda: layout(changed(4, 0, 1101)))
    refuse("circle height", lambda: layout(changed(7, 2, 550)))
    refuse("phase rotation", lambda: layout(changed(0, 9, 0)))
    refuse("direction", lambda: layout(changed(3, 8, 0)))
    refuse("older factors", lambda: cap_check(rows[1], [caps[1][0]-1]+caps[1][1:]))
    refuse("mass", lambda: check_cell(changed(0, 6, 1)[0], 0, caps[0][0]))
    refuse("tube", lambda: check_cell(rows[1], 0, 5000))
    refuse("Hermite", lambda: check_cell(changed(2, 16, 1)[2], 7, caps[2][7]))
    # The right endpoint is visited first. Both mutations are well-formed.
    refuse("window 1625", lambda: primary(changed(25, 6, 240)[-1:], sides=(1,)))
    refuse("window 1625", lambda: primary(changed(25, 7, 10)[-1:], sides=(1,)))
    return len(rejected)


def main():
    delta = benchmark(BOUND)
    pi_check()
    # Validate the uniform interpolation and propagation allowances.
    pi = Q(PI+1, UNIT)
    check(exp_upper(pi*Q(3,5)) < 7, "kernel norm")
    check(7*(2*pi*Q(33,20))**2 < 800 and
          7*((pi*Q(6,5))**2+pi*Q(12,5)) < 160, "derivative bounds")
    rho = Q(11, 1000)
    check(2*pi*Q(33,20)/1000+Q(4,UNIT) < rho and
          2*rho**11*UNIT < factorial(11), "Taylor step")
    check(exp_upper(rho)+Q(20,UNIT) < Q(1012,1000) and
          142*500*Q(1012,1000)**500/UNIT < Q(1,10**12), "power error")
    data = (ROOT/"header.json").read_bytes()
    geometry(data, BANDS)
    rows, caps = read_witness()
    layout(rows)
    stats = []
    for row, limits in zip(rows, caps, strict=True):
        cap_check(row, limits)
        stats.extend(check_cell(row, j, limit) for j, limit in enumerate(limits))
    count, margin_min = primary(rows)
    check(count == 1051 and len(stats) == 208, "coverage counts")
    negative = controls(data, rows, caps)
    c4, c5, saved, errors = zip(*stats)
    print(f"C1d {LIVE} -> {BOUND}  difference {BOUND-LIVE}")
    print(f"excess mass {delta}  relative gain {100*(BOUND/LIVE-1)} percent")
    print(f"arc tests {count}  normalized slack >= {int(margin_min*10**9)}/10^9")
    print(f"window-band pairs {len(stats)}  earlier corners {len(CORNERS)}")
    print(f"c4 >= {int(min(c4)*10**6)}/10^6  c5 >= {int(min(c5)*10**6)}/10^6")
    print(f"savings >= {int(min(saved)*10**15)}/10^15  tube error < {1+int(max(errors)*10**15)}/10^15")
    print(f"mutations rejected {negative} of 16")


if __name__ == "__main__":
    main()
