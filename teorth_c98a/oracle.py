"""Independent rational replay. Python 3.10+, no third-party imports."""
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from functools import cache
from hashlib import sha256
from math import gcd
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
BASE_HASH = 'f1a6d53554df77e30b2fc91056174dcd0058b105259b0fb18fa77b19f2109a8c'
ORDER_HASH = '694d36b957fd475b6a94d6abda996cc9ecd25225522e543781bae4b1bd8c3911'
TARGET = 9126780
INCUMBENT = Fraction(1284600334185212250076625813103, 819200000000000000000000000000)
S = Fraction(100000000942659, 10**14)
L = 100000073
HEIGHT = 10**13  # lambda * h / 10**5 = L * h / HEIGHT
SIDE = 3072
UNIT = 64  # even the centres of the finest receiver boxes are integral
WIDTH = SIDE * UNIT


def check(test, reason):
    if not test:
        raise ValueError(reason)


def upper_text(x):
    a, b = divmod(-(-x.numerator*10**18 // x.denominator), 10**18)
    return f'{a}.{b:018d}'


def read_table(path):
    raw = path.read_bytes()
    check(sha256(raw).hexdigest() == BASE_HASH, 'unrecognised exterior table')
    rows = [list(map(int, line.split())) for line in raw.splitlines()]
    check(rows[0] == [96] and len(rows) == 194, 'table header')
    h, t = rows[1:97], rows[97:]
    for a in (h, t):
        check(all(len(row) == len(a) for row in a), 'table shape')
        check(a == list(map(list, zip(*a))), 'table symmetry')
    check(min(map(min, h)) >= 0 and sum(map(sum, h)) == 1445165795, 'base heights')
    for x in range(96):
        for y in range(96):
            a, b = t[x][y], t[x+1][y+1]
            check(a != b or a not in (t[x+1][y], t[x][y+1]), 'flat clock')
    return h


def arctan_bounds(n):
    # Consecutive even and odd partial sums of atan(1/n).
    lo = sum(Fraction((-1)**i, (2*i+1)*n**(2*i+1)) for i in range(20))
    return lo, lo + Fraction(1, 41*n**41)


def exterior():
    a, b = arctan_bounds(5)
    c, d = arctan_bounds(239)
    lower, upper = 16*a - 4*d, 16*b - 4*c
    check(3 < lower < upper < 4, 'Machin bounds')
    # Published V,N data. Six original levels, then the five replacement
    # levels on the changed tail. Only their rescaling is done here.
    levels = [
        (8422049967282687, 2560), (16844099800291015, 5120),
        (33688198666096682, 10240), (53901104058291237, 16384),
        (53901094566748863, 16384), (53881984410588252, 16384),
        (8422049506752382, 2560), (16844099228711172, 5120),
        (33688197573709737, 10240), (53900938126127996, 16384),
        (53872652149808660, 16384),
    ]
    factor = 3 * (S / lower)**2
    risks = [factor * Fraction(L, 10**8)**2 * Fraction(v, n*10**12)
             for v, n in levels]
    check(all(0 < x < 1 for x in risks), 'exterior inequality')
    print('exterior <=', upper_text(max(risks)))
    return factor


def no_duplicates(items):
    d = dict(items)
    check(len(items) == len(d), 'duplicate key')
    return d


def integer_list(row, size):
    return type(row) is list and len(row) == size and all(type(x) is int for x in row)


def tile(leaves):
    # Rows of 32 bits count all open elementary cells. Boxes include
    # their boundaries in the angular check.
    check(type(leaves) is list, 'leaf list')
    rows = [0]*32
    for entry in leaves:
        check(integer_list(entry, 3), 'leaf fields')
        i, j, d = entry
        check(d in (1, 2, 4, 8, 16, 32) and 0 <= i < d and 0 <= j < d, 'leaf grid')
        w = 32 // d
        bits = ((1 << w) - 1) << (i*w)
        for r in range(j*w, (j+1)*w):
            check(not (rows[r] & bits), 'overlapping leaves')
            rows[r] |= bits
    check(rows == [(1 << 32)-1]*32, 'uncovered leaf')


def read_certificate(path):
    data = json.loads(path.read_bytes(), object_pairs_hook=no_duplicates)
    check(set(data) == {'G', 'groups', 'orientation', 'leaves'}, 'schema')
    check(type(data['G']) is int and data['G'] == 32, 'subdivision')
    groups, directions, trees = data['groups'], data['orientation'], data['leaves']
    check(all(type(v) is list and len(v) == 107 for v in (groups, directions, trees)),
          'group count')
    check(integer_list(directions, 107) and all(0 <= v <= 3 for v in directions), 'clocks')
    seen = set()
    blocks = []
    for row, t, leaves in zip(groups, directions, trees):
        check(integer_list(row, 5), 'group fields')
        i, j, a, b, e = row
        check(i in (90, 91) and j in (90, 91) and 0 <= a < 32 and 0 <= b < 32, 'support')
        check(e > 0, 'nonpositive excess')
        x, y = 32*i + a, 32*j + b
        points = [(x, y, t)]
        if x != y:
            points.append((y, x, t ^ 2))
        for u, v, _ in points:
            check((u, v) not in seen, 'repeated square')
            seen.add((u, v))
        tile(leaves)
        if x != y:
            tile([[r, s, d] for s, r, d in leaves])
        blocks.append((points, e, leaves))
    check(len(seen) == 194, 'support count')
    payload = json.dumps([[g[:4] for g in groups], directions], separators=(',', ':'))
    check(sha256(payload.encode()).hexdigest() == ORDER_HASH, 'geometry, order or clocks')
    return blocks


def line_loads(h, blocks):
    # Positive sum of squares in units of 1/SIDE, weights in units of
    # 1/HEIGHT. Compute the actual line profile including all excesses.
    squares = [(32*x, 32*y, 32, L*w) for x, row in enumerate(h)
               for y, w in enumerate(row) if w]
    peak = L*max(map(max, h))
    for points, e, _ in blocks:
        for x, y, _ in points:
            squares.append((x, y, 1, e*10**8))
            peak = max(peak, L*h[x//32][y//32] + e*10**8)
    # Directions (q,r) with |r| <= q suffice by transposition. For q >= 5
    # bound the principal-coordinate integral by the largest height.
    bounds = [Fraction(peak, 5*HEIGHT)]
    for q in range(1, 5):
        for r in range(-q, q+1):
            if gcd(q, r) != 1:
                continue
            jumps = defaultdict(int)
            for x, y, w, z in squares:
                # l = q*y - r*x. At r != 0 the projected density, times
                # |r|, is a trapezoid with successive slope jumps + - - +.
                l = q*y - r*x - max(0, r*w)
                if r:
                    jumps[l] += z
                    jumps[l + abs(r)*w] -= z
                    jumps[l + q*w] -= z
                    jumps[l + (q+abs(r))*w] += z
                else:
                    jumps[l] += z*w
                    jumps[l + w] -= z*w
            prev = min(jumps)
            slope = value = best = 0
            for l in sorted(jumps):
                if r:
                    value += (l - prev)*slope
                    slope += jumps[l]
                else:
                    value += jumps[l]
                prev = l
                best = max(value, best)
            check(value == slope == 0, 'line profile')
            bounds.append(Fraction(best, max(1, abs(r))*q*SIDE*HEIGHT))
    bound = S * max(bounds)
    check(bound < 2, 'line capacity')
    print('line <=', upper_text(bound))


# For slopes m and -m, 0 < m < infinity, the angular Jacobian cancels
# the squared arclength factor. Sweep (A + B/m)^2 on both half-lines.
# Cache log of integer distances, directed downwards to within 2 units.
PREC = 1 << 96


def small_log(x, y):
    # 1 <= x/y <= 2, z = (x-y)/(x+y) <= 1/3. Compute 2 atanh(z)
    # at 16 guard bits. The omitted tail is at most 3*(1/3)^73,
    # below one guard unit. The 36 floors cost at most 36 more.
    p, q = x-y, x+y
    n, d = (2*PREC << 16)*p, q
    p2, q2 = p*p, q*q
    total = 0
    for k in range(1, 73, 2):
        total += n // (k*d)
        n *= p2
        d *= q2
    return total


LOG_TWO = small_log(2, 1)


@cache
def log_integer(x):
    check(0 < x <= WIDTH, 'log argument')
    k = x.bit_length()-1
    # k <= 17, so dropping the guard bits costs less than
    # 1 + 18*37/65536 < 2 units in all, including the series errors.
    return (k*LOG_TWO + small_log(x, 1 << k)) >> 16


def sweep(events, a, b):
    check(b == 0, 'pole at zero')
    total = 0
    u, v, last_log = 0, 1, 0
    for _, p, q, da, db in sorted(events):
        # Adjacent breakpoints u/v and p/q. Integrate rational terms
        # together, then the signed logarithm with directed errors.
        delta = p*v - q*u
        if delta < 0:
            raise ValueError('slope order')
        if delta:
            cur = log_integer(p) - log_integer(q)
            if u:
                pu, qv = p*u, q*v
                rational = delta * (a*a*pu + b*b*qv)
                cross = 2*a*b
                total += -((-PREC*rational) // (pu*qv))
                # Summing two lower and subtracting two lower log
                # approximations costs at most four units in either sign.
                total += cross*(cur - last_log) + 4*abs(cross)
            else:
                total += -((-PREC*a*a*p) // q)
            last_log = cur
            u, v = p, q
        a += da
        b += db
    check(a == 0 and u > 0, 'pole at infinity or missing events')
    total += -((-PREC*b*b*v) // u)
    check(total >= 0, 'negative integral')
    return total


def vertex(corners, x, y, cx, cy):
    # Gu's positive part in a chart reflected by eps is
    #   eps*C * (x_corner - x + eps*(y - y_corner)/m)_+.
    # For negative coefficients use the affine branch active at the
    # *centre* throughout the box. For positive ones use the vertex.
    result = 0
    for eps in (1, -1):
        events = []
        a = b = 0
        for i, j, c in corners:
            c *= eps
            dx, dy = i-x, eps*(y-j)
            if c < 0:
                u, v = i-cx, eps*(cy-j)
            else:
                u, v = dx, dy
            if v > 0 or (v == 0 and u > 0):
                a += c*dx
                b += c*dy
            if u*v < 0:
                p, q = abs(v), abs(u)
                # Denominators <= WIDTH < 2**18, so unequal slopes
                # differ by more than 2**-36. Also checked in sweep.
                jump = c if u > 0 else -c
                events.append(((p << 36)//q, p, q, jump*dx, jump*dy))
        result += sweep(events, a, b)
    return result


def add_rectangle(c, box, weight):
    x, y, r, t = box
    c[x, y] -= weight
    c[r, y] += weight
    c[x, t] += weight
    c[r, t] -= weight


def receiver(point, leaf):
    x, y, clock = point
    i, j, d = leaf
    w = UNIT // d
    l, low = x*UNIT + w*i, y*UNIT + w*j
    box = (l, low, l+w, low+w)
    # Upper bound on earlier points in this square. Keep through max
    # clock on the receiving box, including all ties.
    strip = [x*UNIT, y*UNIT, (x+1)*UNIT, (y+1)*UNIT]
    side = clock//2 + (clock % 2)*2
    strip[side] = box[side]
    # Check the retained rectangle by the clock definition independently.
    def latest(rect):
        a, b, r, t = rect
        return (-a, r, -b, t)[clock]

    a, b, r, t = strip
    check(x*UNIT <= a <= l < l+w <= r <= (x+1)*UNIT and
          y*UNIT <= b <= low < low+w <= t <= (y+1)*UNIT, 'strip inclusion')
    first = (-(x+1), x, -(y+1), y)[clock] * UNIT
    check(latest(strip) == latest(box) and
          (r-a)*(t-b) == UNIT*(latest(box)-first), 'strip clock')
    return box, tuple(strip)


def transpose(box):
    x, y, r, t = box
    return y, x, t, r


def group_task(job):
    k, h, blocks, factor = job
    # Expand the entire 2 x 2 block into disjoint positive tiles.
    # Compare those heights against the signed corrections separately.
    c = defaultdict(int)
    step = UNIT*32
    for i, row in enumerate(h):
        for j, height in enumerate(row):
            if height and not (90 <= i <= 91 and 90 <= j <= 91):
                add_rectangle(c, (i*step, j*step, (i+1)*step, (j+1)*step), L*height)
    signed = {}
    arrived = {}
    for rank, (points, e, _) in enumerate(blocks):
        for x, y, _ in points:
            base = L*h[x//32][y//32]
            signed[x, y] = e*10**8 if rank < k else -base
            arrived[x, y] = 0 if rank >= k else base + e*10**8
    for x in range(90*32, 92*32):
        for y in range(90*32, 92*32):
            base = L*h[x//32][y//32]
            z = arrived.get((x, y), base)
            check(z == base + signed.get((x, y), 0) >= 0, 'residual')
            if z:
                add_rectangle(c, (x*UNIT, y*UNIT, (x+1)*UNIT, (y+1)*UNIT), z)
    check(all(c.get((y, x), 0) == z for (x, y), z in c.items()), 'past asymmetry')
    points, e, leaves = blocks[k]
    height = L*h[points[0][0]//32][points[0][1]//32] + e*10**8
    check(height > 0, 'current height')
    maximum = 0
    for i, j, d in leaves:
        box, strip = receiver(points[0], (i, j, d))
        pieces = [strip]
        if len(points) == 2:
            mirror, partner = receiver(points[1], (j, i, d))
            check(mirror == transpose(box) and partner == transpose(strip), 'mirror strip')
            pieces.append(partner)
        # For a pair the resulting nonnegative density is symmetric.
        # Transposition preserves arclength and angular measure, so the
        # same bound applies on the mirror. No symmetry shortcut on singles.
        diagram = c.copy()
        for piece in pieces:
            add_rectangle(diagram, piece, height)
        terms = [(x, y, z) for (x, y), z in diagram.items() if z]
        l, b, r, t = box
        value = max(vertex(terms, x, y, (l+r)//2, (b+t)//2)
                    for x in (l, r) for y in (b, t))
        maximum = max(maximum, value)
        check(value * factor < PREC * (WIDTH * HEIGHT)**2, f'angular bound {k} {i} {j} {d}')
    return factor * Fraction(maximum, PREC*(WIDTH*HEIGHT)**2), k


def run(workers, table, certificate):
    h = read_table(table)
    blocks = read_certificate(certificate)
    factor = exterior()
    line_loads(h, blocks)
    total = sum(len(points)*e for points, e, _ in blocks)
    check(total == TARGET, 'excess sum')
    mass = S * Fraction(sum(map(sum, h))*L*32**2 + total*10**8, HEIGHT*SIDE**2)
    check(mass > Fraction(156811607689366, 10**14) > INCUMBENT, 'mass')
    print('mass', mass, 'gain', mass - INCUMBENT, flush=True)
    jobs = [(k, h, blocks, factor) for k in range(len(blocks))]
    jobs.sort(key=lambda job: -len(blocks[job[0]][2]))
    if workers == 1:
        answers = list(map(group_task, jobs))
    else:
        with ProcessPoolExecutor(max_workers=workers) as pool:
            answers = list(pool.map(group_task, jobs))
    check(sorted(k for _, k in answers) == list(range(107)), 'missing group')
    bound, k = max(answers)
    print('patch <=', upper_text(bound), 'group', k)
    print('PASS', sum(len(ls) for _, _, ls in blocks), 'representative boxes,',
          sum(len(ps)*len(ls) for ps, _, ls in blocks), 'including mirrors')


if __name__ == '__main__':
    run(int(sys.argv[1]) if len(sys.argv) > 1 else 4,
        HERE/'v96_c98a_record.dat', HERE/'certificate.json')
