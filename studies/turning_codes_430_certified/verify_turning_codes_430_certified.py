#!/usr/bin/env python3
"""Independent exact audit of the two-cut all-left path bound. Python >=3.10.

Only data (dense rows, subdivision choices, comparison fingerprints and test
coordinates) are transcribed. No imports or calls to the discovery code.
A split hint can be arbitrary. Acceptance requires a complete tree and two
interval checks per terminal prism. See the accompanying proof.
"""
import hashlib
from functools import cache
from itertools import product
from math import gcd, factorial, prod


def certify(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


def fingerprint(data):
    return hashlib.sha256(repr(data).encode()).hexdigest()


def up(a, b):
    return -((-a) // b)


S44 = 1 << 44
S96 = 1 << 96


def series96(a, b, length):
    """Bounds for -log(1-a/b). Each power loses <2 units, each term <3.
    Tail <1 unit under the checked inequality, by geometric summation.
    """
    certify(0 <= 2*a <= b and b > 0, "log reduction")
    certify(2 * S96 * a**(length+1) < (length+1) * b**(length+1), "log tail")
    if not a:
        return 0, 0
    power, total = S96, 0
    for j in range(1, length+1):
        power = power * a // b
        total += power // j
    return total, total + 3*length + 1


GRID96 = [series96(j, 1024+j, 104) for j in range(1025)]


def verified_table44():
    tab = []
    for low, high in GRID96[::8]:
        a, b = low >> 52, up(high, 1 << 52)
        certify(a == b == 0 or b == a+1, "44-bit adjacent bracket")
        tab.append((a, b))
    certify(fingerprint(tab) == 'a7061a710f5e54558b9333c98e809ca0e17bb923034bb6e85ff22569909e64c4',
            "discovery table differs")
    return tab


GRID44 = verified_table44()


@cache
def audit_xlog(n):
    """Both brackets on n log n. Independently validate each 44-bit enclosure."""
    if not n:
        return (0,)*4
    certify(n > 0, "negative log argument")
    e = n.bit_length()-1
    scaled = n << 10
    slot = scaled >> e
    residual = scaled - (slot << e)
    lo96, hi96 = series96(residual, scaled, 10)
    lo96 += GRID96[slot-1024][0] + e*GRID96[-1][0]
    hi96 += GRID96[slot-1024][1] + e*GRID96[-1][1]
    slot //= 8
    center = slot << (e+3)
    lo, hi = GRID44[slot-128]
    lo += e*GRID44[-1][0]
    hi += e*GRID44[-1][1]
    if scaled != center:
        p, q = scaled-center, scaled+center
        certify(0 < 257*p < q, "atanh reduction")
        left, right = (2*S44*p)//q, up(2*S44*p, q)
        for j in (1, 3, 5):
            if j > 1:
                left = left*p*p // (q*q)
                right = up(right*p*p, q*q)
            lo += left//j
            hi += up(right, j)
        hi += 1 + right//65536
    certify((lo << 52) <= lo96 <= hi96 <= (hi << 52), ("log containment", n))
    return n*lo, n*hi, n*lo96, n*hi96


def audit_ln(n):
    certify(n > 0, "log of zero")
    return tuple(term//n for term in audit_xlog(n))


def audit_reciprocal(scale):
    # Alternating series through a positive term bounds exp(-1) from above.
    denom = factorial(36)
    top = sum((-1)**j * (denom//factorial(j)) for j in range(37))
    return up(top*scale, denom)


REC44, REC96 = map(audit_reciprocal, (S44, S96))
certify(REC44 == 6471803571004, "reciprocal upper bound")


def audit_small_range():
    l43, l10 = audit_ln(43), audit_ln(10)
    fact = 0
    excess = []
    for n in range(1, 69174):
        fact += audit_ln(n)[1]
        if n >= 3:
            margin = fact - n*(l43[0]-l10[1]) - 105000*audit_ln(n+1)[0]
            certify(margin < 0, ("finite range", n))
            excess.append((margin, n))
    certify(len(excess) == 69171 and max(excess)[1] == 3, "finite range endpoints")
    print("Small sizes checked", len(excess), "maximum excess times 2^44 and n", max(excess))
    audit_ln(10**9)


# Root vertices in eighths. Index 6 is only used on the first side.
XY8 = ((0,0), (0,4), (4,4), (0,2), (2,4), (2,2), (1,1))
DEN = 1440


def root_cover(side):
    def midpoint(i, j, k):
        certify(all(a+b == 2*c for a,b,c in zip(XY8[i], XY8[j], XY8[k])), "midpoint")
    midpoint(0,1,3)
    midpoint(1,2,4)
    midpoint(0,2,5)
    midpoint(0,5,6)
    cells = [(0,3,5), (3,1,4), (5,4,2), (3,4,5)]
    if side == 0:
        cells[:1] = [(0,3,6), (6,3,5)]
    def area(tri):
        (x,y),(u,v),(s,t) = (XY8[k] for k in tri)
        return abs((u-x)*(t-y)-(v-y)*(s-x))
    certify(sum(map(area,cells)) == area((0,1,2)) == 16 and min(map(area,cells)) > 0,
            "base triangulation")
    return list(product(cells, range(2), range(2)))


def populations(size, x, y, z, left, right):
    """Integer bucket counts with size points per sector. left/right are rank cuts."""
    certify(0 <= x <= y <= z <= size and 2*y <= size, "outside fundamental region")
    certify(0 <= left <= size-y and 0 <= right <= y, "cut sizes")
    counts = (size-x, x, y, size-y, size-z, z, x, left, size-x-left,
              size-y-left, left, right, y-right, y-right, z-y+right, size-z)
    certify(min(counts) >= 0 and sum(counts) == 6*size, "bucket conservation")
    return counts


def audit_marginals(row, incidence):
    certify(len(row) == 110 and min(row) >= 0 and 3*sum(row) == DEN, "row dimensions or weight")
    return tuple(sum(row[i] for i in indices) for indices in incidence)


def edge_indices(columns):
    pairs = {}
    turns = set()
    for col, triple in enumerate(columns):
        for k in range(3):
            path = triple[k:] + triple[:k]
            pairs.setdefault(path[:2], []).append(col)
            turns.add(path)
    certify(len(pairs) == 108 and len(turns) == 330, "pair and triple support")
    return tuple(pairs.values())


def audit_rows(side, columns):
    expected = ('4aa025246b3f639dc2ce2865f5a39201ed7dd61d96add5f5fc125a8880b352dc',
                '2b0656f50099c75a835755bca786f23134e4d377dacc40eb533bb5d499051f6f')
    certify(fingerprint(columns) == expected[side], "cycle indexing")
    incidence = [[i for i,c in enumerate(columns) if b in c] for b in range(16)]
    rows = {}
    entries = 0
    keys = product(range(7-side), range(2), range(3), range(3))
    for key, line in zip(keys, AUDIT_DATA[side].strip().splitlines(), strict=True):
        v,t,u,w = key
        row = tuple(map(int, line.split()))
        b = audit_marginals(row, incidence)
        x, y = (30*k for k in XY8[v])
        correct = populations(240, x, y, 240 if t else y, u*(240-y)//2, w*y//2)
        certify(b == correct, ("knot marginal", side, key))
        entries += sum(bool(n) for n in row)
        rows[key] = row
    certify(entries == (5714,4841)[side], "sparse entries")
    # Move one unit without changing total weight. Conservation alone must reject.
    test = list(rows[0,0,0,0])
    i = test.index(max(test))
    test[i] -= 1
    test[(i+1)%110] += 1
    certify(audit_marginals(test, incidence) != populations(240,0,0,0,0,0), "missed unit transfer")
    print(("LE", "GE")[side], "rows/entries/marginals", len(rows), entries, 16*len(rows))
    return rows, incidence


def audit_power(side, rows, incidence, pairs):
    """Compare exp(D*J) for all knots by cross multiplication."""
    def powers(vector):
        return prod(k**k for k in vector if k)
    worst = []
    peak, den, failures = 0, 1, 0
    for key, w in rows.items():
        b = audit_marginals(w, incidence)
        f = [sum(w[i] for i in ids) for ids in pairs]
        top = DEN**DEN * powers(w)**3
        bottom = powers(b)*powers(f)
        certify(10**DEN*top < 43**DEN*bottom, "power test")
        failures += 4**DEN*top > 17**DEN*bottom
        if top*den > peak*bottom:
            peak, den, worst = top, bottom, [key]
        elif top*den == peak*bottom:
            worst.append(key)
    expected = [(0,1,2,r) for r in range(3)] if side else [(6,1,2,2)]
    certify(worst == expected and failures == (5,4)[side], "knot comparison")
    print("Worst knots", worst, "rows exceeding log(17/4)", failures)


def dual_hi(q, b, w, f):
    """Bound both objectives directly from the integer histograms."""
    hi44, hi96 = audit_xlog(q)[1::2]
    for c in w:
        if c:
            z = audit_xlog(c)
            hi44 += 3*z[1]
            hi96 += 3*z[3]
    for c in b+f:
        if c:
            z = audit_xlog(c)
            hi44 -= z[0]
            hi96 -= z[2]
    return up(hi44,q), up(hi96,q)


def defects(lo, hi, q):
    if lo == hi:
        return 0, 0
    a, b = up(hi*REC44, q), up(hi*REC96, q)
    if lo:
        den = 8*lo*q
        span = (hi-lo)**2
        a, b = min(a, up(span*S44, den)), min(b, up(span*S96, den))
    return a, b


def primitive(vec):
    common = gcd(*vec)
    return tuple(x//common for x in vec)


def exact_div(n, d):
    q, r = divmod(n, d)
    certify(r == 0, "nonintegral scaling")
    return q


def inspect_tree(side, columns, rows, incidence):
    """Replay geometric bisections independently of the split heuristic."""
    stream = iter(AUDIT_SPLITS[side])
    digest = hashlib.sha256()
    target = tuple(audit_ln(43)[k] - audit_ln(10)[k+1] for k in (0,2))
    pairs = edge_indices(columns)
    worst = [-10*S44, -10*S96]
    geometric = {}
    nodes, deepest, local = 0, 0, 0
    root_sizes = {}
    roots = []
    flows = {idx:{c:n for c,n in zip(columns,row) if n} for idx,row in rows.items()}
    audit_power(side, rows, incidence, pairs)
    for tri, start3, start4 in reversed(root_cover(side)):
        indices = list(product(tri, range(2), range(start3,start3+2), range(start4,start4+2)))
        sparse = [tuple((i,a) for i,a in enumerate(rows[idx]) if a) for idx in indices]
        roots.append([flows[idx] for idx in indices])

        @cache
        def corner(p, t, u, v):
            denom = prod(map(sum, (p,t,u,v)))
            q = DEN*denom
            w = [0]*110
            weight = 0
            for (r,a,b,c), knot in zip(product(p,t,u,v), sparse, strict=True):
                coef = r*a*b*c
                weight += coef
                if coef:
                    for j,value in knot:
                        w[j] += value*coef
            certify(weight == denom and 3*sum(w) == q, "partition of unity")
            counts = tuple(sum(w[j] for j in items) for items in incidence)
            state = tuple(sum(w[j] for j in items) for items in pairs)
            certify(sum(state) == q, "state mass")
            size = q//6
            x,y = (exact_div(sum(p[i]*XY8[k][coord] for i,k in enumerate(tri))*size, 8*sum(p))
                   for coord in range(2))
            z = y + exact_div(t[1]*(size-y), sum(t))
            u3, u4 = start3*sum(u)+u[1], start4*sum(v)+v[1]
            actual = populations(size,x,y,z,exact_div(u3*(size-y),2*sum(u)),exact_div(u4*y,2*sum(v)))
            certify(actual == counts, "interpolated bucket counts")
            key = primitive((size, x, y, z, exact_div(size*u3,2*sum(u)), exact_div(size*u4,2*sum(v))))
            flow = primitive((q,*w))
            certify(geometric.setdefault(key, flow) == flow, "inconsistent shared face")
            return q, counts, dual_hi(q, counts, w, state)

        def descend(triangle, axes, depth):
            nonlocal nodes, deepest
            nodes += 1
            deepest = max(deepest, depth)
            hint = int(next(stream))
            certify(0 <= hint <= 6, "unknown subdivision")
            bd = sum(triangle[0])
            (a,b,_),(c,d,_),(e,f,_) = triangle
            certify(all(min(p) >= 0 and sum(p) == bd for p in triangle) and
                    (c-a)*(f-b)-(d-b)*(e-a) == bd, "triangle inclusion/area")
            certify(all(0 <= k < s for s,k in axes) and bd*prod(s for s,k in axes) == 1 << depth,
                    "box inclusion/volume")
            q = DEN << depth
            # Each axis is a dyadic cell [k/s,(k+1)/s] in local coordinates.
            ends = [[primitive((s-i,i)) for i in (k,k+1)] for s,k in axes]
            data = [corner(*p) for p in product(map(primitive,triangle), *ends)]
            certify(len(data) == 24 and all(q%r == 0 for r,_,_ in data), "corner denominator")
            values = [tuple(x*(q//r) for x in bs) for r,bs,_ in data]
            diff = [defects(min(col),max(col),q) for col in zip(*values)]
            h = [max(val[i] for _,_,val in data) for i in range(2)]
            ub = [h[i]+sum(p[i] for p in diff)-target[i] for i in range(2)]
            fields = tuple(v for s,k in axes for v in (s,k,k+1))
            receipt = (tri,start3,start4,bd,triangle,*fields,h[0],tuple(p[0] for p in diff),ub[0])
            digest.update((repr(receipt)+'\n').encode())
            certify(ub[1] <= ub[0] << 52, "independent interval dominance")
            certify((ub[0] < 0) == (hint == 0), "discovery split/stop decision")
            if not hint:
                certify(max(ub) < 0, "open leaf")
                for i in range(2):
                    worst[i] = max(worst[i],ub[i])
                return 1, 1 << (64-depth)
            certify(depth < 64, "depth cap")
            children = []
            if hint <= 3:
                i,j = ((0,1),(1,2),(0,2))[hint-1]
                m = tuple(x+y for x,y in zip(triangle[i], triangle[j]))
                for replace in (i,j):
                    child = tuple(m if k == replace else tuple(2*x for x in p)
                                  for k,p in enumerate(triangle))
                    children.append((child,axes))
            else:
                i = hint-4
                s,k = axes[i]
                for bit in (1,0):
                    child = axes[:i]+((2*s,2*k+bit),)+axes[i+1:]
                    children.append((triangle,child))
            (n1,v1),(n2,v2) = (descend(t,axes1,depth+1) for t,axes1 in children)
            certify(v1 == v2 == 1 << (63-depth), "child volume")
            return n1+n2, v1+v2

        count, mass = descend(((1,0,0),(0,1,0),(0,0,1)), ((1,0),)*3, 0)
        certify(mass == 1 << 64, "root volume")
        root_sizes[tri,start3,start4] = count
        local += corner.cache_info().currsize
        corner.cache_clear()
    leaves = sum(root_sizes.values())
    certify(next(stream, None) is None and nodes == 2*leaves-len(roots), "tree accounting")
    expected = ('eb947adcad34938ea7e52faa463d5187137a30324ba6c63b6f6ab85c5fc6d0f3',
                '09177898bf2b732fec032c859f6ee4c6772ae08d26dcdeae5639507a177519a4')
    certify(digest.hexdigest() == expected[side], ("discovery trace", digest.hexdigest()))
    certify((leaves, local, worst[0]) == ((11695,36442,-5912137),(6401,20787,-17351628))[side],
            "leaf receipt")
    certify(len(geometric) == (25547,13860)[side], "geometric corner count")
    print("Nodes/leaves/depth/local corners/points", nodes, leaves, deepest, local, len(geometric))
    print("Worst excess numerators, scales 2^44 and 2^96", *worst)
    print("Leaves in root order", [root_sizes[key] for key in root_cover(side)])
    print("44-bit node trace SHA-256", digest.hexdigest())
    return roots, flows


# Fine bin j+6 is antipodal to bin j.
from itertools import combinations as _g_combinations, permutations as _g_permutations

_G_BIN = tuple(j for j in range(12) for _ in range(1 + (7 <= j <= 10)))


def _g_need(ok, where):
    if not ok:
        raise ValueError(("geometry", where))


def _g_orient(p, q, r):
    x, y = p
    u, v = q
    a, b = r
    return (x - a) * (v - b) - (y - b) * (u - a)


@cache
def _g_generate(le):
    """Infer every column from depth comparisons and angular ranks."""
    # (x,y)=(-at,-a),(-bs,-b),(cr,c) with t>s and a,b,c>0.
    # Upper third point: ab(t-s)+bc(r-s)+ac(t-r).
    # For a lower middle ray, negate c to get
    # b(a-c)(r-s)+a(b-c)(t-r), with t>r>s.
    cut = {i: (_G_BIN[i] - 7) // 2 for i in range(7, 15)}

    def nearer(i, j):
        return i % 2 == 1 and j % 2 == 0 and (
            cut[i] == cut[j] or (cut[i] < cut[j]) == le)

    classes = {}
    for i, j, k in _g_combinations(range(16), 3):
        l, m, h = (_G_BIN[u] for u in (i, j, k))
        if max(m - l, h - m, 12 + l - h) < 6:
            classes[i, j, k] = "around"
        elif i < 6 and j in cut and k in cut and m < h:
            if (nearer(j, k) and l < h - 6) or (nearer(k, j) and l > m - 6):
                if cut[j] == cut[k]:
                    kind = "first" if not cut[j] else "second"
                else:
                    kind = "median" if m // 2 == h // 2 else "cross"
                classes[i, j, k] = kind
        elif i in cut and k in cut and l < m < h:
            if nearer(j, i) and nearer(j, k):
                classes[i, k, j] = "near"
            elif nearer(i, j) and nearer(k, j):
                classes[i, j, k] = "far"
    kinds = ("around", "first", "second", "cross", "median", "near", "far")
    _g_need(tuple(list(classes.values()).count(k) for k in kinds)
            == (84, 6, 6, 7, 3, 2, 2) and len(classes) == 110, "classes")
    return classes


def geometry_check_points(points, origin, axis, c3, c4, le):
    """One arbitrary integer representative per bucket, in bucket order.

    axis points along the first ray. Both thresholds are in units of
    abs(det(axis, point-origin)). The strict tests include the fine fan,
    distinct slopes (also across opposite sectors), and general position.
    """
    classes = _g_generate(le)
    _g_need(all(type(x) is int for p in (*points, origin, axis, (c3,c4)) for x in p), "integers")
    _g_need(len(points) == 16 and min(c3, c4) > 0 and
            (c3 <= c4 if le else c4 <= c3), "fan inputs")
    dx, dy = axis
    heights = [dx * (y-origin[1]) - dy * (x-origin[0]) for x, y in points]
    _g_need(all((h > 0 if i < 6 else h < 0) for i, h in enumerate(heights)),
            "half-plane")
    for i in range(7, 15):
        threshold = c3 if i <= 10 else c4
        _g_need((-heights[i] - threshold) * (-1 if i % 2 else 1) > 0,
                ("cut", i))
    for i, j in _g_combinations(range(16), 2):
        # Multiply by the two Y signs to fold the directions modulo pi.
        d = _g_orient(origin, points[i], points[j])
        if (i < 6) != (j < 6):
            d = -d
        _g_need(d != 0 and d * (_G_BIN[j] % 6 - _G_BIN[i] % 6) >= 0,
                ("rank", i, j))
    _g_need(all(_g_orient(*triple) != 0 for triple in _g_combinations(points, 3)),
            "general position")
    for word, kind in classes.items():
        a, b, c = (points[i] for i in word)
        _g_need(_g_orient(a, b, c) > 0, ("right turn", word))
        if kind == "around":
            _g_need(min(_g_orient(origin, a, b), _g_orient(origin, b, c),
                        _g_orient(origin, c, a)) > 0, ("enclosure", word))
        if kind in ("near", "far"):
            u, m, v = (points[i] for i in sorted(word))
            # u,v bound the angular interval. Check which side of uv contains m.
            _g_need(_g_orient(origin, u, m) > 0 and _g_orient(origin, m, v) > 0
                    and _g_orient(origin, u, v) > 0
                    and (_g_orient(u, v, m) > 0) == (kind == "near"), word)
    return len(classes)


def _g_instance(le, k):
    # Distinct small signed residues of Y and X = Y^2 mod Q force GP.
    # Different scales squeeze ray gaps, distances to cuts and radial ratios.
    q = 1 << 20
    tight = k < 2
    low = 10**4 if tight else 1 << (2 + k % 59)
    high = 10**8 if tight else low << (k % 97)
    c3, c4 = (low, high) if le else (high, low)
    shear = (1 << (k % 149)) - 1
    v = k % 5 - 2
    axis = (1 + v*shear, v)
    o = (shear - k, k**3)
    points = []
    for i, f in enumerate(_G_BIN):
        if 7 <= f <= 10:
            base = c3 if f < 9 else c4
            depth = base
            if not tight and (k+i) % 3 == 0:
                depth = 1 if i % 2 else base << (k % 137)
            y = -q*depth + (i+1 if i % 2 else -i-1)
        else:
            depth = 10**15 if tight else 1 << ((43*i+29*k) % 131)
            y = (q*depth + i+1) * (1 if i < 6 else -1)
        offset = i if k % 2 else 15-i
        t = q * ((2 - f % 6) * (16 + (k % 31)) + offset - shear) + y % q
        x = t*y
        points.append((o[0] + axis[0]*x + shear*y, o[1] + axis[1]*x + y))
    return points, o, axis, q*c3, q*c4


def geometry_audit():
    # Signed symbols denote x, y, z and their complements. Reflection
    # exchanges early and late at every reflected sector.
    late = (1, -2, 3, -1, 2, -3)
    relabel = {(s*late[r], -s*late[(r+s) % 6], s*late[(r+2*s) % 6])
               for r in range(6) for s in (-1, 1)}
    _g_need(relabel == set(_g_permutations((1, 2, 3))) |
            set(_g_permutations((-1, -2, -3))), "fan symmetry")

    catalogs = (_g_generate(True), _g_generate(False))
    _g_need(len(catalogs[0].keys() & catalogs[1].keys()) == 96, "overlap")
    turns = wrong_branch = reversed_cut = equality = 0
    for index, le in enumerate((True, False)):
        classes = catalogs[index]
        bad_order = set(catalogs[1-index]) - classes.keys()
        bad_cut = {word for word, kind in classes.items() if kind != "around"}
        for k in range(1000):
            pts, o, axis, c3, c4 = _g_instance(le, k)
            equality += c3 == c4
            turns += geometry_check_points(pts, o, axis, c3, c4, le)
            if k < 2:
                # Every word specific to the other branch can fail here.
                for word in tuple(bad_order):
                    if _g_orient(*(pts[i] for i in word)) < 0:
                        bad_order.remove(word)
                        wrong_branch += 1
            # Reverse inner/outer labels as a separate negative control.
            for word in tuple(bad_cut):
                if _g_orient(*(pts[i if i < 7 else i + (1 if i % 2 else -1)]
                               for i in word)) < 0:
                    bad_cut.remove(word)
                    reversed_cut += 1
        _g_need(not bad_order and not bad_cut, ("controls", bad_order, bad_cut))

    # A repeated (0,4,9) pattern can give crossing edges ab and cd.
    # Permutations have distinct points. They need not be noncrossing.
    a, b, c, d = (10, 1), (-10, 10), (-2, -10), (10, 2)
    _g_need((0, 4, 9) in catalogs[0] and
            min(_g_orient(a, b, c), _g_orient(b, c, d)) > 0 and
            _g_orient(a, b, c) * _g_orient(a, b, d) < 0 and
            _g_orient(c, d, a) * _g_orient(c, d, b) < 0, "crossing path")
    print("Geometry: 12 symmetries, 2 x (84+6+6+7+3+2+2) cycles,",
          turns, "turns,", equality, "equal-threshold fans,",
          wrong_branch, "wrong-branch and", reversed_cut, "reversed-cut failures")
    return tuple(sorted(c) for c in catalogs)



def count_audit(branches):
    """Exact directed support census, rooted openings, losses, and flooring control."""
    from collections import Counter
    from itertools import combinations, product

    def check(test, note):
        if not test:
            raise ValueError("counting audit: " + note)

    def rotations(t):
        return tuple(t[i:] + t[:i] for i in range(3))

    def directed(c):
        return tuple(a*16+b for a, b, _ in rotations(c))

    def reach(start, graph):
        queue = [start]
        seen = {start}
        for v in queue:
            for u in graph[v]:
                if u not in seen:
                    queue.append(u)
                    seen.add(u)
        return seen

    def parts(triangles):
        # Directed arcs. Forward and reverse searches must agree.
        out, back = {}, {}
        for a, b, c in triangles:
            for u, v in ((a, b), (b, c), (c, a)):
                out.setdefault(u, []).append(v)
                back.setdefault(v, []).append(u)
        unseen = set(out)
        check(unseen == set(back), "dangling state")
        components = []
        while unseen:
            v = min(unseen)
            core = reach(v, out)
            check(core == reach(v, back) and core <= unseen, "inter-component edge")
            components.append(core)
            unseen -= core
        return components

    fine = [j for j in range(12) for _ in range(1 + (7 <= j <= 10))]
    seam = ((10, 0, 5), (14, 3, 7))
    v1 = {(0, 5, 7): 72, (0, 5, 10): 96, (0, 7, 10): 72,
          (3, 5, 14): 72, (3, 7, 14): 96, (3, 10, 14): 72}

    def gaps(bins):
        return tuple((v-u) % 12 for u, v, _ in rotations(bins))

    def fine_triple(c):
        return tuple(fine[a] for a in c)

    def joins(left, right):
        # Every possible fine half of both reserve edges.
        a, b = map(fine.__getitem__, left)
        c, d = map(fine.__getitem__, right)
        s, z = a//2, d//2
        check((s-z) % 2 == 1, "outer parities")
        for i, j in product(range(2), repeat=2):
            p, q = (2*s-8+i) % 12, (2*s-4+j) % 12
            u, v = (2*z+4+i) % 12, (2*z+8+j) % 12
            for bins in ((p,q,a), (q,a,b), (c,d,u), (d,u,v)):
                g = gaps(bins)
                check(sum(g) == 12 and 0 < min(g) and max(g) < 6, "pool join")

    def anchor(c):
        g = gaps(fine_triple(c))
        if not (sum(g) == 12 and min(g) >= 2 and max(g) <= 5):
            return False
        i, j, k = (v//2 for v in fine_triple(c))
        return {(j-i) % 6, (k-j) % 6} == {2, 3}

    def replay(row, cuts, allowed):
        # Last exits via reverse BFS, with indistinguishable transitions.
        edges = Counter({r: w for c, w in row.items() for r in rotations(c)})
        residual = edges.copy()
        for cut in cuts:
            for r in rotations(cut):
                residual[r] -= 1
                check(residual[r] > 0, "opening erased support")
        pred, lists = {}, {}
        for (a,b,c), w in sorted(residual.items()):
            pred.setdefault((b,c), []).append((a,b))
            lists.setdefault((a,b), []).extend([(b,c)]*w)
        words, recovered = [], Counter()
        covered = set()
        for cut in cuts:
            start = cut[:2]
            queue, reached = [start], {start}
            for v in queue:
                for u in pred[v]:
                    if u not in reached:
                        reached.add(u)
                        queue.append(u)
                        lists[u].remove(v)
                        lists[u].insert(0, v)
            check(not covered.intersection(reached), "cuts share component")
            covered.update(reached)
            w = []
            state = start
            while lists[state]:
                w.append(state[0])
                state = lists[state].pop()
            check(state == start and tuple(w[:2]) == start, "rooted circuit")
            w.extend(cut)
            ww = w+w[:2]
            recovered.update(zip(ww, ww[1:], ww[2:]))
            words.extend(w)
        check(covered == set(lists) and not any(lists.values()), "missed transitions")
        check(recovered == edges, "cyclic counts")
        check(Counter(words) == Counter(a for c,t in row.items() for a in c for _ in range(t)),
              "bucket counts")
        check(all(t in allowed for t in zip(words, words[1:], words[2:])), "bad linear window")
        joins(words[:2], words[-2:])
        return words

    def floor_control():
        # Earlier twelve-bin m=9 example. Enumerate complementary partitions
        # by marking the triple containing 0, weights in units of 1/36.
        weights = Counter()
        for u, v in product(range(2), repeat=2):
            remaining = {3-u, 4+v, 7, 8+u, 11-v}
            splits = []
            for i, j in combinations(sorted(remaining), 2):
                pair = ((0,i,j), tuple(sorted(remaining - {i,j})))
                if all(max(gaps(t)) <= 5 for t in pair):
                    splits.append(pair)
            q, r = divmod(4*(5-u)*(5-v), len(splits))
            check(r == 0, "old partition denominator")
            for pair in splits:
                for c in pair:
                    weights[c] += q
        check(Counter(weights.values()) == {25:8, 40:8, 32:4}, "pre-floor weights")
        check([sum(w for c,w in weights.items() if i in c) for i in range(12)] ==
              [36*x for x in (9,0,4,5,5,4,0,9,5,4,4,5)], "old bin populations")
        keep = [directed(c) for c,w in weights.items() if w//36]
        check(len(keep) == 8 and len(parts(keep)) == 3, "naive cycle flooring")
        print("Exact 12-bin floor control, 20 cycles -> 8, SCC state sizes", sorted(map(len, parts(keep))))

    floor_control()
    D = 1440
    total, levels, exceptional_roots = Counter(), 5, Counter()
    loss_bound = 0
    for label, item in zip(("LE", "GE"), branches, strict=True):
        cycles, roots, by_key = item
        rows = {id(row): row for root in roots for row in root}
        check(len(rows) == (126 if label == "LE" else 108), "knot index identities")
        check(len(roots) == (20 if label == "LE" else 16), "root count")
        triples = {t for c in cycles for t in rotations(c)}
        check(len(triples) == 330 and len({r[:2] for r in triples}) == 108, "states and arcs")
        check(len(cycles) == 110 and all(len(set(c)) == 3 for c in cycles), "cycles")
        for win in (seam[0][1:] + seam[1][:1], seam[0][2:] + seam[1][:2]):
            check(win in triples and gaps(fine_triple(win)) == (5,5,2), "seam")
        joins(seam[0][:2], seam[1][1:])
        cover = {}
        special, weakest = set(), D
        for key, flow in rows.items():
            check(3*sum(flow.values()) == D and set(flow) <= set(cycles), "bad row")
            strength, cut = max((w,r) for c,w in flow.items() for r in rotations(c) if anchor(r))
            weakest = min(weakest, strength)
            check(strength >= 12, "no robust closing")
            joins(cut[:2], cut[1:])
            if flow == v1:
                special.add(key)
            for level in range(1, levels+1):
                clipped = {c:w//level for c,w in flow.items() if w >= level}
                groups = parts(map(directed, clipped))
                check(len(groups) == 1 + (key in special), "truncated SCCs")
                if key in special:
                    check(all(any(set(directed(c)) <= g for c in seam) for g in groups),
                          "V1 cuts in wrong components")
                if level in (1, levels):
                    replay(clipped, seam if key in special else (cut,), triples)
                    cover[key, level] = groups
        check(len(special) == 3 and weakest == 12, "exceptional copies and strength")
        check(special == {id(by_key[0,1,2,r]) for r in range(3)}, "V1 indices")
        code = {c:1 << j for j,c in enumerate(cycles)}
        arc_list = list(map(directed, cycles))
        masks = {u:sum(code[c] for c in row) for u,row in rows.items()}
        resolved = {}
        root_supports = checks = bridges = 0
        census = Counter()
        for root in roots:
            ids = list(map(id, root))
            check(len(set(ids)) == len(ids) == 24, "corner labels")
            outsiders = set(ids) - special
            insiders = set(ids) & special
            exceptional_roots[len(insiders)] += 1
            loss_bound = max(loss_bound, sum(max(D//levels, 3*len(row)) for row in root))
            for level in (1, levels):
                for i, j in combinations(outsiders, 2):
                    check(cover[i,level][0] & cover[j,level][0], "clique")
                    checks += 1
                for i, j in product(outsiders, insiders):
                    check(all(cover[i,level][0] & g for g in cover[j,level]), "dual bridge")
                    bridges += 1
            # Exact generating function of labeled subsets by UNION of cycles.
            ways = {0:1}
            for i in ids:
                take = ways.copy()
                for m, w in ways.items():
                    joined = m | masks[i]
                    take[joined] = take.get(joined, 0) + w
                ways = take
            check(ways.pop(0) == 1 and sum(ways.values()) == (1<<24)-1, "subset total")
            root_supports += len(ways)
            for m, w in ways.items():
                if m not in resolved:
                    resolved[m] = len(parts(arc for j, arc in enumerate(arc_list) if (m>>j) & 1))
                size = resolved[m]
                check(size == 1 or (size == 2 and insiders and m == masks[min(insiders)]),
                      "unexpected support")
                census[size] += w
        total.update(census)
        live_audit(int(label == "GE"), by_key, replay, anchor, rotations, seam, triples)
        print(label, "knots", len(rows), "two-SCC", len(special), "min robust closing", weakest,
              "clique/bridge tests at levels 1 and 5", checks, bridges,
              "distinct cycle supports", len(resolved), "root-labeled", root_supports,
              "one-/two-SCC subsets", census[1], census[2])
    check(exceptional_roots == {0:32, 2:4}, "exceptional prism counts")
    check(total == {1:603979728, 2:12} and sum(total.values()) == 36*((1<<24)-1), "census")
    # Integer-only finite range: n! <= n^n < (n+1)^K when n<=K.
    n0 = 48*D+54
    for n in range(3, n0):
        check(n < 104180 < 105000 and 10 < 43, "finite bound")
    for n in range(n0, n0+6):
        N = 6*(n//6-8)
        check(N >= 2*24*D and 48 <= n-N <= 53, "residue at cutoff")
    upper_L = 24*D-1
    upper_h = upper_L+6
    cost = upper_L+53+2*upper_h+330+108
    check((n0, n0-3, upper_L, upper_h, cost) == (69174, 69171, 34559, 34565, 104180),
          "block constants")
    print("Subsets", sum(total.values()), "finite n", n0-3,
          "n0 Lmax hmax K", n0, upper_L, upper_h, cost)
    # Row-wise refinement. Keep lambda >= 1/5, using floor(lambda * entry).
    # For h>=48 use 16e<h, for smaller h absorb 2h into the uniform h cap.
    cut = 24*D//levels+54
    for n in range(cut, cut+6):
        check(6*(n//6-8)*levels >= 24*D, "refined cutoff")
    bound = loss_bound-1
    hcap = bound+6
    refined = bound+53+hcap+330+108
    check(cut == 6966 and 2*48 <= hcap and cut < refined == 14421 < 17615, "refined loss")
    print("Refined flooring: levels 1..5, n0 Lmax hmax K", cut, bound, hcap, refined)



def live_audit(side, flows, replay, anchor, rotations, seam, allowed):
    """Realize both cuts, the opened tours, and all residual vertices as integer points."""
    def path(name, m, sizes, terms, fine_floor=False, extra=0):
        # Terms give exactly lambda_j = N*mu_j/D as pairs of integers.
        from collections import Counter
        raw = Counter()
        n = 6*m + 48 + extra
        certify(n//6-8 == m and sum(sizes) == 6*m, "live reserves")
        ideal = Counter()
        denom = prod(set(r for _,r in terms.values()))
        for idx, (p,r) in terms.items():
            factor = exact_div(denom*p, r)
            for c, weight in flows[idx].items():
                for i in c:
                    ideal[i] += weight*factor
                copies = (p*weight//r if 5*p >= r else 0) if fine_floor else (p//r)*weight
                if copies:
                    raw[c] += copies
        certify(tuple(ideal[i] for i in range(16)) == tuple(denom*k for k in sizes), "live mixture")
        special = set(raw) == set(flows[0,1,2,0])
        if special:
            cuts = seam
        else:
            strength, opening = max((w,r) for c,w in raw.items() for r in rotations(c) if anchor(r))
            certify(strength >= 2, "live opening")
            cuts = (opening,)
        word = replay(raw, cuts, allowed)
        # Coordinate residues (i^2,i) modulo Q certify all GP triples at once.
        Q = (n+1)**3
        c3, c4 = (3,7) if side == 0 else (7,3)
        points, sector = [], []
        bins = [[] for _ in range(16)]
        pools = [[],[]]
        def add(fine, band):
            i = len(points)
            y = (1 if fine < 6 else -1)*band*Q+i
            slope = (2-fine%6)*Q+i
            x = y*slope
            certify(x%Q == i*i and y%Q == i and (y > 0) == (fine < 6), "modular GP")
            certify(0 <= slope - (2-fine%6)*Q < Q and x == y*slope, "fan")
            points.append((x,y))
            sector.append(fine//2)
            return i

        fine_sizes = [0]*6
        for b,k in enumerate(sizes):
            f = _G_BIN[b]
            fine_sizes[f%6] += k
            for _ in range(k):
                i = add(f, 1 if b%2 else 11)
                if 7 <= b <= 14:
                    threshold = (c3 if b <= 10 else c4)*Q
                    certify((threshold-abs(points[i][1]))*(1 if b%2 else -1) > 0, "live cut")
                bins[b].append(i)
        certify(fine_sizes == [m]*6, "angular medians")
        for j in range(n-6*m):
            pools[j%2].append(add(2*(j%6), 5))
        body = [bins[b].pop() for b in word]
        for ids in bins:
            for i in ids:
                pools[sector[i]%2].append(i)

        def turn(a,b,c):
            return _g_orient(points[a], points[b], points[c])

        def peel(first, backward):
            ids = sorted(pools[first%2], key=points.__getitem__)
            hull = []
            for seq in (ids, reversed(ids)):
                chain = []
                for i in seq:
                    while len(chain) >= 2 and turn(chain[-2],chain[-1],i) < 0:
                        chain.pop()
                    chain.append(i)
                hull += chain[:-1]
            edge = next((a,b) for a,b in zip(hull,hull[1:]+hull[:1])
                        if sector[a] == first and sector[b] == (first+2)%6)
            order = list(reversed(edge)) if backward else list(edge)
            rest = set(ids).difference(edge)
            while rest:
                it = iter(rest)
                best = next(it)
                for j in it:
                    if (turn(order[-1],best,j) > 0) == backward:
                        best = j
                rest.remove(best)
                order.append(best)
            return order[::-1] if backward else order

        result = (peel((sector[body[0]]-4)%6, True) + body
                  + peel((sector[body[-1]]+2)%6, False))
        certify(len(result) == n and set(result) == set(range(n)), "Hamiltonian bijection")
        certify(all(turn(*abc)>0 for abc in zip(result,result[1:],result[2:])), "live turn")
        print("Live", name, "n/core/unused/turns", n, len(body), 6*m-len(body), n-2)

    label = ("LE","GE")[side]
    if not side:
        m = 11521
        path("seam", m, populations(m,0,0,m,m,0), {(0,1,2,0):(m,240)})
        m = 11536
        path("eighth", m, populations(m,m//8,m//8,m,7*m//8,m//8), {(6,1,2,2):(m,240)}, extra=5)
    else:
        m = 11520+4
        path("balanced", m, populations(m,m//2,m//2,m//2,m//4,m//4), {(2,0,1,1):(m,240)})
    # Barycentre of the first triangular cell, with t=1/2,r3=3/4,r4=1/4.
    tri = root_cover(side)[0][0]
    for m, refined in ((11616, False), (1248, True)):
        x,y = (exact_div(m*sum(XY8[j][i] for j in tri),24) for i in (0,1))
        sizes = populations(m,x,y,(m+y)//2,3*(m-y)//4,y//4)
        terms = {key:(m,24*240) for key in product(tri,(0,1),(1,2),(0,1))}
        path(label+("-refined" if refined else "-mixed"), m, sizes, terms, refined)


def lift_control():
    sample = [(-33879,-23929),(-32063,-21799),(-27523,-16474)]
    lifted = [(100*x+i,100*y+i*i) for i,(x,y) in enumerate(sample)]
    certify(_g_orient(*sample) == 0 and _g_orient(*lifted)%100 == 2, "lift control")


# Enumerate an outer approximation to ALL general-position order types.
# Choose a hull point 0 as origin with all other Y>0. Sorting by x=-X/Y
# gives [0,i,j]=+ for 0<i<j. Map the others to (x,1/Y) by a positive
# homogeneous determinant. For i<j<k<l the signs ijk,ijl,ikl,jkl change at
# most once (compare the three successive slopes and their weighted means).
from functools import lru_cache
from itertools import combinations, islice, permutations
from math import factorial


def _fan_triples(n):
    return [(i, j, k) for k in range(3, n)
            for j in range(2, k) for i in range(1, j)]


def _fan_extend(n, old):
    # Append rightmost point t=n-1 to the ordered nonanchor points 1..t-1.
    # Variable p(i,j) is the sign [i,j,t]. Each old triple i<j<k
    # imposes p(i,j) >= p(i,k) >= p(j,k) if +, <= if -.
    pairs = [(i, j) for j in range(2, n-1) for i in range(1, j)]
    ids = {p: r for r, p in enumerate(pairs)}
    chains = [(ids[i, j], ids[i, k], ids[j, k])
              for i, j, k in _fan_triples(n-1)]
    m = len(pairs)
    for base in old:
        force = [1 << i for i in range(m)]
        for r, (x, y, z) in enumerate(chains):
            if (base >> r) & 1:
                x, z = z, x
            force[x] |= 1 << y
            force[y] |= 1 << z
        # Transitive closure of positive implications.
        for k in range(m):
            image, bit = force[k], 1 << k
            for j in range(m):
                if force[j] & bit:
                    force[j] |= image
        # Include each closed set once, by the first undecided variable.
        stack = [(0, 0)]
        full = (1 << m) - 1
        while stack:
            pos, neg = stack.pop()
            todo = full ^ (pos | neg)
            if todo:
                b = todo & -todo
                stack.append((pos, neg | b))
                implied = force[b.bit_length() - 1]
                if not implied & neg:
                    stack.append((pos | implied, neg))
            else:
                yield base | (pos << len(chains))


def _fan_mirror(n, raw, totals):
    # Reflection reverses the fan, cancelling the sign of reversing each
    # triple. Path reversal makes the L-count invariant under reflection.
    triples = _fan_triples(n)
    flip = [triples.index((n-k, n-j, n-i)) for i, j, k in triples]
    count = 0
    for u in raw:
        count += 1
        for j, k in enumerate(flip):
            if ((u >> j) ^ (u >> k)) & 1:
                if (u >> j) & 1:
                    yield u
                break
        else:
            yield u
    totals.append(count)


def _fan_dp(n):
    # Prepare the recurrence D(S,a,b)=sum_{c : [a,b,c]=+} D(S-a,b,c).
    # Nonanchor signs use pairs of complementary masks, anchor signs are fixed.
    idx = {}
    for q, (a, b, c) in enumerate(_fan_triples(n)):
        for i, j, k in ((a, b, c), (b, c, a), (c, a, b)):
            idx[i, j, k] = 2*q
            idx[j, i, k] = 2*q + 1
    for i, j in combinations(range(1, n), 2):
        for a, b, c in ((0, i, j), (i, j, 0), (j, 0, i)):
            idx[a, b, c] = -1
            idx[b, a, c] = -2
    layers, prev = [], {}
    for size in range(2, n+1):
        ids, layer = {}, []
        for subset in combinations(range(n), size):
            mask = sum(1 << x for x in subset)
            for a, b in permutations(subset, 2):
                ids[mask, a, b] = len(layer)
                free, gated = [], []
                for c in subset:
                    if c == a or c == b:
                        continue
                    q = idx[a, b, c]
                    pos = prev[mask ^ (1 << a), b, c]
                    if q == -1:
                        free.append(pos)
                    if q >= 0:
                        gated.append((q, pos))
                layer.append((free, gated))
        layers.append(layer)
        prev = ids
    return layers


def _fan_min(n, seq):
    layers = _fan_dp(n)
    lut = [bytes(255 if (b >> k) & 1 else 0 for b in range(256))
           for k in range(8)]
    low, reps = factorial(n), 0
    while batch := tuple(islice(seq, 2048)):
        m = len(batch)
        reps += m
        # Every 16-bit lane holds a separate count. A fixed ordered start
        # has <=7! suffixes. Totals are <=9! / 2^3 from disjoint triples
        # at n=9, <=8! otherwise, so carries between lanes are impossible.
        raw = b''.join(u.to_bytes(8, 'little') for u in batch)
        ones = int.from_bytes(b'\x01\x00' * m, 'little')
        masks = []
        blob = bytearray(2*m)
        for j in range(len(_fan_triples(n))):
            col = raw[(j//8)::8].translate(lut[j % 8])
            blob[::2] = blob[1::2] = col
            positive = int.from_bytes(blob, 'little')
            masks.extend((positive, (65535 * ones) ^ positive))
        values = [ones] * len(layers[0])
        for layer in layers[1:]:
            new = []
            for free, gated in layer:
                x = 0
                for p in free:
                    x += values[p]
                for q, p in gated:
                    x += masks[q] & values[p]
                new.append(x)
            values = new
        data = sum(values).to_bytes(2*m, 'little')
        low = min(low, min(a + (b << 8) for a, b in zip(data[::2], data[1::2])))
    return low, reps


def _small_count(points, exhaustive=False):
    n = len(points)
    turn = {}
    for a, b, c in permutations(range(n), 3):
        (x, y), (u, v), (s, t) = points[a], points[b], points[c]
        area = x*(v-t) + u*(t-y) + s*(y-v)
        if area == 0:
            raise ArithmeticError(("collinear", a, b, c))
        turn[a, b, c] = area > 0

    @lru_cache(None)
    def endings(left, a, b):
        if not left:
            return 1
        return sum(endings(left - {v}, v, a) for v in left if turn[v, a, b])

    all_ids = frozenset(range(n))
    value = sum(endings(all_ids - {a, b}, a, b) for a, b in permutations(range(n), 2))
    if exhaustive:
        direct = sum(all(turn[t] for t in zip(p, p[1:], p[2:]))
                     for p in permutations(range(n)))
        if value != direct:
            raise ArithmeticError(("permutation disagreement", n, direct, value))
    return value


def small_audit():
    # The supplied coordinates are data only. Include a smaller n=9 example.
    layers = [(0, 10000), (-8660, -5000), (8660, -5000), (100, 3000),
              (-2650, -1450), (2550, -1550), (23, 800), (-710, -380), (690, -420)]
    changes = {7: {4: (-4827, -1827)}, 8: {3: (-744, 4025), 7: (-1533, -420)},
               9: {7: (-737, -931)}}
    improved = list(enumerate((500, 0, 0, -6, 10, 20, -20, -36, -46)))
    expected = [
        # convex, chains, nested, old witness, global min, floor(10000*base)
        (3, 3, 3, 3, 3, 12599), (8, 8, 6, 6, 6, 14142),
        (25, 21, 17, 17, 17, 14782), (96, 78, 54, 54, 54, 15398),
        (427, 295, 203, 201, 201, 15844), (2176, 1408, 912, 890, 890, 16107),
        (12465, 6927, 4437, 4413, 4374, 16338)]
    totals, reps, counts = [], [], []
    raw = [0]
    for n, row in enumerate(expected, 3):
        raw = _fan_extend(n, raw)
        if n < 9:
            raw = list(raw)  # keep ALL parents, including reflected ones
        low, nr = _fan_min(n, _fan_mirror(n, raw, totals))
        reps.append(nr)
        convex = [(i, i**2) for i in range(n)]
        chains = [(100*j + (7 if d < 0 else 0), d*(10000 + j**2))
                  for d, length in ((1, n//2), (-1, n-n//2)) for j in range(length)]
        old = [changes.get(n, {}).get(i, layers[i]) for i in range(n)]
        vals = tuple(map(_small_count, (convex, chains, layers[:n], old)))
        attained = _small_count(improved if n == 9 else old, exhaustive=True)
        zigzag = sum(all((p[j] < p[j+1]) == (j % 2 == 0) for j in range(n-2))
                     for p in permutations(range(n-1)))
        if vals != row[:4] or vals[0] != n*zigzag or low != row[4] or low != attained:
            raise ArithmeticError(("counts", n, vals, low, attained))
        if n == 9:
            certify(_small_count(old, exhaustive=True) == 4413, "original nine-point example")
        convex_floor = (12599,13160,13685,13990,14227,14403,14543)[n-3]
        certify(vals[0]*convex_floor**n <= factorial(n)*10000**n < vals[0]*(convex_floor+1)**n,
                "convex bracket")
        counts.append(low)
        for value, floor in ((low, row[5]), (vals[3], 16322 if n == 9 else row[5])):
            if not value*floor**n <= factorial(n)*10000**n < value*(floor+1)**n:
                raise ArithmeticError(("base", n, value, floor))
    if totals != [1, 2, 8, 62, 908, 24698, 1232944] or reps != [1, 2, 5, 36, 461, 12428, 616637]:
        raise ArithmeticError(("fan sizes", totals, reps))
    # Machin's identity and alternating series bound pi < 31416/10000.
    den = 3*5*7*9*5**9 * 3*239**3
    upper = sum((-1)**k * (den // ((2*k+1)*5**(2*k+1))) for k in range(5))
    lower = den//239 - den//(3*239**3)
    if (16*upper - 4*lower)*10000 >= 31416*den or 5040*20000**7 <= counts[4]*31416**7:
        raise ArithmeticError("strict pi comparison")
    print("Fan tables", totals, "reflection representatives", reps)
    print("Exact minima", counts, "original n=9 witness", vals[3],
          "base floors x10000", [r[5] for r in expected], "pi comparison PASS")


# Dense integer rows in lexicographic (vertex, t, 2r3, 2r4) order.
AUDIT_DATA = (
"""
0 0 0 60 60 0 0 60 60 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 60 0 0 60 0 0 0 0 0 0 0 60 60 0 0 0 0 0 0 0 0 0 0
0 0 0 60 60 0 0 60 60 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 60 0 0 60 0 0 0 0 0 0 0 60 60 0 0 0 0 0 0 0 0 0 0
0 0 0 60 60 0 0 60 60 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 60 0 0 60 0 0 0 0 0 0 0 60 60 0 0 0 0 0 0 0 0 0 0
0 0 30 30 30 30 30 30 30 30 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 30 0 0 0 30 0 0 30 0 0 30 0 0 30 0 30 30 30 0 0 0 0 0 0 0 0 0
0 0 30 30 30 30 30 30 30 30 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 30 0 0 0 30 0 0 30 0 0 30 0 0 30 0 30 30 30 0 0 0 0 0 0 0 0 0
0 0 30 30 30 30 30 30 30 30 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 30 0 0 0 30 0 0 30 0 0 30 0 0 30 0 30 30 30 0 0 0 0 0 0 0 0 0
0 0 60 0 0 60 60 0 0 60 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 60 0 0 0 0 0 0 0 0 0 60 0 0 60 0 0 0 60 0 0 0 0 0 0 0 0 0
0 0 60 0 0 60 60 0 0 60 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 60 0 0 0 0 0 0 0 0 0 60 0 0 60 0 0 0 60 0 0 0 0 0 0 0 0 0
0 0 60 0 0 60 60 0 0 60 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 60 0 0 0 0 0 0 0 0 0 60 0 0 60 0 0 0 60 0 0 0 0 0 0 0 0 0
0 0 0 35 28 0 0 0 0 0 0 0 0 56 37 0 0 0 0 55 0 0 0 0 29 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 44 0 0 0 0 0 0 36 0 50 0 0 47 0 0 0 0 0 0 0 0 0 0 0 0 0 0 48 0 0 0 15 0
0 0 0 35 28 0 0 0 0 0 0 0 0 56 37 0 0 0 0 55 0 0 0 0 29 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 44 0 0 0 0 0 0 36 0 50 0 0 47 0 0 0 0 0 0 0 0 0 0 0 0 0 0 48 0 0 0 15 0
0 0 0 35 28 0 0 0 0 0 0 0 0 56 37 0 0 0 0 55 0 0 0 0 29 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 44 0 0 0 0 0 0 36 0 50 0 0 47 0 0 0 0 0 0 0 0 0 0 0 0 0 0 48 0 0 0 15 0
0 0 13 9 8 18 0 0 0 0 0 0 27 27 18 43 0 0 0 33 19 0 18 0 7 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 48 0 0 0 0 43 0 14 0 22 0 0 25 0 0 40 0 0 0 0 0 0 0 0 0 0 0 44 0 0 0 4 0
0 0 13 9 8 18 0 0 0 0 0 0 27 27 18 43 0 0 0 33 19 0 18 0 7 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 48 0 0 0 0 43 0 14 0 22 0 0 25 0 0 40 0 0 0 0 0 0 0 0 0 0 0 44 0 0 0 4 0
0 0 13 9 8 18 0 0 0 0 0 0 27 27 18 43 0 0 0 33 19 0 18 0 7 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 48 0 0 0 0 43 0 14 0 22 0 0 25 0 0 40 0 0 0 0 0 0 0 0 0 0 0 44 0 0 0 4 0
0 0 0 0 0 0 0 0 0 0 0 0 72 0 0 96 0 0 0 0 72 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 72 0 0 0 0 96 0 0 0 0 0 0 0 0 0 72 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0 0 0 0 72 0 0 96 0 0 0 0 72 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 72 0 0 0 0 96 0 0 0 0 0 0 0 0 0 72 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0 0 0 0 72 0 0 96 0 0 0 0 72 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 72 0 0 0 0 96 0 0 0 0 0 0 0 0 0 72 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
0 32 0 27 17 0 0 23 15 0 0 22 0 21 13 0 0 24 31 0 0 0 0 15 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 4 0 5 10 0 0 0 0 0 0 0 0 0 0 0 4 0 7 22 0 32 4 0 0 6 0 0 0 0 0 0 0 3 17 0 27 8 0 15 0 0 0 0 0 0 2 21 12 0 0 8 13 2 8 0 0 0 10
0 26 0 25 14 0 0 23 12 0 13 11 0 23 13 0 15 13 16 13 0 0 0 9 9 5 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 3 2 4 3 5 4 0 0 0 0 0 0 0 0 0 0 6 6 5 13 8 27 3 3 2 4 2 0 0 0 0 0 0 4 11 6 27 5 5 15 0 0 0 2 0 0 3 22 12 0 10 2 7 3 2 0 1 1 2
0 24 0 25 15 0 0 24 13 0 20 0 0 28 15 0 27 0 0 23 0 0 0 0 10 16 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 5 0 9 0 0 8 0 0 0 0 0 0 0 0 0 0 8 11 0 0 15 26 0 5 9 0 5 0 0 0 0 0 0 6 0 12 26 0 9 15 0 0 0 7 0 0 5 24 13 0 16 0 0 5 0 0 0 1 0
7 24 5 19 8 12 4 17 7 10 0 21 4 16 7 11 0 24 28 0 2 6 0 8 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 4 0 6 9 0 0 0 0 0 0 0 4 5 0 7 2 0 7 19 0 24 2 0 0 6 0 0 0 0 4 0 5 1 14 0 19 4 0 7 6 0 10 0 0 4 1 16 6 9 0 8 13 1 8 3 0 0 6
5 19 5 18 6 10 4 17 6 10 12 10 5 18 7 11 14 13 13 12 3 4 4 5 4 5 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 3 2 5 4 6 4 0 0 0 0 0 2 2 3 2 6 2 6 5 11 7 20 2 2 2 3 2 0 0 0 2 2 5 2 9 6 19 3 3 7 4 2 10 2 0 5 1 17 6 10 9 2 6 1 2 1 1 1 1
5 17 5 17 6 10 6 18 6 11 18 0 6 22 8 13 26 0 0 19 2 0 5 0 5 15 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 5 0 10 0 0 8 0 0 0 0 0 4 0 0 5 6 4 12 0 0 13 19 0 3 9 0 5 0 0 0 0 4 6 3 0 11 19 0 5 7 0 4 10 8 0 6 3 18 6 10 13 0 0 3 0 0 0 1 0
12 16 9 13 0 22 8 11 0 20 0 21 7 10 0 20 0 24 25 0 9 13 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 4 0 7 12 0 0 0 0 0 0 0 8 11 0 13 0 0 6 14 0 17 0 0 0 6 0 0 0 0 7 0 9 0 9 0 13 0 0 0 12 0 20 0 0 7 0 11 0 17 0 8 13 0 9 7 0 0 0
9 12 8 11 0 19 8 11 0 19 11 10 8 12 0 22 13 13 12 11 12 8 7 0 0 4 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 3 3 5 4 6 5 0 0 0 0 0 4 5 6 6 10 0 6 4 8 6 15 0 0 3 4 3 0 0 0 5 4 10 0 6 4 13 0 0 0 7 5 19 2 0 8 0 12 0 17 9 2 7 0 2 2 0 0 0
8 11 9 11 0 18 9 12 0 19 16 0 12 15 0 25 23 0 0 18 12 0 11 0 0 11 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 7 0 12 0 0 9 0 0 0 0 0 9 0 0 11 10 0 12 0 0 10 13 0 0 8 0 6 0 0 0 0 9 10 0 0 9 13 0 0 0 0 10 17 8 0 10 0 14 0 19 14 0 0 0 0 0 0 0 0
0 20 0 27 6 0 0 0 0 0 0 0 0 52 11 0 0 39 29 29 0 0 0 15 12 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 12 10 9 0 0 0 0 0 0 0 0 0 0 7 0 16 18 17 0 6 5 0 12 10 0 0 0 0 0 0 9 23 22 0 4 7 0 0 0 0 0 0 0 0 0 0 0 0 0 0 12 15 0 8 9 9
0 15 0 22 6 0 0 0 0 0 0 0 0 55 12 0 20 23 17 37 0 0 0 7 13 13 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 6 7 6 13 0 0 0 0 0 0 0 0 0 0 9 7 10 10 22 0 3 6 6 7 14 0 0 0 0 0 0 12 13 26 0 3 9 0 0 0 0 8 0 0 0 0 0 0 0 0 0 20 3 0 6 13 1
0 16 0 21 6 0 0 0 0 0 0 0 0 63 14 0 35 0 0 47 0 0 0 0 12 26 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 13 0 0 18 0 0 0 0 0 0 0 0 0 0 13 13 0 0 26 0 0 7 14 0 18 0 0 0 0 0 0 14 0 31 0 0 11 0 0 0 0 19 0 0 0 0 0 0 0 0 0 32 0 0 0 11 0
2 13 3 16 2 10 0 0 0 0 0 0 7 40 5 27 0 35 22 25 7 9 7 6 4 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 14 10 11 0 0 0 0 0 0 5 3 4 0 4 0 15 16 17 0 3 3 0 10 10 0 0 0 3 4 0 5 18 18 0 2 3 0 8 8 0 0 0 0 0 0 0 0 0 0 0 7 17 6 5 6 5
2 9 3 12 2 8 0 0 0 0 0 0 9 42 5 29 18 19 12 32 8 5 9 2 4 10 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 8 8 6 14 0 0 0 0 0 2 3 2 6 0 5 8 9 8 21 0 1 2 6 6 14 0 0 0 2 7 0 5 10 23 0 1 4 0 5 10 0 8 0 0 0 0 0 0 0 0 0 13 5 2 5 10 1
2 8 3 11 1 7 0 0 0 0 0 0 11 48 5 33 31 0 0 38 8 0 12 0 3 19 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 16 0 0 18 0 0 0 0 0 5 0 0 9 0 6 16 0 0 24 0 0 2 14 0 18 0 0 0 0 10 0 7 0 28 0 0 4 0 0 12 0 19 0 0 0 0 0 0 0 0 0 22 0 0 0 10 0
3 7 3 9 0 13 0 0 0 0 0 0 11 30 0 54 0 28 13 20 25 14 10 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 17 10 13 0 0 0 0 0 0 12 6 9 0 0 0 14 13 16 0 0 0 0 10 12 0 0 0 6 8 0 0 14 17 0 0 0 0 13 15 0 0 0 0 0 0 0 0 0 0 0 0 22 13 0 0 0
2 3 2 5 0 6 0 0 0 0 0 0 13 34 0 59 16 14 6 25 29 8 14 0 0 4 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 11 8 5 16 0 0 0 0 0 6 6 3 12 0 0 12 6 6 20 0 0 0 4 5 18 0 0 0 3 14 0 0 8 26 0 0 0 0 6 20 0 7 0 0 0 0 0 0 0 0 0 0 10 8 0 0 0
0 0 0 0 0 0 0 0 0 0 0 0 17 39 0 63 29 0 0 29 36 0 18 0 0 9 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 21 0 0 18 0 0 0 0 0 12 0 0 15 0 0 23 0 0 23 0 0 0 8 0 24 0 0 0 0 22 0 0 0 35 0 0 0 0 0 21 0 18 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
0 11 0 14 13 0 0 14 13 0 0 13 0 9 10 0 0 11 10 0 0 0 0 2 0 0 10 0 12 0 0 14 11 0 0 14 15 0 7 0 0 11 12 0 12 0 0 0 2 0 0 0 10 0 12 14 0 0 10 14 0 16 0 0 0 0 0 3 0 6 10 0 12 2 0 0 11 0 12 0 15 0 0 0 3 10 0 14 7 0 11 0 0 0 0 11 0 2 11 10 0 0 2 8 1 2 0 0 0 1
0 10 0 14 12 0 0 13 13 0 7 7 0 9 10 0 6 6 6 5 0 0 0 1 1 0 9 0 12 0 7 7 11 0 8 7 7 7 7 0 6 6 6 6 11 0 0 0 1 2 0 5 5 7 6 7 6 6 5 7 6 15 0 0 0 0 0 3 4 3 5 5 12 1 2 0 6 5 7 6 15 0 0 0 3 5 5 14 4 4 11 0 0 0 0 11 0 2 12 10 0 4 0 5 1 0 0 0 0 0
0 10 0 15 11 0 0 14 12 0 13 0 0 11 10 0 12 0 0 9 0 0 0 0 2 1 10 0 12 0 14 0 12 0 14 0 0 13 7 0 10 0 0 11 12 0 0 0 0 3 2 11 0 14 0 0 13 11 0 0 12 16 0 0 0 0 0 3 6 0 0 8 11 0 3 2 0 10 0 12 17 0 0 0 3 0 9 13 0 8 10 0 0 0 2 12 0 3 12 9 0 8 0 0 2 0 0 0 0 0
5 5 7 7 6 7 6 7 7 7 0 12 4 5 5 6 0 11 9 0 1 2 0 1 0 0 5 5 6 7 0 13 6 6 0 13 14 0 4 4 0 10 12 0 11 1 2 0 1 0 0 0 10 0 13 15 0 0 11 14 0 15 0 4 5 0 6 1 0 4 5 0 6 1 0 0 11 0 13 0 15 5 0 6 1 5 0 7 4 0 6 4 0 6 0 11 6 1 6 5 6 0 2 8 0 2 0 0 0 0
5 5 6 7 5 6 7 7 6 7 6 6 4 5 5 6 6 6 5 5 1 1 1 1 1 0 5 5 6 7 7 6 6 7 7 7 7 6 4 4 5 5 6 5 10 1 1 1 1 1 0 6 5 7 6 7 7 6 6 7 6 15 2 2 2 2 5 1 2 2 3 2 6 1 1 1 6 5 7 6 16 3 3 7 1 3 2 7 2 2 5 2 2 6 1 12 6 1 6 5 6 4 0 4 0 0 0 0 0 0
4 5 7 7 6 6 7 7 6 7 11 0 5 6 6 6 11 0 0 9 1 0 1 0 1 1 5 5 6 7 13 0 6 7 14 0 0 12 4 5 11 0 0 10 9 1 0 2 0 1 2 11 0 14 0 0 13 12 0 0 13 15 4 0 0 5 5 1 4 0 0 4 6 0 2 2 0 11 0 12 16 0 5 7 1 0 5 7 0 4 5 0 3 6 2 13 6 1 6 5 6 8 0 0 0 0 0 0 0 0
9 0 13 0 0 14 12 0 0 15 0 12 8 0 0 11 0 11 9 0 3 3 0 0 0 0 0 11 0 13 0 13 0 12 0 12 13 0 0 8 0 9 11 0 10 4 4 0 0 0 0 0 11 0 13 16 0 0 11 14 0 16 0 8 10 0 12 0 0 0 0 0 0 0 0 0 13 0 13 0 16 9 0 13 0 0 0 0 0 0 0 7 0 11 0 12 11 0 0 0 11 0 2 8 0 2 1 0 0 0
8 0 12 0 0 13 12 0 0 14 7 6 8 0 0 11 6 6 5 5 3 2 2 0 0 0 0 11 0 13 7 6 0 12 7 6 6 6 0 8 5 5 5 5 9 4 2 3 0 0 0 6 5 7 7 8 7 6 6 8 7 15 4 5 5 5 11 0 0 0 0 0 0 0 0 0 7 6 7 6 16 5 5 13 0 0 0 0 0 0 0 4 3 12 0 12 11 0 0 0 12 5 0 4 0 0 0 0 0 0
8 0 13 0 0 13 13 0 0 14 11 0 9 0 0 12 11 0 0 9 3 0 3 0 0 1 0 10 0 14 12 0 0 13 13 0 0 12 0 8 10 0 0 9 9 4 0 5 0 0 1 12 0 16 0 0 14 14 0 0 13 15 7 0 0 9 10 0 0 0 0 0 0 0 0 2 0 11 0 12 17 0 11 13 0 0 0 0 0 0 0 0 6 12 2 13 12 0 0 0 11 8 0 0 0 0 0 0 0 0
0 6 0 11 6 0 0 0 0 0 0 0 0 27 16 0 0 21 13 13 0 0 0 4 3 0 3 0 0 0 0 0 14 0 0 20 12 12 10 0 0 17 12 12 0 0 0 0 5 3 0 0 0 0 18 12 11 0 15 12 11 0 0 0 0 0 0 7 0 7 7 6 0 5 3 0 15 14 16 15 0 0 0 0 10 10 10 0 4 6 0 0 0 0 0 0 0 0 0 0 0 0 0 0 17 5 0 1 1 2
0 5 0 10 6 0 0 0 0 0 0 0 0 27 18 0 10 11 7 19 0 0 0 2 4 1 3 0 0 0 0 0 14 0 10 10 7 17 10 0 9 9 6 17 0 0 0 0 2 4 2 0 0 10 9 6 16 9 9 6 16 0 0 0 0 0 0 6 4 4 3 9 0 2 4 2 8 20 8 21 0 0 0 0 10 5 14 0 3 9 0 0 0 0 3 0 0 0 0 0 0 0 0 0 20 1 0 1 2 0
0 5 0 10 6 0 0 0 0 0 0 0 0 29 19 0 20 0 0 24 0 0 0 0 4 3 3 0 0 0 0 0 15 0 20 0 0 22 12 0 18 0 0 22 0 0 0 0 0 4 4 0 0 19 0 0 22 18 0 0 22 0 0 0 0 0 0 7 7 0 0 11 0 0 5 4 0 28 0 28 0 0 0 0 10 0 17 0 0 11 0 0 0 0 7 0 0 0 0 0 0 0 0 0 22 0 0 0 2 0
2 2 3 4 2 4 0 0 0 0 0 0 10 16 10 17 0 18 10 10 3 4 2 2 1 0 1 2 0 0 0 0 8 14 0 16 9 10 6 10 0 13 9 9 0 3 4 3 2 1 0 0 0 0 20 12 12 0 17 12 12 0 0 6 3 4 0 2 0 4 3 4 0 3 2 0 17 16 17 15 0 5 6 0 3 6 6 0 3 3 0 4 3 0 0 0 0 0 0 0 0 0 0 0 8 7 2 1 1 1
1 1 3 3 2 3 0 0 0 0 0 0 10 14 9 18 11 10 5 17 3 2 4 1 2 1 1 2 0 0 0 0 7 14 9 8 5 14 5 10 8 7 4 13 0 3 2 4 1 2 1 0 0 12 10 6 17 10 9 6 16 0 3 4 2 6 0 2 2 2 2 5 0 1 2 1 9 22 9 23 0 3 9 0 4 3 8 0 2 5 0 2 5 0 2 0 0 0 0 0 0 0 0 0 12 1 1 1 1 0
1 1 3 3 2 3 0 0 0 0 0 0 12 16 9 17 20 0 0 20 4 0 5 0 2 2 1 2 0 0 0 0 7 14 18 0 0 18 5 10 15 0 0 17 0 4 0 5 0 2 2 0 0 22 0 0 22 21 0 0 22 0 5 0 0 8 0 2 4 0 0 5 0 0 3 4 0 30 0 30 0 0 13 0 4 0 9 0 0 7 0 0 6 0 7 0 0 0 0 0 0 0 0 0 15 0 0 0 1 0
2 0 4 0 0 5 0 0 0 0 0 0 19 0 0 33 0 16 8 9 13 7 4 0 0 0 0 3 0 0 0 0 0 27 0 14 7 8 0 17 0 10 6 7 0 11 6 4 0 0 0 0 0 0 23 14 14 0 18 12 12 0 0 12 6 7 0 0 0 0 0 0 0 0 0 0 19 20 19 19 0 9 11 0 0 0 0 0 0 0 0 6 5 0 0 0 0 0 0 0 0 0 0 0 0 9 5 0 0 0
1 0 2 0 0 2 0 0 0 0 0 0 18 0 0 35 10 9 4 14 15 4 6 0 0 0 0 2 0 0 0 0 0 26 8 7 3 12 0 16 6 5 3 10 0 13 3 6 0 0 0 0 0 15 11 6 18 12 8 6 16 0 6 6 3 11 0 0 0 0 0 0 0 0 0 1 10 30 10 28 0 5 18 0 0 0 0 0 0 0 0 3 8 0 2 0 0 0 0 0 0 0 0 0 0 4 3 0 0 0
0 0 0 0 0 0 0 0 0 0 0 0 20 0 0 36 19 0 0 18 17 0 9 0 0 1 0 0 0 0 0 0 0 27 16 0 0 14 0 16 12 0 0 12 0 14 0 8 0 0 1 0 0 28 0 0 22 23 0 0 20 0 12 0 0 13 0 0 0 0 0 0 0 0 0 2 0 40 0 37 0 0 27 0 0 0 0 0 0 0 0 0 10 0 6 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
0 21 0 39 35 0 0 36 33 0 0 19 0 15 14 0 0 9 13 0 0 0 0 6 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1 0 1 3 0 0 0 0 0 0 0 0 0 0 0 2 0 1 9 0 21 1 0 0 3 0 0 0 0 0 0 0 3 14 0 39 12 0 35 0 0 0 0 0 0 3 36 33 0 0 3 16 1 1 0 0 0 2
0 20 0 38 34 0 0 36 31 0 11 10 0 16 14 0 5 4 7 6 0 0 0 3 4 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1 1 1 0 1 1 0 0 0 0 0 0 0 0 0 0 3 1 1 4 3 21 1 1 0 2 2 0 0 0 0 0 0 4 8 5 39 6 6 35 0 0 0 1 0 0 4 36 32 0 9 1 8 1 0 0 0 0 1
0 19 0 39 34 0 0 37 32 0 19 0 0 17 14 0 9 0 0 10 0 0 0 0 6 4 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 2 0 2 0 0 3 0 0 0 0 0 0 0 0 0 0 3 2 0 0 6 19 0 2 2 0 3 0 0 0 0 0 0 5 0 10 40 0 11 35 0 0 0 3 0 0 4 37 32 0 17 0 0 2 0 0 0 0 0
7 13 14 24 17 19 13 22 17 18 0 18 6 10 7 8 0 9 10 0 2 3 0 3 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 2 0 1 3 0 0 0 0 0 0 0 1 3 0 8 1 0 1 6 0 13 1 0 0 4 0 0 0 0 5 0 14 1 10 0 24 6 0 17 7 0 18 0 0 13 1 23 17 18 0 3 15 1 1 1 0 0 1
7 12 13 23 17 18 13 23 16 18 10 9 6 10 7 8 5 5 5 5 2 2 2 1 2 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1 1 1 1 2 1 0 0 0 0 0 1 1 2 1 7 1 1 1 3 2 12 1 1 0 2 1 0 0 0 3 3 14 2 6 4 24 3 3 17 4 3 19 1 0 13 2 23 16 18 9 0 8 1 0 0 0 0 0
6 11 14 24 16 19 13 23 16 18 18 0 7 11 8 9 9 0 0 8 2 0 3 0 2 3 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 3 0 2 0 0 2 0 0 0 0 0 1 0 0 3 7 2 3 0 0 5 11 0 2 2 0 3 0 0 0 0 5 15 2 0 8 24 0 6 17 0 5 19 3 0 14 2 23 16 18 16 0 0 1 0 0 0 0 0
14 5 26 10 0 37 25 9 0 36 0 17 11 4 0 16 0 9 9 0 7 5 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 3 0 2 3 0 0 0 0 0 0 0 3 7 0 15 0 0 1 2 0 5 0 0 0 5 0 0 0 0 12 0 27 0 4 0 10 0 0 0 13 0 36 0 0 27 0 10 0 35 0 3 15 0 1 1 0 0 0
12 5 26 9 0 36 25 9 0 35 10 9 11 4 0 16 5 4 4 5 9 3 3 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 2 2 1 1 2 2 0 0 0 0 0 2 2 4 3 13 0 1 1 1 1 5 0 0 0 3 2 0 0 0 7 6 28 0 2 2 10 0 0 0 7 6 36 0 0 26 0 10 0 35 9 0 8 0 0 0 0 0 0
12 4 26 10 0 36 26 9 0 36 16 0 13 4 0 17 9 0 0 7 8 0 5 0 0 2 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 5 0 3 0 0 3 0 0 0 0 0 4 0 0 6 13 0 2 0 0 2 5 0 0 1 0 4 0 0 0 0 11 28 0 0 4 10 0 0 0 0 12 36 3 0 28 0 10 0 35 15 0 0 0 0 0 0 0 0
0 8 0 30 14 0 0 0 0 0 0 0 0 54 22 0 0 26 16 40 0 0 0 11 19 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 5 3 8 0 0 0 0 0 0 0 0 0 0 7 0 5 4 11 0 3 6 0 11 24 0 0 0 0 0 0 22 15 37 0 6 21 0 0 0 0 0 0 0 0 0 0 0 0 0 0 28 3 0 5 14 2
0 8 0 30 14 0 0 0 0 0 0 0 0 57 23 0 9 13 8 45 0 0 0 6 19 8 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 2 3 2 10 0 0 0 0 0 0 0 0 0 0 8 1 2 2 12 0 2 6 2 6 26 0 0 0 0 0 0 25 7 38 0 3 23 0 0 0 0 8 0 0 0 0 0 0 0 0 0 35 1 0 2 13 1
0 8 0 30 15 0 0 0 0 0 0 0 0 60 26 0 18 0 0 49 0 0 0 0 19 15 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 4 0 0 12 0 0 0 0 0 0 0 0 0 0 9 2 0 0 13 0 0 7 5 0 29 0 0 0 0 0 0 26 0 39 0 0 25 0 0 0 0 16 0 0 0 0 0 0 0 0 0 42 0 0 0 11 0
2 4 7 13 4 14 0 0 0 0 0 0 15 36 9 35 0 21 9 30 12 8 12 4 5 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 6 3 10 0 0 0 0 0 0 3 2 6 0 4 0 4 3 8 0 2 3 0 10 27 0 0 0 5 16 0 10 8 25 0 3 9 0 8 21 0 0 0 0 0 0 0 0 0 0 0 24 5 2 3 8 2
2 3 7 12 4 13 0 0 0 0 0 0 17 35 9 38 10 11 5 33 13 4 13 2 5 4 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 3 4 2 11 0 0 0 0 0 1 2 1 7 0 4 2 2 1 9 0 1 3 2 5 28 0 0 0 3 19 0 11 5 27 0 2 10 0 4 22 0 8 0 0 0 0 0 0 0 0 0 28 1 1 2 9 0
2 3 8 11 4 13 0 0 0 0 0 0 20 37 9 39 18 0 0 34 14 0 14 0 5 9 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 6 0 0 12 0 0 0 0 0 2 0 0 8 0 5 3 0 0 10 0 0 3 6 0 31 0 0 0 0 22 0 12 0 28 0 0 11 0 0 24 0 16 0 0 0 0 0 0 0 0 0 34 0 0 0 7 0
1 1 5 3 0 8 0 0 0 0 0 0 35 21 0 77 0 11 3 12 47 8 8 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 10 3 12 0 0 0 0 0 0 10 2 11 0 0 0 3 1 6 0 0 0 0 10 37 0 0 0 8 36 0 0 5 20 0 0 0 0 10 38 0 0 0 0 0 0 0 0 0 0 0 0 9 9 0 0 0
1 0 3 2 0 4 0 0 0 0 0 0 37 21 0 77 8 6 1 14 51 4 10 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 8 5 1 12 0 0 0 0 0 5 4 1 11 0 0 3 1 1 6 0 0 0 1 4 41 0 0 0 4 44 0 0 3 23 0 0 0 0 5 43 0 4 0 0 0 0 0 0 0 0 0 0 5 5 0 0 0
0 0 0 0 0 0 0 0 0 0 0 0 37 22 0 79 16 0 0 16 56 0 13 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 14 0 0 11 0 0 0 0 0 10 0 0 11 0 0 6 0 0 6 0 0 0 2 0 45 0 0 0 0 53 0 0 0 26 0 0 0 0 0 45 0 11 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
0 21 0 21 15 0 0 19 14 0 0 18 0 15 12 0 0 18 19 0 0 0 0 8 0 0 4 0 5 0 0 7 5 0 0 8 10 0 2 0 0 4 6 0 5 0 0 0 4 0 0 0 6 0 8 11 0 0 4 8 0 10 0 0 0 0 0 4 0 7 16 0 21 4 0 0 8 0 7 0 8 0 0 0 3 14 0 19 8 0 13 0 0 0 0 6 0 2 16 11 0 0 5 11 2 4 0 0 0 4
0 17 0 20 14 0 0 18 13 0 10 9 0 17 13 0 11 10 9 9 0 0 0 4 4 2 4 0 4 0 4 4 5 0 4 4 5 4 2 0 2 2 3 3 5 0 0 0 2 2 1 4 3 5 4 6 4 3 3 4 3 9 0 0 0 0 0 5 5 4 9 6 20 2 3 1 4 3 4 3 8 0 0 0 4 8 6 19 5 5 12 0 0 0 1 6 0 3 17 11 0 7 1 6 2 1 0 0 0 1
0 17 0 20 14 0 0 19 14 0 17 0 0 19 14 0 20 0 0 15 0 0 0 0 5 6 4 0 5 0 7 0 6 0 9 0 0 8 2 0 4 0 0 4 4 0 0 0 0 3 4 7 0 10 0 0 10 6 0 0 7 10 0 0 0 0 0 5 9 0 0 12 18 0 4 5 0 6 0 6 10 0 0 0 5 0 11 19 0 8 12 0 0 0 5 7 0 4 18 11 0 11 0 0 3 0 0 0 1 0
5 13 6 14 8 9 5 13 7 9 0 17 4 10 7 9 0 17 17 0 2 4 0 4 0 0 2 3 3 3 0 6 3 3 0 8 9 0 1 1 0 4 5 0 4 1 2 0 2 0 0 0 6 0 9 12 0 0 5 9 0 10 0 4 5 0 6 1 0 6 12 0 15 2 0 0 7 0 7 0 8 4 0 5 1 10 0 13 4 0 6 5 0 8 0 6 5 1 11 6 7 0 5 10 0 5 2 0 0 2
5 11 5 13 7 9 5 13 7 8 10 8 5 11 7 9 10 9 8 8 2 2 2 2 2 2 2 3 2 3 3 3 3 4 4 4 4 4 1 1 2 2 3 2 4 1 1 1 1 1 1 4 3 5 5 6 5 4 3 5 4 8 2 3 3 3 5 2 4 3 6 5 13 1 1 1 4 3 4 3 8 2 2 5 1 6 4 14 2 3 6 3 2 8 1 6 5 1 12 6 7 7 1 6 1 1 1 0 0 1
5 11 6 13 6 8 6 13 7 8 16 0 6 13 7 9 19 0 0 14 2 0 3 0 3 5 2 3 2 3 6 0 3 4 8 0 0 7 1 2 5 0 0 4 3 1 0 2 0 1 3 7 0 11 0 0 10 8 0 0 7 9 3 0 0 5 5 2 8 0 0 9 12 0 3 5 0 7 0 6 8 0 4 6 2 0 8 13 0 5 6 0 4 8 5 7 6 2 12 6 8 11 0 0 2 0 0 0 0 0
10 7 11 7 0 18 9 6 0 18 0 17 8 5 0 16 0 17 17 0 6 8 0 0 0 0 0 6 0 6 0 6 0 6 0 7 8 0 0 2 0 3 5 0 4 3 4 0 0 0 0 0 7 0 10 13 0 0 5 10 0 10 0 9 10 0 12 0 0 3 6 0 8 0 0 0 8 0 7 0 8 8 0 10 0 5 0 7 0 0 0 10 0 15 0 6 9 0 6 0 14 0 5 11 0 5 3 0 0 0
9 6 10 6 0 16 9 6 0 17 9 8 8 6 0 18 10 9 8 8 7 4 4 0 0 2 0 5 0 6 4 3 0 6 4 4 4 3 0 2 2 2 2 2 3 3 2 2 0 0 1 4 4 6 5 7 5 4 4 5 4 9 3 5 6 5 11 0 2 2 3 3 7 0 0 1 4 4 4 3 8 5 5 11 0 3 3 7 0 0 0 6 4 15 1 6 10 0 6 0 15 7 1 5 0 1 1 0 0 0
8 5 11 6 0 16 10 7 0 17 14 0 10 7 0 19 18 0 0 14 7 0 7 0 0 4 0 5 0 6 6 0 0 7 8 0 0 6 0 3 4 0 0 4 3 3 0 3 0 0 2 9 0 13 0 0 11 8 0 0 8 9 8 0 0 10 10 0 5 0 0 5 6 0 0 5 0 7 0 6 8 0 10 12 0 0 5 7 0 0 0 0 8 14 5 7 11 0 7 0 15 11 0 0 0 0 0 0 0 0
0 11 0 18 6 0 0 0 0 0 0 0 0 42 14 0 0 31 21 20 0 0 0 10 7 0 1 0 0 0 0 0 5 0 0 11 8 7 2 0 0 7 6 5 0 0 0 0 5 3 0 0 0 0 14 10 10 0 8 8 7 0 0 0 0 0 0 8 0 11 12 11 0 6 4 0 12 11 9 8 0 0 0 0 11 17 16 0 4 7 0 0 0 0 0 0 0 0 0 0 0 0 0 0 15 9 0 4 4 4
0 10 0 16 6 0 0 0 0 0 0 0 0 43 15 0 16 16 11 29 0 0 0 4 9 5 1 0 0 0 0 0 5 0 6 6 4 10 2 0 4 3 3 7 0 0 0 0 2 4 3 0 0 7 8 6 13 5 5 4 10 0 0 0 0 0 0 8 6 7 6 14 0 3 5 3 7 15 5 12 0 0 0 0 12 8 20 0 3 10 0 0 0 0 5 0 0 0 0 0 0 0 0 0 21 2 0 3 6 1
0 10 0 16 6 0 0 0 0 0 0 0 0 47 18 0 28 0 0 36 0 0 0 0 8 11 1 0 0 0 0 0 6 0 11 0 0 13 3 0 7 0 0 9 0 0 0 0 0 4 6 0 0 15 0 0 18 11 0 0 14 0 0 0 0 0 0 10 10 0 0 18 0 0 6 8 0 20 0 16 0 0 0 0 13 0 23 0 0 12 0 0 0 0 13 0 0 0 0 0 0 0 0 0 28 0 0 0 5 0
2 6 3 10 2 7 0 0 0 0 0 0 7 30 7 23 0 27 16 18 5 6 4 4 3 0 1 2 0 0 0 0 2 7 0 9 6 6 1 3 0 5 4 4 0 2 3 2 2 1 0 0 0 0 16 11 11 0 9 8 8 0 0 6 3 4 0 4 0 9 9 9 0 3 2 0 11 11 9 9 0 4 5 0 5 12 12 0 2 4 0 6 5 0 0 0 0 0 0 0 0 0 0 0 10 12 4 2 2 3
2 4 3 8 2 6 0 0 0 0 0 0 8 29 6 24 15 14 9 24 6 4 7 2 3 4 0 1 0 0 0 0 2 7 5 5 3 9 1 3 3 3 2 6 0 2 1 3 1 1 2 0 0 10 8 6 14 6 5 4 10 0 2 3 2 6 0 4 5 5 5 11 0 2 3 3 7 17 5 12 0 2 8 0 6 6 16 0 1 4 0 3 8 0 5 0 0 0 0 0 0 0 0 0 15 3 1 2 4 1
2 4 3 7 2 5 0 0 0 0 0 0 11 32 7 25 26 0 0 30 6 0 8 0 3 9 0 1 0 0 0 0 2 8 10 0 0 10 1 4 6 0 0 7 0 2 0 4 0 1 4 0 0 18 0 0 19 12 0 0 14 0 5 0 0 8 0 5 9 0 0 13 0 0 3 8 0 22 0 16 0 0 11 0 7 0 19 0 0 5 0 0 9 0 13 0 0 0 0 0 0 0 0 0 20 0 0 0 4 0
2 3 4 5 0 9 0 0 0 0 0 0 13 17 0 44 0 22 10 14 20 10 7 0 0 0 0 2 0 0 0 0 0 14 0 8 4 5 0 5 0 3 2 3 0 7 4 3 0 0 0 0 0 0 20 12 13 0 10 8 8 0 0 11 6 8 0 0 0 7 6 6 0 0 0 0 13 15 10 11 0 7 9 0 0 8 8 0 0 0 0 9 10 0 0 0 0 0 0 0 0 0 0 0 0 16 9 0 0 0
1 1 2 3 0 4 0 0 0 0 0 0 15 18 0 47 13 11 5 20 22 6 10 0 0 2 0 1 0 0 0 0 0 14 4 4 2 6 0 5 2 2 1 4 0 8 2 4 0 0 1 0 0 13 9 5 17 7 5 3 11 0 6 6 3 11 0 0 6 3 3 8 0 0 0 2 7 23 5 15 0 4 15 0 0 5 13 0 0 0 0 5 14 0 4 0 0 0 0 0 0 0 0 0 0 7 5 0 0 0
0 0 0 0 0 0 0 0 0 0 0 0 17 20 0 50 25 0 0 24 26 0 14 0 0 4 0 0 0 0 0 0 0 15 9 0 0 7 0 5 5 0 0 4 0 9 0 5 0 0 1 0 0 23 0 0 19 14 0 0 12 0 11 0 0 14 0 0 11 0 0 11 0 0 0 5 0 31 0 20 0 0 24 0 0 0 18 0 0 0 0 0 15 0 12 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
0 13 0 30 30 0 0 29 29 0 0 15 0 10 11 0 0 6 6 0 0 0 0 1 0 0 12 0 13 0 0 8 6 0 0 4 4 0 2 0 0 2 3 0 5 0 0 0 1 0 0 0 3 0 2 4 0 0 1 4 0 8 0 0 0 0 0 2 0 2 6 0 14 1 0 0 5 0 6 0 16 0 0 0 3 11 0 29 9 0 29 0 0 0 0 13 0 3 27 27 0 0 1 12 1 1 0 0 0 0
0 13 0 30 29 0 0 29 29 0 8 7 0 10 11 0 3 3 3 3 0 0 0 1 1 0 11 0 13 0 4 4 6 0 2 2 2 2 2 0 1 1 2 1 5 0 0 0 1 1 0 2 2 1 1 2 2 1 1 2 1 8 0 0 0 0 0 2 1 1 3 2 14 0 1 0 3 3 3 3 16 0 0 0 4 5 5 30 5 5 28 0 0 0 0 13 0 3 27 26 0 7 0 6 1 0 0 0 0 0
0 12 0 31 29 0 0 29 29 0 14 0 0 11 11 0 6 0 0 6 0 0 0 0 1 1 12 0 14 0 7 0 6 0 4 0 0 4 2 0 2 0 0 2 5 0 0 0 0 1 1 4 0 2 0 0 4 2 0 0 3 8 0 0 0 0 0 2 2 0 0 5 13 0 2 1 0 5 0 5 17 0 0 0 4 0 9 30 0 8 28 0 0 0 2 14 0 4 27 26 0 12 0 0 1 0 0 0 0 0
6 6 14 15 15 15 14 15 15 15 0 14 5 5 6 7 0 6 5 0 1 1 0 0 0 0 6 6 7 7 0 7 3 4 0 4 3 0 1 1 0 2 3 0 4 1 1 0 0 0 0 0 4 0 3 3 0 0 2 4 0 8 0 2 3 0 7 1 0 1 3 0 7 0 0 0 5 0 7 0 15 6 0 15 1 6 0 15 5 0 15 5 0 14 0 13 14 1 14 14 14 0 1 11 0 1 0 0 0 0
5 6 14 15 15 15 14 14 16 16 7 7 5 5 6 6 4 3 2 2 1 1 1 0 0 0 6 6 7 7 3 3 3 3 2 2 2 2 1 2 1 1 1 1 4 1 1 1 0 0 0 2 2 2 1 2 2 1 1 2 2 8 1 1 1 2 6 1 1 1 2 1 7 0 0 0 3 3 3 3 16 3 3 15 1 3 3 15 3 2 14 3 2 14 0 13 14 1 14 14 14 6 0 6 0 0 0 0 0 0
6 6 15 14 14 15 15 14 14 15 14 0 5 6 6 7 6 0 0 4 1 0 1 0 1 1 6 7 7 7 7 0 3 4 4 0 0 3 1 1 2 0 0 2 3 1 0 1 0 1 0 5 0 3 0 0 3 2 0 0 3 7 1 0 0 3 6 1 2 0 0 3 7 0 1 1 0 5 0 6 18 0 6 15 1 0 5 15 0 5 14 0 4 14 1 15 14 1 14 13 14 11 0 0 1 0 0 0 0 0
11 0 29 0 0 30 28 0 0 30 0 13 10 0 0 12 0 6 5 0 4 2 0 0 0 0 0 13 0 15 0 7 0 6 0 3 3 0 0 2 0 1 2 0 3 3 2 0 0 0 0 0 5 0 3 5 0 0 2 4 0 8 0 3 6 0 13 0 0 0 0 0 0 0 0 0 6 0 7 0 17 11 0 30 0 0 0 0 0 0 0 9 0 28 0 14 28 0 0 0 28 0 1 11 0 1 0 0 0 0
11 0 29 0 0 29 28 0 0 30 7 7 10 0 0 12 3 3 2 3 4 1 1 0 0 0 0 13 0 14 3 3 0 6 2 1 2 2 0 2 1 1 1 1 3 3 1 1 0 0 0 3 3 2 2 2 2 1 1 2 2 7 2 2 3 3 12 0 0 0 0 0 0 0 0 0 3 3 4 3 17 6 5 30 0 0 0 0 0 0 0 5 4 29 0 14 28 0 0 0 29 6 0 5 0 0 0 0 0 0
11 0 29 0 0 29 28 0 0 29 13 0 11 0 0 12 6 0 0 5 5 0 2 0 0 0 0 13 0 15 7 0 0 7 3 0 0 3 0 2 1 0 0 2 2 3 0 2 0 0 0 6 0 4 0 0 4 3 0 0 3 8 3 0 0 5 12 0 0 0 0 0 0 0 0 1 0 5 0 7 17 0 11 30 0 0 0 0 0 0 0 0 9 29 1 15 28 0 0 0 27 12 0 0 0 0 0 0 0 0
0 5 0 21 13 0 0 0 0 0 0 0 0 43 26 0 0 19 10 26 0 0 0 7 10 0 3 0 0 0 0 0 9 0 0 7 4 10 4 0 0 4 3 8 0 0 0 0 3 5 0 0 0 0 6 3 8 0 3 2 7 0 0 0 0 0 0 6 0 3 2 7 0 3 5 0 10 25 8 21 0 0 0 0 21 9 24 0 6 19 0 0 0 0 0 0 0 0 0 0 0 0 0 0 32 2 0 2 5 1
0 4 0 20 14 0 0 0 0 0 0 0 0 43 27 0 9 11 5 30 0 0 0 3 11 3 4 0 0 0 0 0 9 0 3 4 2 11 5 0 2 2 2 9 0 0 0 0 1 5 1 0 0 3 3 2 10 2 2 1 8 0 0 0 0 0 0 6 1 2 1 8 0 1 5 1 5 27 4 23 0 0 0 0 22 5 26 0 3 22 0 0 0 0 5 0 0 0 0 0 0 0 0 0 36 0 0 1 5 0
0 5 0 20 14 0 0 0 0 0 0 0 0 45 30 0 17 0 0 33 0 0 0 0 10 6 4 0 0 0 0 0 10 0 6 0 0 13 5 0 4 0 0 10 0 0 0 0 0 5 3 0 0 5 0 0 11 4 0 0 10 0 0 0 0 0 0 7 2 0 0 8 0 0 5 3 0 31 0 27 0 0 0 0 23 0 27 0 0 24 0 0 0 0 10 0 0 0 0 0 0 0 0 0 39 0 0 0 4 0
1 1 7 6 5 9 0 0 0 0 0 0 17 22 13 31 0 16 6 19 10 5 7 2 3 0 1 3 0 0 0 0 4 10 0 5 2 7 2 4 0 3 2 5 0 4 2 3 1 2 0 0 0 0 8 3 9 0 4 3 7 0 0 4 2 5 0 2 0 2 1 3 0 2 3 0 11 29 8 22 0 5 17 0 8 4 13 0 3 10 0 5 14 0 0 0 0 0 0 0 0 0 0 0 25 3 1 1 2 1
1 1 7 5 4 9 0 0 0 0 0 0 18 22 14 32 9 8 3 21 10 3 8 1 3 1 1 2 0 0 0 0 4 10 3 3 1 7 2 4 2 2 1 5 0 4 1 4 1 2 1 0 0 4 4 2 10 3 2 1 8 0 1 2 1 6 0 2 1 1 1 4 0 1 3 1 6 32 4 26 0 3 21 0 8 2 13 0 2 12 0 3 16 0 4 0 0 0 0 0 0 0 0 0 27 0 0 1 2 0
2 1 7 5 4 9 0 0 0 0 0 0 21 21 14 33 16 0 0 23 10 0 8 0 3 3 1 2 0 0 0 0 5 10 6 0 0 9 2 4 4 0 0 6 0 4 0 4 0 2 1 0 0 8 0 0 11 5 0 0 9 0 3 0 0 7 0 3 2 0 0 4 0 0 3 2 0 34 0 30 0 0 24 0 9 0 14 0 0 13 0 0 18 0 10 0 0 0 0 0 0 0 0 0 29 0 0 0 2 0
1 0 4 0 0 5 0 0 0 0 0 0 38 0 0 63 0 10 2 9 36 6 6 0 0 0 0 2 0 0 0 0 0 22 0 3 1 3 0 6 0 1 1 2 0 15 2 2 0 0 0 0 0 0 12 3 11 0 5 2 6 0 0 9 2 9 0 0 0 0 0 0 0 0 0 0 12 44 9 28 0 9 36 0 0 0 0 0 0 0 0 7 24 0 0 0 0 0 0 0 0 0 0 0 0 7 5 0 0 0
1 0 2 0 0 3 0 0 0 0 0 0 37 0 0 64 7 5 1 11 39 3 7 0 0 0 0 1 0 0 0 0 0 22 3 2 0 4 0 5 1 1 0 2 0 15 1 3 0 0 0 0 0 8 5 1 11 4 2 1 7 0 5 4 1 10 0 0 0 0 0 0 0 0 0 0 6 49 4 33 0 5 44 0 0 0 0 0 0 0 0 4 27 0 2 0 0 0 0 0 0 0 0 0 0 4 3 0 0 0
0 0 0 0 0 0 0 0 0 0 0 0 38 0 0 65 13 0 0 12 42 0 9 0 0 1 0 0 0 0 0 0 0 22 5 0 0 4 0 5 2 0 0 2 0 17 0 3 0 0 0 0 0 15 0 0 11 8 0 0 7 0 8 0 0 10 0 0 0 0 0 0 0 0 0 1 0 55 0 36 0 0 53 0 0 0 0 0 0 0 0 0 29 0 7 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
0 10 0 42 42 0 0 41 41 0 0 11 0 8 9 0 0 2 3 0 0 0 0 1 0 0 10 0 10 0 0 3 2 0 0 1 1 0 0 0 0 0 1 0 2 0 0 0 0 0 0 0 1 0 0 1 0 0 0 1 0 3 0 0 0 0 0 1 0 0 2 0 11 0 0 0 2 0 2 0 11 0 0 0 2 8 0 42 8 0 41 0 0 0 0 10 0 2 40 40 0 0 1 10 1 0 0 0 0 0
0 12 0 41 42 0 0 39 42 0 6 6 0 8 8 0 1 1 2 2 0 0 0 0 0 0 9 0 10 0 2 2 2 0 0 1 1 1 1 0 0 0 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 3 0 0 0 0 0 1 0 0 1 1 12 0 0 0 1 1 1 1 12 0 0 0 3 5 5 40 4 4 41 0 0 0 0 11 0 2 39 40 0 6 0 5 1 0 0 0 0 0
0 10 0 43 42 0 0 41 40 0 11 0 0 8 8 0 3 0 0 3 0 0 0 0 1 0 10 0 10 0 3 0 2 0 1 0 0 1 1 0 0 0 0 1 1 0 0 0 0 0 0 1 0 0 0 0 1 0 0 0 1 3 0 0 0 0 0 1 0 0 0 2 10 0 1 0 0 2 0 2 11 0 0 0 2 0 7 42 0 8 41 0 0 0 0 10 0 2 41 40 0 11 0 0 1 0 0 0 0 0
5 5 20 21 20 21 21 20 20 21 0 11 4 4 5 5 0 3 2 0 1 1 0 0 0 0 5 5 5 6 0 3 1 1 0 1 1 0 0 0 0 0 1 0 1 0 0 0 0 0 0 0 1 0 0 1 0 0 0 1 0 3 0 1 1 0 5 1 0 0 1 0 5 0 0 0 2 0 3 0 11 4 0 21 1 5 0 21 4 0 21 4 0 21 0 10 21 1 20 21 20 0 0 9 0 0 0 0 0 0
4 4 21 21 22 21 20 21 21 20 5 6 4 4 5 5 1 1 1 1 2 0 0 0 0 0 4 5 5 5 2 2 1 1 1 1 0 0 0 1 0 0 0 0 1 1 0 0 0 0 0 1 0 0 0 1 1 0 0 1 1 3 0 0 1 1 5 0 0 0 1 1 5 0 0 0 1 1 1 1 11 2 2 22 1 2 2 21 2 2 21 2 2 20 0 10 20 1 21 20 20 5 0 5 0 0 0 0 0 0
4 4 21 21 21 21 21 21 20 21 9 0 4 4 5 5 3 0 0 2 1 0 1 0 1 0 5 5 5 6 3 0 1 1 1 0 0 1 0 0 0 0 0 1 1 0 0 0 0 0 0 2 0 1 0 0 1 0 0 0 1 3 1 0 0 1 5 0 1 0 0 1 5 0 0 0 0 1 0 3 11 0 4 21 1 0 4 21 0 4 21 0 4 21 0 10 21 1 21 20 20 9 0 0 0 0 0 0 0 0
9 0 41 0 0 42 41 0 0 42 0 10 8 0 0 9 0 2 2 0 3 1 0 0 0 0 0 10 0 10 0 3 0 2 0 1 1 0 0 1 0 0 0 0 1 1 0 0 0 0 0 0 2 0 1 1 0 0 0 1 0 3 0 1 2 0 10 0 0 0 0 0 0 0 0 0 3 0 3 0 11 9 0 42 0 0 0 0 0 0 0 8 0 41 0 10 42 0 0 0 41 0 0 9 0 0 0 0 0 0
9 0 41 0 0 41 40 0 0 40 6 5 9 0 0 10 1 1 1 1 3 1 1 0 0 0 0 11 0 12 2 1 0 3 0 0 0 0 0 0 0 0 0 0 0 1 0 0 0 0 0 1 1 0 0 1 1 0 0 1 0 3 0 1 1 1 10 0 0 0 0 0 0 0 0 0 1 1 2 1 12 4 5 42 0 0 0 0 0 0 0 4 4 41 0 11 41 0 0 0 40 5 0 5 0 0 0 0 0 0
9 0 41 0 0 42 41 0 0 42 10 0 8 0 0 9 3 0 0 1 3 0 1 0 0 0 0 10 0 10 3 0 0 3 1 0 0 1 0 0 0 0 0 0 0 1 0 1 0 0 0 2 0 1 0 0 1 0 0 0 1 3 1 0 0 2 10 0 0 0 0 0 0 0 0 0 0 2 0 3 12 0 9 42 0 0 0 0 0 0 0 0 8 41 0 11 41 0 0 0 41 9 0 0 0 0 0 0 0 0
0 3 0 27 19 0 0 0 0 0 0 0 0 49 32 0 0 13 6 38 0 0 0 5 18 0 2 0 0 0 0 0 5 0 0 3 1 7 1 0 0 1 1 4 0 0 0 0 1 4 0 0 0 0 2 1 5 0 1 0 2 0 0 0 0 0 0 4 0 1 1 5 0 1 4 0 6 32 3 17 0 0 0 0 28 6 35 0 5 30 0 0 0 0 0 0 0 0 0 0 0 0 0 0 40 0 0 2 9 0
0 3 0 27 20 0 0 0 0 0 0 0 0 51 34 0 4 6 3 39 0 0 0 3 17 3 2 0 0 0 0 0 6 0 1 1 1 8 1 0 0 0 0 4 0 0 0 0 1 4 1 0 0 1 1 1 5 0 0 0 3 0 0 0 0 0 0 4 0 1 1 5 0 1 3 1 3 32 1 21 0 0 0 0 28 3 35 0 2 32 0 0 0 0 4 0 0 0 0 0 0 0 0 0 43 0 0 1 8 0
0 3 0 26 21 0 0 0 0 0 0 0 0 52 35 0 9 0 0 42 0 0 0 0 17 5 3 0 0 0 0 0 6 0 2 0 0 8 1 0 1 0 0 4 0 0 0 0 0 4 1 0 0 1 0 0 6 1 0 0 3 0 0 0 0 0 0 4 1 0 0 6 0 0 4 1 0 34 0 20 0 0 0 0 29 0 36 0 0 33 0 0 0 0 8 0 0 0 0 0 0 0 0 0 45 0 0 0 8 0
1 1 9 7 6 13 0 0 0 0 0 0 23 24 15 37 0 10 3 25 14 4 11 2 5 0 1 2 0 0 0 0 2 6 0 2 1 4 0 1 0 1 0 2 0 3 1 2 1 1 0 0 0 0 2 1 5 0 1 1 3 0 0 1 1 4 0 2 0 1 1 2 0 1 2 0 6 39 3 18 0 3 27 0 11 2 16 0 2 16 0 4 25 0 0 0 0 0 0 0 0 0 0 0 34 1 1 1 3 0
1 1 9 7 6 12 0 0 0 0 0 0 23 23 16 39 6 5 2 25 15 2 12 1 4 1 1 2 0 0 0 0 3 6 1 1 0 4 1 1 0 0 0 2 0 3 1 3 0 1 0 0 0 1 1 1 7 0 0 0 3 0 0 1 0 4 0 2 0 1 0 3 0 1 2 1 4 37 2 21 0 2 29 0 11 1 17 0 1 16 0 2 25 0 5 0 0 0 0 0 0 0 0 0 35 0 0 1 3 0
1 1 10 7 6 13 0 0 0 0 0 0 24 23 16 38 9 0 0 27 15 0 13 0 4 3 1 2 0 0 0 0 3 6 2 0 0 4 1 1 1 0 0 2 0 3 0 2 0 1 1 0 0 2 0 0 7 1 0 0 3 0 1 0 0 5 0 2 1 0 0 3 0 0 2 1 0 40 0 21 0 0 31 0 11 0 16 0 0 17 0 0 27 0 8 0 0 0 0 0 0 0 0 0 39 0 0 0 2 0
0 0 3 0 0 4 0 0 0 0 0 0 53 0 0 80 0 5 1 5 52 3 4 0 0 0 0 1 0 0 0 0 0 13 0 1 0 1 0 1 0 0 0 0 0 11 1 1 0 0 0 0 0 0 6 1 7 0 1 0 2 0 0 5 1 7 0 0 0 0 0 0 0 0 0 0 6 57 2 24 0 6 59 0 0 0 0 0 0 0 0 5 43 0 0 0 0 0 0 0 0 0 0 0 0 4 4 0 0 0
0 0 2 0 0 2 0 0 0 0 0 0 50 0 0 79 4 3 0 7 55 2 6 0 0 0 0 0 0 0 0 0 0 14 1 0 0 1 0 1 0 0 0 0 0 12 0 1 0 0 0 0 0 5 3 0 7 1 1 0 2 0 3 2 0 6 0 0 0 0 0 0 0 0 0 0 3 61 1 24 0 4 65 0 0 0 0 0 0 0 0 3 44 0 1 0 0 0 0 0 0 0 0 0 0 2 2 0 0 0
0 0 0 0 0 0 0 0 0 0 0 0 51 0 0 80 8 0 0 8 57 0 6 0 0 0 0 0 0 0 0 0 0 14 1 0 0 1 0 1 0 0 0 0 0 12 0 1 0 0 0 0 0 8 0 0 6 2 0 0 2 0 6 0 0 6 0 0 0 0 0 0 0 0 0 0 0 63 0 25 0 0 71 0 0 0 0 0 0 0 0 0 46 0 5 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
""",
"""
0 0 0 60 60 0 0 60 60 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 60 0 0 60 0 0 0 0 0 0 0 0 0 0 60 60 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
0 0 0 60 60 0 0 60 60 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 60 0 0 60 0 0 0 0 0 0 0 0 0 0 60 60 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
0 0 0 60 60 0 0 60 60 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 60 0 0 60 0 0 0 0 0 0 0 0 0 0 60 60 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
0 0 30 30 30 30 30 30 30 30 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 30 0 0 0 0 30 0 0 30 0 0 0 30 0 0 30 0 0 0 30 30 0 0 30 0 0 0 0 0 0 0 0 0 0 0 0 0
0 0 30 30 30 30 30 30 30 30 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 30 0 0 0 0 30 0 0 30 0 0 0 30 0 0 30 0 0 0 30 30 0 0 30 0 0 0 0 0 0 0 0 0 0 0 0 0
0 0 30 30 30 30 30 30 30 30 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 30 0 0 0 0 30 0 0 30 0 0 0 30 0 0 30 0 0 0 30 30 0 0 30 0 0 0 0 0 0 0 0 0 0 0 0 0
0 0 60 0 0 60 60 0 0 60 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 60 0 0 0 0 0 0 0 0 0 0 0 60 0 0 60 0 0 0 0 0 0 0 60 0 0 0 0 0 0 0 0 0 0 0 0 0
0 0 60 0 0 60 60 0 0 60 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 60 0 0 0 0 0 0 0 0 0 0 0 60 0 0 60 0 0 0 0 0 0 0 60 0 0 0 0 0 0 0 0 0 0 0 0 0
0 0 60 0 0 60 60 0 0 60 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 60 0 0 0 0 0 0 0 0 0 0 0 60 0 0 60 0 0 0 0 0 0 0 60 0 0 0 0 0 0 0 0 0 0 0 0 0
0 0 0 26 27 0 0 0 0 0 0 0 0 56 46 0 0 0 0 85 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 32 0 0 73 0 0 82 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 53 0 0 0 0 0 0 0 0 0
0 0 0 26 27 0 0 0 0 0 0 0 0 56 46 0 0 0 0 85 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 32 0 0 73 0 0 82 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 53 0 0 0 0 0 0 0 0 0
0 0 0 26 27 0 0 0 0 0 0 0 0 56 46 0 0 0 0 85 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 32 0 0 73 0 0 82 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 53 0 0 0 0 0 0 0 0 0
0 0 11 8 9 12 0 0 0 0 0 0 30 30 23 37 0 0 0 51 29 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 29 0 0 0 0 50 0 11 0 0 31 0 0 37 0 0 0 42 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 40 0 0 0 0 0 0 0 0 0
0 0 11 8 9 12 0 0 0 0 0 0 30 30 23 37 0 0 0 51 29 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 29 0 0 0 0 50 0 11 0 0 31 0 0 37 0 0 0 42 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 40 0 0 0 0 0 0 0 0 0
0 0 11 8 9 12 0 0 0 0 0 0 30 30 23 37 0 0 0 51 29 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 29 0 0 0 0 50 0 11 0 0 31 0 0 37 0 0 0 42 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 40 0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0 0 0 0 72 0 0 96 0 0 0 0 72 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 72 0 0 0 0 96 0 0 0 0 0 0 0 0 0 0 0 72 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0 0 0 0 72 0 0 96 0 0 0 0 72 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 72 0 0 0 0 96 0 0 0 0 0 0 0 0 0 0 0 72 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0 0 0 0 72 0 0 96 0 0 0 0 72 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 72 0 0 0 0 96 0 0 0 0 0 0 0 0 0 0 0 72 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
0 40 0 22 28 0 0 14 16 0 0 27 0 18 19 0 0 36 20 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 6 0 10 27 0 37 0 0 0 0 0 0 0 0 0 2 0 13 0 20 12 0 23 0 0 0 0 0 0 0 1 0 8 12 12 0 0 0 0 14 16 1 0 9 0 0 17 0 0 0 0
0 30 0 22 22 0 0 17 18 0 8 14 0 21 20 0 9 17 12 15 0 15 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1 2 2 3 3 3 0 0 0 0 0 0 0 0 0 0 7 6 6 13 10 30 4 1 1 0 0 0 0 0 0 4 3 8 5 22 5 4 21 0 0 0 0 2 0 0 2 2 5 17 15 0 0 0 5 4 10 2 2 5 0 0 4 0 0 1 0
0 28 0 22 19 0 0 22 20 0 15 0 0 24 20 0 19 0 0 29 0 22 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 3 0 6 0 0 10 0 0 0 0 0 0 0 0 0 0 7 11 0 0 17 28 10 0 5 0 0 0 0 0 0 4 5 0 11 22 0 7 18 0 0 0 0 7 0 0 4 4 0 22 18 0 0 0 12 0 0 3 4 0 0 0 0 0 0 2 0
10 30 6 18 15 11 3 12 8 7 0 26 4 14 10 8 0 34 19 0 5 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 2 0 3 2 0 0 0 0 0 0 0 3 5 0 9 2 0 8 18 0 28 0 1 0 0 0 0 3 0 6 1 0 10 0 17 6 0 12 0 6 0 8 0 0 3 0 0 6 10 6 0 3 5 0 13 16 0 0 6 0 4 15 0 3 0 0
9 23 6 17 11 10 5 14 9 8 7 14 5 16 10 11 9 18 10 14 1 13 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1 2 2 3 3 3 0 0 0 0 0 2 2 3 3 9 3 5 5 9 8 22 3 1 1 0 0 0 2 2 6 1 2 6 5 16 3 2 11 1 4 2 9 2 0 5 1 2 4 13 8 1 2 7 5 3 9 1 2 4 1 2 4 0 0 1 1
8 20 6 16 10 9 7 17 10 10 14 0 7 18 11 12 17 0 0 27 1 20 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 3 0 6 0 0 10 0 0 0 0 0 2 0 0 5 8 3 10 0 0 14 21 10 0 5 0 0 0 0 3 6 2 5 0 9 16 0 4 9 2 0 4 8 6 0 7 1 4 0 17 9 2 0 9 10 0 0 1 4 0 2 0 0 0 0 2 1
20 20 13 14 0 23 7 8 0 14 0 27 8 9 0 16 0 33 19 0 9 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 3 0 5 4 0 0 0 0 0 0 0 6 9 0 19 0 0 5 10 0 19 0 2 0 0 0 0 6 0 12 0 0 7 0 13 0 0 0 0 12 0 18 0 0 6 0 0 4 7 0 0 6 10 0 12 16 0 0 4 0 7 13 0 5 0 0
16 16 12 12 0 20 9 10 0 16 8 14 10 11 0 19 9 17 9 15 7 10 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1 2 2 4 3 4 0 0 0 0 0 3 4 5 6 17 0 3 3 6 5 16 4 2 2 0 0 0 3 4 12 0 2 4 4 11 0 0 0 3 6 4 17 2 0 9 0 1 3 9 0 2 4 13 6 3 10 0 1 3 2 4 3 1 2 0 0
15 14 12 11 0 18 12 12 0 20 14 0 13 13 0 21 16 0 0 27 5 17 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 3 0 6 0 0 11 0 0 0 0 0 4 0 0 10 16 0 6 0 0 10 15 10 0 6 0 0 0 0 7 12 0 3 0 6 11 0 0 0 5 0 7 15 7 0 12 0 3 0 12 0 5 0 17 10 0 0 0 3 0 4 0 0 2 0 1 1
0 24 0 18 21 0 0 0 0 0 0 0 0 29 29 0 0 63 17 39 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 18 0 21 22 35 0 0 0 0 0 0 0 0 0 0 8 0 15 23 0 12 23 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 9 0 18 0 0 36 0 0 0 0
0 18 0 18 16 0 0 0 0 0 0 0 0 38 31 0 5 33 11 48 0 22 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1 7 3 11 0 0 0 0 0 0 0 0 0 0 19 4 12 10 28 0 7 2 8 0 0 0 0 0 0 14 2 9 24 0 5 16 0 0 0 0 0 6 0 0 0 0 0 0 0 0 0 0 0 0 0 19 3 12 0 0 8 0 0 10 0
0 18 0 18 13 0 0 0 0 0 0 0 0 47 34 0 14 0 0 64 0 32 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 6 0 0 21 0 0 0 0 0 0 0 0 0 0 19 11 0 0 30 0 15 0 16 0 0 0 0 0 0 15 7 0 26 0 0 13 0 0 0 0 0 12 0 0 0 0 0 0 0 0 0 0 0 0 0 26 12 0 0 0 0 0 0 11 0
5 18 5 16 11 8 0 0 0 0 0 0 6 25 16 14 0 58 14 34 10 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 7 2 5 0 0 0 0 0 0 6 3 8 0 7 0 20 14 25 0 0 1 3 0 0 0 3 6 0 4 0 12 21 0 6 12 0 0 6 6 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 4 0 14 0 8 29 0 8 0 0
6 14 6 14 8 8 0 0 0 0 0 0 12 32 18 19 5 29 9 42 5 13 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 2 8 3 12 0 0 0 0 0 1 5 2 10 0 8 4 10 7 23 0 5 2 9 0 0 0 2 8 0 6 2 6 21 0 2 8 0 1 3 9 0 5 0 0 0 0 0 0 0 0 0 0 0 0 0 10 4 9 2 5 8 1 2 10 5
7 14 6 13 7 7 0 0 0 0 0 0 17 38 19 22 12 0 0 55 3 20 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 6 0 0 22 0 0 0 0 0 3 0 0 12 0 8 9 0 0 27 0 12 0 16 0 0 0 0 10 0 6 5 0 21 0 0 7 0 3 0 10 0 9 0 0 0 0 0 0 0 0 0 0 0 0 0 13 13 0 7 0 0 2 0 13 6
10 12 10 13 0 17 0 0 0 0 0 0 13 20 0 28 0 54 11 30 22 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 13 3 9 0 0 0 0 0 0 13 6 14 0 0 0 15 8 17 0 0 3 7 0 0 0 6 13 0 0 0 9 16 0 0 0 0 0 12 14 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 10 0 14 25 0 13 0 0
10 10 11 11 0 14 0 0 0 0 0 0 22 25 0 35 5 27 6 40 17 7 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 2 10 3 16 0 0 0 0 0 2 8 3 18 0 0 3 8 4 18 0 5 3 13 0 0 0 3 15 0 0 2 4 17 0 0 0 0 3 5 15 0 4 0 0 0 0 0 0 0 0 0 0 0 0 0 0 4 7 6 9 7 5 6 7 5
11 10 10 9 0 12 0 0 0 0 0 0 30 29 0 40 10 0 0 52 15 12 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 6 0 0 27 0 0 0 0 0 4 0 0 23 0 0 7 0 0 22 0 10 0 19 0 0 0 0 18 0 0 5 0 18 0 0 0 0 6 0 15 0 8 0 0 0 0 0 0 0 0 0 0 0 0 0 0 11 0 16 0 0 9 0 9 7
0 11 0 14 16 0 0 12 13 0 0 13 0 9 11 0 0 12 9 0 0 0 12 0 12 0 0 14 11 0 0 14 13 0 8 0 0 11 12 0 13 0 0 0 10 0 13 13 0 0 12 13 0 17 0 0 0 0 0 2 0 6 11 0 12 0 8 0 10 0 15 0 0 0 2 0 9 0 13 7 0 14 0 0 0 0 0 9 0 1 0 5 9 10 0 0 0 0 4 8 1 0 3 0 0 3 0 0 0 0
0 11 0 13 14 0 0 12 14 0 6 7 0 9 11 0 6 6 6 5 0 0 11 0 13 0 6 7 11 0 6 7 7 7 8 0 5 6 6 7 12 0 1 5 5 6 6 7 7 5 6 7 7 16 0 0 0 0 0 2 4 3 5 5 12 1 4 5 5 6 15 0 0 0 2 2 5 4 13 3 4 13 0 0 0 0 1 9 0 2 1 2 10 11 0 0 0 4 1 5 1 1 1 0 0 1 0 0 0 0
0 10 0 13 13 0 0 13 14 0 12 0 0 9 12 0 11 0 0 11 0 2 11 0 14 0 12 0 13 0 12 0 0 14 8 0 10 0 0 12 12 0 2 10 0 12 0 0 14 10 0 0 14 17 0 0 0 0 0 2 7 0 0 9 12 3 0 10 0 11 15 0 0 0 2 3 0 9 13 0 6 11 0 0 0 0 3 11 0 2 3 0 11 11 0 0 0 7 0 0 1 1 0 0 0 0 0 0 0 0
5 5 8 8 8 7 6 6 7 6 0 12 5 5 6 5 0 11 9 0 1 0 6 5 7 6 0 14 7 6 0 13 12 0 5 4 0 11 11 0 12 1 0 0 11 0 13 13 0 0 12 14 0 16 0 4 5 0 7 0 0 4 5 0 6 0 8 0 11 0 15 5 0 8 0 0 5 0 7 3 0 6 0 4 0 6 0 9 5 0 0 2 5 5 0 2 5 0 4 8 0 0 2 0 2 3 0 0 0 0
6 5 8 7 7 6 7 6 7 7 5 6 5 5 6 6 5 6 4 5 0 1 5 5 6 7 6 7 6 6 7 8 6 7 4 4 5 6 6 6 12 0 1 5 5 6 6 6 7 5 6 7 7 15 2 2 3 3 7 1 2 2 3 2 6 1 5 5 6 6 15 2 2 7 1 1 2 2 6 2 2 6 1 2 2 6 1 10 6 1 1 1 5 6 1 1 5 4 1 4 0 0 1 0 1 1 0 0 0 0
6 5 7 6 7 6 7 7 8 7 11 0 5 5 6 6 10 0 0 9 1 1 5 5 7 7 12 0 7 7 13 0 0 13 4 4 10 0 0 12 11 1 2 9 0 13 0 0 14 11 0 0 14 15 3 0 0 5 7 0 4 0 0 5 6 3 0 10 0 12 15 0 5 7 0 2 0 5 6 0 4 6 1 0 3 5 3 12 6 0 2 0 6 6 1 0 5 7 0 0 0 1 0 1 0 0 0 0 0 0
12 0 15 0 0 13 13 0 0 13 0 12 9 0 0 11 0 12 8 0 2 0 0 11 0 13 0 14 0 12 0 15 12 0 0 7 0 11 11 0 12 2 0 0 11 0 13 13 0 0 12 13 0 16 0 7 10 0 13 0 0 0 0 0 0 0 9 0 12 0 16 10 0 15 0 0 0 0 0 0 0 0 0 8 0 11 0 10 11 0 0 0 0 0 0 4 9 0 3 7 0 0 0 0 3 3 0 1 0 0
11 0 15 0 0 13 14 0 0 13 6 6 9 0 0 11 5 6 4 5 2 0 0 10 0 13 6 7 0 12 7 7 6 7 0 8 5 6 6 6 11 2 1 5 5 6 7 7 7 6 6 6 7 15 4 4 5 5 13 0 0 0 0 0 0 1 5 5 6 6 15 5 5 14 0 0 0 0 0 0 0 0 1 4 4 11 1 11 12 0 0 0 0 0 1 2 10 4 1 4 0 0 0 1 2 1 0 0 0 0
11 0 14 0 0 12 15 0 0 14 11 0 10 0 0 11 10 0 0 9 2 1 0 10 0 14 12 0 0 13 13 0 0 13 0 8 10 0 0 11 11 3 2 10 0 13 0 0 15 11 0 0 14 15 6 0 0 10 12 0 0 0 0 0 0 3 0 11 0 12 16 0 10 14 0 0 0 0 0 0 0 0 2 0 6 10 3 12 12 0 0 0 0 0 2 0 10 8 0 0 0 0 0 2 0 0 1 0 0 0
0 6 0 9 12 0 0 0 0 0 0 0 0 18 23 0 0 25 12 15 0 0 7 0 0 0 0 0 16 0 0 19 9 12 14 0 0 19 10 14 0 0 0 0 0 0 18 9 11 0 17 10 13 0 0 0 0 0 0 8 0 10 9 9 0 0 8 11 10 13 0 0 0 0 8 0 11 10 0 9 12 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 11 0 11 0 0 12 0 0 0 0
0 5 0 8 10 0 0 0 0 0 0 0 0 20 25 0 8 13 6 22 0 3 5 0 0 0 0 0 17 0 6 11 5 18 14 0 6 10 6 19 0 0 3 0 0 7 10 6 17 6 10 6 19 0 0 0 0 0 0 8 5 4 4 10 0 3 5 17 6 18 0 0 0 0 9 3 5 13 0 4 13 0 0 0 0 0 4 0 0 0 0 0 0 0 0 0 0 0 0 0 15 5 5 0 0 2 0 0 1 0
0 5 0 8 9 0 0 0 0 0 0 0 0 23 27 0 15 0 0 28 0 5 5 0 0 0 0 0 20 0 13 0 0 24 16 0 13 0 0 24 0 0 5 0 0 15 0 0 25 15 0 0 26 0 0 0 0 0 0 7 9 0 0 12 0 6 0 24 0 26 0 0 0 0 9 5 0 15 0 0 11 0 0 0 0 0 8 0 0 0 0 0 0 0 0 0 0 0 0 0 16 10 0 0 0 0 0 0 1 0
4 3 6 5 5 5 0 0 0 0 0 0 12 11 13 13 0 21 8 12 2 0 3 3 0 0 0 0 10 9 0 19 8 11 9 7 0 18 9 12 0 2 0 0 0 0 20 8 12 0 18 9 13 0 0 7 5 6 0 2 0 5 4 4 0 0 9 12 11 14 0 6 8 0 3 0 5 6 0 4 6 0 0 5 4 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 5 0 7 0 8 12 0 2 0 0
3 2 6 4 4 4 0 0 0 0 0 0 13 12 15 13 7 11 5 18 2 1 3 2 0 0 0 0 12 10 6 10 4 16 9 7 6 10 5 17 0 2 1 0 0 7 10 5 18 6 10 5 19 0 3 4 2 9 0 2 3 2 2 6 0 2 5 19 6 20 0 3 11 0 2 2 2 7 0 2 6 0 2 2 5 0 3 0 0 0 0 0 0 0 0 0 0 0 0 0 5 4 4 4 4 3 1 1 1 1
4 3 6 4 4 3 0 0 0 0 0 0 16 12 15 13 12 0 0 23 2 3 2 2 0 0 0 0 13 11 13 0 0 22 10 7 12 0 0 23 0 2 3 0 0 14 0 0 25 14 0 0 26 0 5 0 0 11 0 2 5 0 0 6 0 5 0 27 0 28 0 0 12 0 2 3 0 7 0 0 6 0 3 0 5 0 6 0 0 0 0 0 0 0 0 0 0 0 0 0 6 9 0 9 0 0 2 0 1 1
6 0 12 0 0 7 0 0 0 0 0 0 25 0 0 24 0 20 7 10 9 0 0 4 0 0 0 0 0 21 0 20 8 11 0 13 0 17 7 11 0 8 0 0 0 0 22 9 13 0 20 9 13 0 0 12 7 9 0 0 0 0 0 0 0 0 12 16 13 17 0 11 14 0 0 0 0 0 0 0 0 0 0 8 6 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 13 9 0 7 0 0
6 0 10 0 0 6 0 0 0 0 0 0 28 0 0 24 6 10 4 17 8 1 0 4 0 0 0 0 0 21 7 10 5 17 0 12 6 9 4 16 0 8 1 0 0 8 12 5 19 7 11 5 19 0 4 6 4 13 0 0 0 0 0 0 0 1 6 24 7 24 0 5 19 0 0 0 0 0 0 0 0 0 2 4 7 0 2 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 9 6 2 6 3 0 0
6 0 10 0 0 5 0 0 0 0 0 0 30 0 0 24 14 0 0 22 8 1 0 4 0 0 0 0 0 22 15 0 0 23 0 13 12 0 0 21 0 8 2 0 0 17 0 0 27 15 0 0 27 0 8 0 0 17 0 0 0 0 0 0 0 3 0 31 0 32 0 0 23 0 0 0 0 0 0 0 0 0 4 0 7 0 4 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 15 0 0 10 0 0 0
0 24 0 37 42 0 0 31 33 0 0 21 0 16 17 0 0 11 8 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 2 0 1 9 0 24 0 0 0 0 0 0 0 0 0 2 0 12 0 37 9 0 41 0 0 0 0 0 0 0 2 0 9 29 31 0 0 0 0 6 18 1 0 4 0 0 3 0 0 0 0
0 22 0 37 38 0 0 33 34 0 8 11 0 16 16 0 4 5 5 7 0 4 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 3 1 1 4 4 22 1 1 1 0 0 0 0 0 0 3 1 7 6 36 5 6 38 0 0 0 0 1 0 0 2 1 4 33 34 0 0 0 7 1 10 1 1 2 0 0 1 0 0 0 0
0 20 0 37 37 0 0 36 36 0 16 0 0 15 15 0 7 0 0 15 0 6 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1 0 1 0 0 2 0 0 0 0 0 0 0 0 0 0 3 3 0 0 7 21 2 0 3 0 0 0 0 0 0 3 3 0 11 37 0 10 36 0 0 0 0 3 0 0 3 2 0 36 36 0 0 0 14 0 0 1 1 0 0 0 0 0 0 1 0
9 14 15 24 21 19 12 20 17 16 0 20 6 10 8 8 0 11 7 0 3 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1 0 1 1 0 0 0 0 0 0 0 1 2 0 9 1 0 1 5 0 15 0 1 0 0 0 0 4 0 16 1 0 7 0 24 5 0 20 0 6 0 17 0 0 12 1 0 5 20 16 0 4 14 0 5 17 0 0 2 0 2 3 0 1 0 0
9 13 15 23 20 18 13 22 18 16 8 11 5 9 8 8 4 5 4 7 2 2 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1 1 1 0 0 0 0 0 0 1 1 2 9 1 1 1 2 3 13 1 1 1 0 0 0 2 2 15 1 1 4 4 24 2 3 19 1 3 3 17 1 0 13 1 1 3 21 17 1 2 16 7 1 9 0 1 1 1 1 1 0 1 0 0
8 13 14 22 18 18 15 23 18 18 15 0 6 10 8 8 7 0 0 12 1 6 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1 0 1 0 0 2 0 0 0 0 0 1 0 0 3 8 1 2 0 0 5 13 2 0 3 0 0 0 0 5 14 1 2 0 8 23 0 6 18 2 0 5 18 3 0 15 1 2 0 22 18 1 0 18 13 0 0 1 1 0 1 0 0 0 0 0 0
17 5 31 10 0 38 25 8 0 32 0 20 12 4 0 15 0 10 7 0 6 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 2 0 2 2 0 0 0 0 0 0 0 2 4 0 17 0 0 1 2 0 6 0 2 0 0 0 0 7 0 32 0 0 3 0 10 0 0 0 0 11 0 36 0 0 25 0 0 2 8 0 0 8 29 0 4 17 0 0 1 0 3 2 0 2 0 0
16 5 29 9 0 37 26 8 0 34 8 11 11 4 0 15 4 5 3 7 7 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1 1 1 1 1 1 0 0 0 0 0 1 1 2 3 17 0 1 0 1 1 6 0 1 2 0 0 0 4 6 30 0 1 2 2 9 0 0 0 1 5 6 35 1 0 26 0 1 1 8 0 1 4 32 8 1 9 0 0 1 0 2 1 0 1 0 0
15 5 28 9 0 35 28 9 0 36 15 0 12 4 0 16 7 0 0 12 5 4 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 2 0 1 0 0 3 0 0 0 0 0 1 0 0 7 16 0 1 0 0 2 5 2 0 4 0 0 0 0 10 29 0 1 0 3 10 0 0 0 4 0 10 34 3 0 28 0 1 0 10 0 3 0 35 13 0 0 0 0 0 1 0 0 1 0 0 0
0 10 0 21 24 0 0 0 0 0 0 0 0 41 39 0 0 41 7 57 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 14 0 5 6 25 0 0 0 0 0 0 0 0 0 0 19 0 10 48 0 8 50 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 26 0 15 0 0 14 0 0 0 0
0 9 0 22 24 0 0 0 0 0 0 0 0 43 42 0 1 22 5 61 0 11 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 2 1 6 0 0 0 0 0 0 0 0 0 0 14 1 3 3 20 0 1 1 12 0 0 0 0 0 0 22 1 6 44 0 4 41 0 0 0 0 0 3 0 0 0 0 0 0 0 0 0 0 0 0 0 33 1 7 0 0 3 0 0 11 0
0 9 0 23 23 0 0 0 0 0 0 0 0 48 45 0 4 0 0 68 0 20 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1 0 0 10 0 0 0 0 0 0 0 0 0 0 14 2 0 0 20 0 4 0 20 0 0 0 0 0 0 24 3 0 42 0 0 35 0 0 0 0 0 10 0 0 0 0 0 0 0 0 0 0 0 0 0 39 5 0 0 0 0 0 0 11 0
3 5 9 13 11 11 0 0 0 0 0 0 15 30 19 25 0 37 4 41 17 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 4 1 6 0 0 0 0 0 0 3 1 10 0 6 0 5 2 14 0 0 1 12 0 0 0 3 22 0 10 0 6 33 0 3 24 0 0 4 18 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 17 0 9 0 8 11 0 7 0 0
4 5 10 12 10 11 0 0 0 0 0 0 21 32 23 27 1 19 3 46 12 4 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 3 1 9 0 0 0 0 0 0 2 1 10 0 6 1 3 1 13 0 1 1 19 0 0 0 2 23 0 10 1 3 30 0 1 20 0 1 3 20 0 3 0 0 0 0 0 0 0 0 0 0 0 0 0 20 2 4 2 4 3 2 3 7 5
5 5 11 12 10 11 0 0 0 0 0 0 25 34 26 29 3 0 0 53 9 7 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1 0 0 12 0 0 0 0 0 1 0 0 12 0 5 2 0 0 14 0 3 0 23 0 0 0 0 24 0 9 3 0 29 0 0 19 0 2 0 22 0 5 0 0 0 0 0 0 0 0 0 0 0 0 0 21 7 0 6 0 0 3 0 9 8
4 2 14 6 0 17 0 0 0 0 0 0 37 17 0 53 0 29 1 22 38 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 11 1 10 0 0 0 0 0 0 9 1 13 0 0 0 3 1 5 0 0 2 29 0 0 0 3 46 0 0 0 2 19 0 0 0 0 0 6 36 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 5 0 15 8 0 15 0 0
5 2 15 6 0 16 0 0 0 0 0 0 39 17 0 53 1 16 1 34 35 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 6 1 15 0 0 0 0 0 0 4 1 17 0 0 0 2 0 7 0 0 1 34 0 0 0 2 45 0 0 1 1 18 0 0 0 0 3 3 34 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 2 2 8 8 2 9 8 2 3
6 2 14 5 0 15 0 0 0 0 0 0 42 17 0 56 2 0 0 44 35 2 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1 0 0 19 0 0 0 0 0 1 0 0 21 0 0 1 0 0 8 0 1 0 38 0 0 0 0 46 0 0 2 0 18 0 0 0 0 5 0 34 0 3 0 0 0 0 0 0 0 0 0 0 0 0 0 0 5 0 16 0 0 15 0 2 4
0 22 0 19 22 0 0 13 16 0 0 20 0 13 16 0 0 23 16 0 0 0 6 0 5 0 0 7 5 0 0 8 7 0 3 0 0 6 6 0 7 0 0 0 5 0 7 7 0 0 6 7 0 10 0 0 0 0 0 4 0 10 19 0 23 0 3 0 5 0 7 0 0 0 2 0 12 0 17 9 0 18 0 0 0 0 0 3 0 1 0 7 11 12 0 0 0 0 8 12 1 0 6 0 0 8 0 0 0 0
0 19 0 17 19 0 0 15 16 0 8 11 0 14 17 0 9 12 9 10 0 4 5 0 5 0 3 4 6 0 3 4 4 4 3 0 2 3 3 3 6 0 2 2 3 3 4 5 5 3 3 4 4 9 0 0 0 0 0 4 6 5 10 8 21 2 2 2 2 3 7 0 0 0 3 3 6 6 17 4 5 17 0 0 0 0 2 5 0 2 2 4 13 13 0 0 0 5 2 7 1 1 3 0 0 2 0 0 0 0
0 18 0 19 17 0 0 18 18 0 15 0 0 16 17 0 15 0 0 19 0 8 5 0 6 0 5 0 7 0 7 0 0 9 2 0 3 0 0 6 5 0 5 5 0 8 0 0 11 5 0 0 8 11 0 0 0 0 0 5 10 0 0 13 19 7 0 6 0 5 8 0 0 0 3 4 0 10 17 0 7 14 0 0 0 0 5 7 0 3 4 0 15 14 0 0 0 10 0 0 2 3 0 0 0 0 0 0 1 0
8 15 8 13 11 10 5 10 8 7 0 19 4 9 8 8 0 22 14 0 1 0 3 2 2 2 0 7 3 3 0 9 7 0 2 2 0 6 6 0 6 0 0 0 5 0 8 7 0 0 6 7 0 10 0 4 6 0 9 1 0 7 12 0 15 0 3 0 4 0 7 4 0 7 1 0 8 0 11 5 0 9 0 6 0 8 0 4 4 1 0 5 8 6 0 3 5 0 8 11 0 0 4 0 3 8 0 0 0 0
8 13 7 12 9 9 5 10 8 8 7 10 5 11 8 8 8 11 8 10 1 4 3 2 3 3 3 4 3 3 3 5 3 4 2 1 2 3 3 3 5 0 2 2 3 4 4 4 5 3 3 4 4 9 2 2 3 3 8 1 4 4 6 5 14 2 2 2 3 3 7 2 2 7 1 2 4 4 11 2 3 8 1 3 2 7 2 5 5 1 1 3 9 7 1 2 6 5 2 7 1 1 2 1 2 2 0 0 0 0
7 12 7 12 8 8 7 13 9 9 14 0 6 11 9 9 14 0 0 18 0 7 3 2 3 3 5 0 4 4 6 0 0 9 2 1 4 0 0 5 5 0 4 5 0 7 0 0 11 5 0 0 8 10 3 0 0 6 8 1 8 0 0 9 13 7 0 6 0 5 8 0 4 6 1 4 0 7 10 0 4 7 2 0 4 7 5 7 6 1 3 0 10 7 2 0 7 9 0 0 1 3 0 2 0 0 0 0 1 0
16 8 15 7 0 19 10 5 0 14 0 20 9 5 0 14 0 21 13 0 4 0 0 5 0 5 0 7 0 6 0 9 7 0 0 3 0 5 5 0 6 2 0 0 6 0 9 8 0 0 6 7 0 11 0 7 10 0 16 0 0 3 5 0 8 0 4 0 5 0 8 8 0 13 0 0 4 0 7 0 0 0 0 11 0 14 0 4 8 0 0 2 4 0 0 6 10 0 8 11 0 0 2 0 5 8 0 2 0 0
15 7 13 6 0 17 11 5 0 16 8 10 9 5 0 15 8 11 7 11 4 2 0 5 0 5 3 4 0 6 3 5 4 5 0 2 2 3 2 3 5 2 1 3 3 3 4 4 5 3 3 4 4 10 3 4 5 6 15 0 2 2 3 3 7 2 3 3 3 3 8 4 4 13 0 1 2 2 6 0 0 0 2 6 4 13 2 5 10 0 1 1 5 0 2 3 11 5 2 7 0 1 1 2 3 2 1 1 0 0
14 6 13 6 0 15 14 6 0 17 14 0 12 6 0 16 15 0 0 17 3 6 0 5 0 6 5 0 0 7 7 0 0 9 0 3 3 0 0 5 4 2 4 6 0 8 0 0 12 5 0 0 8 11 5 0 0 10 14 0 4 0 0 5 6 6 0 7 0 6 8 0 8 12 0 2 0 4 6 0 0 0 4 0 7 13 4 7 12 0 2 0 5 0 4 0 13 9 0 0 0 1 0 3 0 0 1 0 1 1
0 13 0 14 18 0 0 0 0 0 0 0 0 24 28 0 0 41 16 26 0 0 3 0 0 0 0 0 6 0 0 11 4 7 5 0 0 10 5 9 0 0 0 0 0 0 10 4 7 0 8 5 8 0 0 0 0 0 0 13 0 17 16 19 0 0 3 5 4 6 0 0 0 0 9 0 14 16 0 11 17 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 10 0 15 0 0 23 0 0 0 0
0 10 0 13 14 0 0 0 0 0 0 0 0 30 30 0 7 21 9 35 0 11 3 0 0 0 0 0 8 0 2 7 3 10 4 0 2 5 3 9 0 0 4 0 0 3 8 4 13 3 6 4 12 0 0 0 0 0 0 13 5 8 7 19 0 5 3 11 3 9 0 0 0 0 12 3 7 18 0 4 14 0 0 0 0 0 6 0 0 0 0 0 0 0 0 0 0 0 0 0 18 5 8 0 0 5 0 0 4 0
0 11 0 13 12 0 0 0 0 0 0 0 0 36 33 0 17 0 0 43 0 15 3 0 0 0 0 0 10 0 6 0 0 14 5 0 4 0 0 12 0 0 6 0 0 9 0 0 21 7 0 0 17 0 0 0 0 0 0 12 11 0 0 21 0 11 0 17 0 15 0 0 0 0 11 6 0 20 0 0 12 0 0 0 0 0 11 0 0 0 0 0 0 0 0 0 0 0 0 0 22 12 0 0 0 0 0 0 5 0
5 9 6 11 9 7 0 0 0 0 0 0 9 19 15 14 0 38 12 21 5 0 2 1 0 0 0 0 4 4 0 12 4 7 2 2 0 9 4 7 0 2 0 0 0 0 12 5 8 0 10 5 9 0 0 7 4 7 0 5 0 12 9 13 0 0 4 6 4 8 0 4 7 0 4 0 9 12 0 5 9 0 0 6 6 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 5 0 12 0 9 20 0 4 0 0
5 7 6 9 7 6 0 0 0 0 0 0 12 22 17 17 6 20 7 29 4 6 1 1 0 0 0 0 5 5 2 7 3 10 3 2 2 4 2 9 0 1 3 0 0 3 9 4 14 2 6 3 13 0 2 4 3 9 0 5 4 5 4 14 0 4 3 11 3 11 0 3 9 0 4 3 4 14 0 2 7 0 2 3 7 0 4 0 0 0 0 0 0 0 0 0 0 0 0 0 9 6 6 4 4 5 1 1 4 2
6 7 6 8 6 5 0 0 0 0 0 0 16 26 18 18 14 0 0 37 3 10 1 1 0 0 0 0 6 6 5 0 0 14 3 3 4 0 0 11 0 1 5 0 0 8 0 0 22 6 0 0 18 0 4 0 0 12 0 5 8 0 0 15 0 9 0 18 0 15 0 0 10 0 4 5 0 15 0 0 7 0 3 0 7 0 9 0 0 0 0 0 0 0 0 0 0 0 0 0 10 13 0 9 0 0 2 0 4 2
8 5 12 7 0 13 0 0 0 0 0 0 18 12 0 28 0 34 9 19 15 0 0 3 0 0 0 0 0 8 0 13 4 7 0 3 0 8 3 6 0 5 0 0 0 0 17 6 11 0 12 5 9 0 0 12 6 12 0 0 0 7 4 6 0 0 6 10 5 9 0 8 14 0 0 0 5 7 0 0 0 0 0 11 10 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 7 0 14 17 0 10 0 0
8 4 10 6 0 10 0 0 0 0 0 0 23 14 0 30 6 18 6 29 13 3 0 2 0 0 0 0 0 10 2 7 2 11 0 3 2 4 2 8 0 5 2 0 0 4 10 4 17 3 7 3 13 0 3 7 3 16 0 0 2 3 2 8 0 3 4 16 3 12 0 4 17 0 0 2 2 9 0 0 0 0 4 5 10 0 4 0 0 0 0 0 0 0 0 0 0 0 0 0 0 4 3 8 8 4 6 5 1 1
9 4 10 5 0 9 0 0 0 0 0 0 29 15 0 31 14 0 0 36 12 6 0 2 0 0 0 0 0 12 6 0 0 15 0 4 3 0 0 10 0 5 3 0 0 10 0 0 25 6 0 0 19 0 6 0 0 20 0 0 5 0 0 9 0 7 0 22 0 18 0 0 19 0 0 3 0 9 0 0 0 0 5 0 11 0 7 0 0 0 0 0 0 0 0 0 0 0 0 0 0 8 0 17 0 0 10 0 2 2
0 13 0 30 33 0 0 27 29 0 0 15 0 10 12 0 0 6 5 0 0 0 13 0 13 0 0 8 6 0 0 4 4 0 2 0 0 2 2 0 6 0 0 0 3 0 2 3 0 0 2 3 0 9 0 0 0 0 0 2 0 2 6 0 15 0 4 0 5 0 17 0 0 0 3 0 9 0 28 7 0 31 0 0 0 0 0 12 0 2 0 6 24 26 0 0 0 0 3 12 1 0 2 0 0 1 0 0 0 0
0 13 0 29 32 0 0 27 29 0 7 8 0 10 12 0 3 3 3 4 0 0 12 0 13 0 4 4 5 0 2 2 2 2 3 0 1 1 1 2 6 0 0 2 2 1 1 2 2 1 1 1 2 8 0 0 0 0 0 2 1 1 3 3 14 0 2 2 2 3 16 0 0 0 3 1 5 5 29 4 5 30 0 0 0 0 0 12 0 2 1 3 26 27 0 0 0 6 1 6 1 0 1 0 0 0 0 0 0 0
0 14 0 29 30 0 0 29 30 0 14 0 0 10 11 0 6 0 0 6 0 1 13 0 14 0 6 0 6 0 3 0 0 5 2 0 1 0 0 3 6 0 1 3 0 2 0 0 4 1 0 0 4 8 0 0 0 0 0 2 2 0 0 5 14 1 0 5 0 6 16 0 0 0 3 2 0 9 28 0 8 29 0 0 0 0 2 13 0 3 2 0 26 28 0 0 0 12 0 0 1 1 0 0 0 0 0 0 0 0
7 6 16 15 16 15 14 13 14 14 0 14 6 6 6 6 0 7 4 0 1 0 7 7 7 7 0 7 3 3 0 4 3 0 2 1 0 2 2 0 5 0 0 0 4 0 3 3 0 0 2 3 0 8 0 1 3 0 8 1 0 1 3 0 7 0 3 0 5 0 17 5 0 16 1 0 5 0 14 4 0 15 0 5 0 14 0 13 13 1 0 3 13 13 0 3 13 0 3 11 0 0 1 0 1 1 0 0 0 0
7 6 15 14 16 15 14 14 15 14 7 7 6 5 6 6 3 3 3 3 1 0 7 6 7 7 3 4 3 3 1 2 2 2 1 1 1 1 1 2 5 1 0 2 2 1 1 1 2 1 1 1 2 9 1 1 1 2 8 0 1 1 1 1 7 0 2 3 2 3 16 2 3 15 1 1 3 2 15 2 3 15 1 2 2 14 0 13 13 1 1 2 13 13 1 2 13 5 1 6 0 0 1 0 1 0 0 0 0 0
7 6 15 14 15 15 16 14 15 16 12 0 6 5 6 6 5 0 0 6 0 1 7 7 7 7 6 0 3 3 3 0 0 4 1 1 2 0 0 3 5 0 1 3 0 2 0 0 4 2 0 0 3 8 1 0 0 3 7 1 2 0 0 3 7 1 0 5 0 6 15 0 5 15 1 2 0 5 14 0 4 14 1 0 4 14 2 14 15 1 1 0 13 15 1 0 14 10 0 0 0 1 0 1 0 0 0 0 0 0
13 0 33 0 0 30 28 0 0 28 0 13 10 0 0 12 0 6 4 0 3 0 0 13 0 14 0 7 0 7 0 4 3 0 0 2 0 2 2 0 4 2 0 0 5 0 3 3 0 0 2 3 0 9 0 3 4 0 15 0 0 0 0 0 0 0 5 0 5 0 17 9 0 32 0 0 0 0 0 0 0 0 0 9 0 27 0 14 27 0 0 0 0 0 0 6 24 0 3 11 0 0 0 0 2 1 0 1 0 0
13 0 31 0 0 29 29 0 0 28 6 8 11 0 0 12 3 3 2 3 2 0 0 13 0 14 4 4 0 6 2 2 1 2 0 2 1 1 1 1 4 2 0 2 2 1 1 2 2 1 1 2 2 9 1 1 2 3 15 0 0 0 0 0 0 0 2 3 3 3 16 4 6 31 0 0 0 0 0 0 0 0 2 5 5 27 0 13 28 0 0 0 0 0 1 3 26 5 1 6 0 0 0 1 1 0 0 1 0 0
13 0 30 0 0 29 30 0 0 30 11 0 11 0 0 12 5 0 0 6 2 1 0 13 0 15 7 0 0 6 3 0 0 4 0 2 2 0 0 2 4 1 1 4 0 2 0 0 4 2 0 0 3 8 2 0 0 6 15 0 0 0 0 0 0 1 0 6 0 6 16 0 10 30 0 0 0 0 0 0 0 0 3 0 8 27 2 15 29 0 0 0 0 0 3 0 27 9 0 0 0 0 0 1 0 0 1 0 0 0
0 5 0 16 22 0 0 0 0 0 0 0 0 31 37 0 0 27 7 35 0 0 4 0 0 0 0 0 9 0 0 8 2 10 7 0 0 6 2 12 0 0 0 0 0 0 4 1 6 0 3 2 8 0 0 0 0 0 0 10 0 4 4 13 0 0 3 13 3 17 0 0 0 0 19 0 9 30 0 8 36 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 28 0 11 0 0 8 0 0 0 0
0 5 0 16 20 0 0 0 0 0 0 0 0 34 41 0 3 14 4 38 0 5 4 0 0 0 0 0 11 0 1 4 1 12 7 0 1 3 1 13 0 0 2 0 0 1 3 1 9 1 2 1 9 0 0 0 0 0 0 9 1 2 2 12 0 2 2 19 2 20 0 0 0 0 20 2 5 29 0 4 32 0 0 0 0 0 5 0 0 0 0 0 0 0 0 0 0 0 0 0 32 3 5 0 0 2 0 0 3 0
0 5 0 16 19 0 0 0 0 0 0 0 0 37 43 0 8 0 0 43 0 9 5 0 0 0 0 0 12 0 3 0 0 14 7 0 2 0 0 13 0 0 4 0 0 2 0 0 11 2 0 0 11 0 0 0 0 0 0 10 3 0 0 12 0 4 0 25 0 25 0 0 0 0 20 4 0 28 0 0 29 0 0 0 0 0 9 0 0 0 0 0 0 0 0 0 0 0 0 0 35 7 0 0 0 0 0 0 3 0
3 2 10 7 9 9 0 0 0 0 0 0 20 19 21 24 0 22 3 22 9 0 2 2 0 0 0 0 7 7 0 8 1 9 4 3 0 5 1 8 0 3 0 0 0 0 7 1 8 0 5 1 8 0 0 4 1 8 0 3 0 2 1 6 0 0 3 19 4 21 0 4 23 0 7 0 4 16 0 3 18 0 0 5 14 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 16 0 7 0 9 7 0 5 0 0
3 2 10 7 8 8 0 0 0 0 0 0 22 20 24 24 2 11 2 28 8 1 2 2 0 0 0 0 7 8 1 4 1 11 3 3 1 3 1 9 0 3 1 0 0 1 4 1 10 1 3 1 9 0 1 2 1 9 0 3 1 1 1 5 0 1 2 24 2 24 0 2 24 0 7 1 2 15 0 1 18 0 2 2 15 0 2 0 0 0 0 0 0 0 0 0 0 0 0 0 17 3 3 4 4 2 3 2 2 2
3 2 10 6 9 8 0 0 0 0 0 0 26 20 25 24 5 0 0 32 7 3 2 2 0 0 0 0 8 8 2 0 0 13 4 4 1 0 0 11 0 3 2 0 0 2 0 0 13 2 0 0 12 0 1 0 0 11 0 3 2 0 0 7 0 2 0 29 0 26 0 0 24 0 6 3 0 15 0 0 17 0 4 0 14 0 5 0 0 0 0 0 0 0 0 0 0 0 0 0 16 8 0 9 0 0 5 0 2 2
3 0 15 0 0 12 0 0 0 0 0 0 44 0 0 46 0 18 2 13 27 0 0 4 0 0 0 0 0 18 0 7 1 6 0 5 0 3 1 3 0 12 0 0 0 0 12 1 10 0 7 1 8 0 0 7 1 10 0 0 0 0 0 0 0 0 4 36 4 28 0 5 44 0 0 0 0 0 0 0 0 0 0 6 22 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 16 6 0 12 0 0
4 0 16 0 0 12 0 0 0 0 0 0 43 0 0 46 1 10 1 22 25 0 0 3 0 0 0 0 0 17 1 4 1 9 0 5 0 2 1 6 0 11 0 0 0 1 6 1 14 0 3 1 10 0 1 4 1 14 0 0 0 0 0 0 0 0 3 40 2 30 0 3 43 0 0 0 0 0 0 0 0 0 3 3 21 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 12 7 1 10 5 0 0
5 0 17 0 0 12 0 0 0 0 0 0 46 0 0 45 4 0 0 28 22 1 0 4 0 0 0 0 0 18 2 0 0 12 0 5 1 0 0 7 0 11 0 0 0 2 0 0 18 2 0 0 13 0 2 0 0 17 0 0 0 0 0 0 0 1 0 45 0 32 0 0 43 0 0 0 0 0 0 0 0 0 5 0 20 0 2 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 20 0 0 17 0 0 1
""",
)


# Preorder. 0 closes a leaf, 1..3 bisect triangle edges 01,12,02, 4..6 bisect t,u,v.
AUDIT_SPLITS = (
  (
    "4152435246354623456235000023000260005260002005004002345230000500002635265000026000035250000060042643"
    "5000350004300300600263600030005465000600400345234560005600000243003000523560060000236000045005006352"
    "6354260000400035400400064000263460000340006005600035235460004000023460000050064546200060040056006004"
    "4500500500426435460060000356000043540000352000064004002635623000200600035230000066000564536400060040"
    "0360010044300300300644000400352634526350003006006200056000460003452350000200500400646006004500026436"
    "5005000360004352000030064004006516004006005104001004654265004001060021600300100412004002600045240010"
    "0120005230002006512600036000126000600152300020052300030024345624000420020060056230002006004600650003"
    "5624004004200200620020065600050046450051000410015000612500056000120050054325462354623456235000023000"
    "6400056006005400054000234524000050040006235650006000023550000046342500025000042300023000632600002300"
    "0546150054000100106004005463500030060046000324523456000500400400423000230005235600000230004510005004"
    "5200050063256235460004000400235400400006324600000324000056000560003252354004000500234000050052000463"
    "4254060000256000040034250002500040063256320000000325200000546516400046000100140040061200600100461004"
    "0060015465243600030060020024300300062300023000460060054365426000200042002006514004300000362002006004"
    "3600030032563245632500003200063000500450004500032452350000300500400400634265000020040034250002000654"
    "1000400514004001001526400400600640020035640040060065005004324564030040060056320003006004600650001450"
    "0500430030032563400034000630006500100165000360001245352634000400640006240002400065100600510003654004"
    "0025000660020053625005002500500651000500632002003200200654152600020053600060012600600500412600060012"
    "6000600514520020025005004530005001420020600430010014532563240000340006400400650050065005003265005006"
    "0060053256006006006200200326006006004352563240000320006340003006500026350003500060053500600300352560"
    "0600600260005600041524345263452340000240005230002004003452000520000640002643500035000430030060025365"
    "2350000230005200200600635000320005650006004564000600560060035263452300020050040034520005004006400400"
    "2643500030043000640006530005300046452001005200200425000250010061250005200012500500520004234524600600"
    "6006005260060060046006004610006120001200023256400400600650050065004006120050012400040054324526345240"
    "0040052300004500034500500400645000400234600600600600523652350000230005200061000630002365000600600451"
    "6006006005160060060014526400060060052600600600435640006005600035600056000325236452000500450006400400"
    "6400400634200200034200006510010051001001526006006003560060065000432454600600400563003006004600600145"
    "0050043003003256340003400060061001001600360001254325640040060400560400600651000510010036254000540002"
    "5005006540040054004004326500400604006200240010063240040040032400400400165452002002540006004200240060"
    "0545240002002560006400500424006002600640005465300053400030065400054004004630034000640040014532564004"
    "0064004006500500650050032650040060060052354004006100100630030032460006006004352534260000400346000056"
    "0060026350003400060053500600300352540040060024000530001454243500035600060046006002635005003500061500"
    "5001500024405006500500440600650050025463500032000632002003200200465005006350050032005006514600200400"
    "1450065005004050051420020600400145002500500405004543425000250001600400326500060016000434050010035200"
    "2001600054326006001600013260060060032600004352002001600013250060060032500001445243500035600004600600"
    "2405004050052365004006040061500014004002650035005006500500254632000320050063240040020032040040046500"
    "5300300632500500500532000320001654200260060045002500500546020026006400045600600250056006005460500614"
    "0004004605006500500454342002500014000325600060016000434050010035200200160005432605006001600013240060"
    "0600324000014325005006003250060060043250000325000045341625430030043003004500500243050030500450050065"
    "4326006001640006450050040032600610001620006520010050043260060014004600600326006001600650050043250050"
    "0514004500500104005235001056006001030560060032001030600162356200062000560060056006002352002005400051"
    "0006532654004005006105001050016250002500065410004100100540040032640040061040010016240002006410600200"
    "4005325400400140050400125400400500541060010041002003240600104001240004300600142645263405004003400065"
    "0002340600400052365005006006002365000004523400040024300300052350000236000065410600100410010045100051"
    "0002652365400400540040064000650050023640040060060052354004005004002340004006516006001600051001004516"
    "4546230002300026300060024600300400236500500560060065005004425300050025300050023500500500463426546005"
    "0040054000654100100400540040052650050065100100500263000610005461542000200453600610500100360010600530"
    "1060030100140045301040030053003001650200500653600106500036001060051030500300416400400645300053000450"
    "0500162000636006500023005003425600400540040052600501002600600451400465000650001400460060051502005610"
    "0060016006300063256530030050300630600300565100100501006106001005165260002600050200654103060020041060"
    "0200541030004200016260002006436006002600042300003526500056001002600106005156002005460060046006001600"
    "4600600416246006004004200230006432650006500054600600032650006500056100004324004005400032500500510600"
    "0162630030060023600600063265600050065005005610400104006003256006005600051600600600651263540040054004"
    "0035400400540004600600435265005006501005002660006100051650200500650050061200600100325600600560060056"
    "1000600132640040064004006400400324650050060046500060046150050050061000513254004005104004005420020040"
    "0325456006005004600054501000410004515020056002600012006005105001003124300300042560005002600500124500"
    "0400415003500500305003416245005004002403004006453200400300325005005106006004320054000325005005100016"
    "2365005006500065000235004005006326540005006540005005614004001040064004003254004005400400514004600600"
    "4010014246540005400065260006005200064500500405002656234000023000640040052430030040040200616006001500"
    "5004645140043003600040051620003260060060030100454103001030030035102000512004001006356124000400120040"
    "0640040051264000600460060014004003514200200460020040051420004001400036512345620020062002005625030002"
    "5000626000230004560060056300060046500500650050032456506005006600200565260002005200200662002002400045"
    "6105001006100100561050010061001004516250002500065400240040054002001623000200642000400561250002500500"
    "1250002500061230002300012002300013246500500656006005200200416006006100100426500060062500025000324656"
    "0005006560060053004004651000500651000500456120040010400610010061520005300300510300300512435250002600"
    "0560060035265005030060026300340006005603006004510060056006004523560060015600600540040016003500540040"
    "0236200200160046006001600360040032565200200524000240006240002400051600560060016006005123560060050060"
    "0265005005600600123600006230002300013245600600562002400062002400041050016006050042500500265005006004"
    "2356006005160040061004005160036004003010032654004005402004020051600600601001532600060060300356006005"
    "6006001542652365005006006500023640006006005235400400500350002340001006156006005600015005002652360060"
    "0600362002006005235001003600032400600061560060065005001500500426562300023000630030052340000230006610"
    "0100150006265300050016006002154004003540040001600300546513265005005600600652000500326540040050054004"
    "0054600040031263400030006240002400012400046000153254004005100052004003240004003525400400500246000400"
    "5450004006352650010500600263003006001520040054004003512350000235004004002340040040015400400540040046"
    "3562400012002006200200154600060054006003512300032400040012003001540005400036632500500500325000500325"
    "0050045000614004001400400434516243003004002403004006432500500510400104005230105001030500320010300435"
    "0051040010035200200510500106001264004006400400463200500320050063200510003200510005162354004005400051"
    "0002356006005400600540040065234500500140054004001400340054004003240600104001240004300200532460060041"
    "0010014200260004506005060032406004100100140200460060016235004004002340600400400632540040054004005410"
    "0100400324500500450050054100106004010014526452403000240005235000023000452400024000523500002300064510"
    "0051000410010024650050065200052000460061000526523540040040040023400040052354004004004002340004006150"
    "0500154000500265240040040054200230004020061400400140040045451642002300040063425005005200200451040500"
    "1040051056000106003450050045100051000164020040063420020045005003400400165235005000230005235005000230"
    "0056352600500260010051500560060010600352600020051050010063250050051000326000106004516006403004006006"
    "3510005100100150035200050056513254004005100054200040032545000400545000400541500500100410003124000425"
    "0050020012450000410300300153254004005100052400040032400400400532450050054004005410004003246006004004"
    "6006006351400400400154004005400035410012000401001540040054004003156423525000260005600600510002352653"
    "0030040500600263400040060056300400604005610010060400423562002400062002005604006006500500235642002500"
    "0425000256003600006420023000420026300300056400403006400400654004005401004006423560040056000160060023"
    "6524000402005402004020065005400400635005004050042365005400065004006100100236450052300023000452000526"
    "0006240002400064050045005006403500041005006545235600600156006005400400160035005400400236400400160040"
    "0160036004003256254004005004050064020040230005160400450056006001600604005123450050040040045200200260"
    "5005001263003400040062300040200423560040051600600140040051600304001030032654020040230005402004023000"
    "5610010040106003562002400400406004510010056006005452365004050016500500450060016040036050054004002364"
    "0040061040014004001600430600600235640520020045005260002600064023000460062400024000516405004500500640"
    "5004500500640103004100160030056410032500010014020034050040064100301001400403004236540005400400615005"
    "0015400054004005410300600410600600326450052300023040004560005640024000640040200645005100100451000510"
    "0100645005230003200045100100523000320001542652354004005005002340003005235600400600600236040060060061"
    "5005001560060056000265234004004004320003200054326006000360200043600036000615600400540040015600600560"
    "0600426523400002300052360006006200200610016006002645300051000456006005600600614004001640040064004005"
    "4615325400400500540003240004003525400400500240040054500040015325600600540004500500326040040040035254"
    "0040045000246006004005450004003654250002103000420020054260010026000426000260001654004005400400654004"
    "0054004004635124000400120030015400054000351260004600600610010400154004005400400364520003500500456006"
    "0056006001640040064004004354162400024000465003006350050030016263003006002305000632650050065005005600"
    "6003254000500540004164004004600650050016250050025000653600032000532000300541246006500064004006450035"
    "0050043003050016256004001600600254000100635600400540040035400400510040041460060046006500500165200200"
    "5200200653003005300300365132465000656006005004610006100100462002006250002500034265005006500500265600"
    "6005400400650050046510005006530030053003003412560060050056006001256300300635000300650050056260002400"
    "0625000250004152600026000560060012560060056006005630030065005005341235005005005260060026006001236500"
    "5400400605006002654004005403004005600600412560060050056006001256006006003560200600560060041253003005"
    "0035260002500500560050031253600600365005006005060056240002400062500024050050015260002560060060056300"
    "3006500503001546256006006500100252001001006265005006100100251400300140001500300465260002600052002006"
    "2560060015005002516000150001500500546356006005100100353003001500500636500350050015003003354000540001"
    "4004004635600600500350500500635600600510010035300300150050043451640040046300300630030041600500160056"
    "0060051623040002340040040063240500400540003240500405004500500162500025005006534000300534004004030045"
    "1426006002600600463003006305003050014500560060045006500500512654000450050061001400400635400054004003"
    "4500500540040016520020052002006530030053040030035641235400050050032540040054004005140040040031236540"
    "0400540040065005006500500265403004004500530030054060040600125406004060065005004560060056030060041236"
    "5004006500400604003265005400400650054000654004005400400312643500035200200500435000356200200602005006"
    "4050040500642500500253400400300500425005002564004006400400560060012645005004500536000300640040500645"
    "0053200030045100053200032000641253003005003524000250050054005003125340600600340605004060056006005624"
    "0002403004004260050026500500506001524060060024500500400546006004500650050041253600600360060056006003"
    "5240600600240600406005604004060031256403200043003602000640350004300356006005005640040064004005640230"
    "0042002640040060064200250300500425000256006005001526400403006400400264050040500640040056403004032000"
    "6405004500503001546252001001002540600400160060062450015005001500400245600600650050016400400640040046"
    "5200200524004002400400652400104002400140040025460060046006001560060056006005463530030015005003540040"
    "0150050036450035000456006006350005001640040064004004365050054004006500510010036540040300540300460060"
    "0615005005100100345412634005400034004006542000040026543060030040045300050065465000600400450050026360"
    "0510003500510001620006530005300024640040063600600301004160064000160060031265364004004003400400534004"
    "0040300652400400200540040065246006004002400400542002600042002600012654300040054004006540040054004006"
    "5420020042000542002004004514265436005003004004350003006540004500026350050035000623000300435642560001"
    "0500200420020064004005642350054000540002004230002004600600362500500250050065320000530001424600600600"
    "2600600436400400400360060012546300300600460060065400400540040034562002006005600600456006005100600344"
    "5126300300640002645005004004650006002640040016004600600123650050056006006500500265300300530030056500"
    "5006003264550005350050032000546006400500460064004001645005004500520020056405004600600640040025645001"
    "0300460061000640100460060016450050054004004560060065005004145246300063000640002430060060052630030060"
    "0260060045346205002006200046520005006500034060040053620020063500500320003600600125463003006030046006"
    "0064500500450050034562002006005620020060045600600510010034245600600563003006030054160040016006004100"
    "6003265406004060054030040500516200400640040061400400140040056240010400240014004006240014004002405001"
    "4004004514240002600600434000360004320010012600036000152460060064004002460060064004003546006004600600"
    "5406004060034425600600516004001002563003006300300516006001600600325640360060046006400400640560060045"
    "0056006005164004020064004001640040200460060500152640040064004002460060500640040056403004200200460500"
    "6500500445124000340001200300152600600250060053200035000154260060026006002460060046006003546006004600"
    "6005460004010045425416325462456325000032000364000053600030054600002453400030053000400625365000036000"
    "5002535000300046243500030004230002006236000023000541654000065410600004500500160065005004104001005426"
    "5432600060030040045005005641000002635000350001004240002002345246500056000400426000260005256006000230"
    "0054460030035001004400054104001004003265465421654000500365420004005400064565005004005500054500040016"
    "5000365005006451065000100510005410004002356006005160065000106001053061000306004216003460060046006001"
    "0430600306002103600600103060045234500014004560005001034004500500234004100010430005210350050010530030"
    "0210300103005621650050053600400360040010530400430002150053003001053004006216003640004001030400230400"
    "1040044652400400052400006253000500250006253060005100023050050054453620006104000360016006005360016006"
    "0026006005261053000100106500026300060044265000560002600500236006006006541564260056000040060065436500"
    "0156400006453010500300530005430004003010565000600430410600106003010600453010450050030410005301050030"
    "1001260050056305104001040030105006301040030100414004654000500650001065005005414500500456301000304005"
    "3060030012005306003060044105001050010500541626543264532500003005300054300040054600005460000325630006"
    "0000434260002600003260000453245005000034200003525000050054654000060040024356240000400500356000500540"
    "0065421654623650005400054000230006230002300046230002300063000453200023000523000036456254600040045600"
    "0500250050062400400200562500500200260060045260060020052000654645160036006410500050010306001500530560"
    "0030015004305105000530006150053040030051030010046410530001030041050006103000541600340045600001030500"
    "4410300100103001654650000050065346540000041654000064530160064500050030106003051050003045103000010653"
    "0100300530003400410643000400106003500541030456000010305004104001002365625001050020026006005250010001"
    "6562000600520006541600600060051054000400160036500065104600010600510500024634560005004156000650001500"
    "6001430003420004500063620001600600301004160064305003004300300106300300524364000164000456103000600560"
    "0600360016005600600414600036004561000600560060010305600600423460001400460001030460002360010600103006"
    "1256352400024000032500003624000200050025635400400450003540005400400364004006400400516003600460001064"
    "0001235650006005000253600150060036006005103040010300641243650050003600004263500500350050054000236005"
    "6000500123650000023650006500050041423000230004235005005002300012300023600500500162356254360000430004"
    "0025400340000623400002340000546000600560002352534000340000234000051030010053000362565426500010020042"
    "6000054230000240040062430004002340040040051640004560060050010460002556400400264000400324004004005120"
    "0450001040065124356000030040042563003006005002300012340000234004000512354004004000234500045000400324"
    "0040014000436245640040005610000410540001050024540005106000410540001050012465400050065000600465400054"
    "0006500500362561230002300030060010530002531001000105300012653000500600653000350050015425645600004006"
    "0016540000564560000400026500016006004200200543564564103000100200230010043040030064000154654162000650"
    "0010005100062000600543654654600000600400540006514654600000600436546000050065416500036540000615400045"
    "3600610450001003060053010500010453010000103010653010000104306104001003010600150054301045000301004304"
    "0003600160065301040030600530100010430106450004003061000154000543014004560060056000301056000430104003"
    "0036500500165000653010460003060053010400300436001600645000400360061001003652000520001560005360064100"
    "0400306400043460001400453000500360010560002356245162500020065005006200300560004105300002451250003500"
    "0320010050041053000062465003003004100024350050004100051426530005006002600046510230000530006001426000"
    "2004600012564000051040005346000410530000430100600424356400400600541001000356200200600516000014200200"
    "4530005300023562400024000600154000540001200540004253562400024000624000200154000540003625000530001400"
    "0512500035005001200300325450050040051200400100512400040012000454123456245340003005320003004500024500"
    "5004002463000630004005265325000032000530006002630030005464350003004300036500060044600600600542600160"
    "0460060026001060042002002543645241030010530001043005002400400525103001030010530002103001004524001040"
    "0200525000200146524500004005200065250002005005465140034600046000410300103004105001050065120030010300"
    "1050064410500300300440003652541000400105400400230400104005254000105002001652540000200520005635400040"
    "0540006300300436424000250004500046105001006100100362500500250006150030010054154620002600600640003546"
    "4500006500046006005461500530410600043003001045000160065300300046104001006100012560060056000356200060"
    "0516006400064000414600600436005003050016003600500235126453000500450050064000645250002005004520005006"
    "2430004100024300040015425600600600200426000200546510005006004600012560005400035460004005410530000410"
    "0042345640040040056200060045140040010051001001420020045300053000235624000240006001540005400012003500"
    "5003425562400024000620020065004500051200540040010400254500500400510010045251400400100120030021400400"
    "1005120040020100454243003500010400236500500500100424030002350001004523600100100235000100352600100260"
    "5001005120002400100454234050040100104002356000100103004234004001003250010020035426050010024001004250"
    "0100250010045230010020052010020100451425432546352463542632456324500000320006005325000005400054000324"
    "5320000000650002326532000000002463240000320003260000054650000032543245000003200043400005005002365324"
    "0000360005320000600600465416000000600242364500040000362000005465432000005006000325423456006005004004"
    "0023560000042340000300540005400023652346000003600053200006500500650050042364500040006003620020005465"
    "4162000600100051000650010046000541654236000000520003654260000050065400001600360001400400325364200040"
    "0600364000056000156000530004324530005000032500005426534560000415005000054103003000516400043600650003"
    "0010023600100103004200200235425000042000514004000512400040030043542541623546254362453624500002006003"
    "6000532500000540002453200000065400003265320000000436240002000326000054650000025432450000032000432000"
    "3005002635240002005003520000600426435000040002600054564356000500040060050040054654100005000023542453"
    "6000300350005002356000004240002005454000005450000623546542645123645000500650006002364500050064500006"
    "4000326000100352500020050045123500002350000120023000512002300030016540000456301040006005600026532400"
    "0030053003001004264350003004300300104002360000542145600600500645230000500400105002350000424300300023"
    "0006254650000600500253003000464250002004250000620005415462456324000006005005460000250006200046200060"
    "0546345624004000600500451640006400005003500500630030046300300600156000560030041400460001005415642650"
    "0050004006005346542600000500600464150053060001001050010600340046000150035005004103000325442654000056"
    "0002650005002650005004426000200260005415005460000100400541254300040050054216003001030026000246000400"
    "1230002530000410400031265324600000320005324000030065000652460000260002545000400500125600600560005620"
    "0100600341264500040006450020045000260010041245000046000120001542654600005005164000465000002010040054"
    "3546546100000500600600514654600000600436546500000500654160064530106000030100100104600051043000100360"
    "0160060010430600300356000150053000430100300253264004004100014200040032600010015200054300004243500500"
    "3001002350000542154235465423645260000020056000650002300024300002543000054000260060046000545164540000"
    "4006435000040016000150050040054165420000500653400400053000160060040023500500510004230002003542546543"
    "2645600005005410600010015426000020054620000400320003420004005342500100041200500030400360050046300005"
    "4516425005000400436540000654100005003001043000105004002530005004200054154253465420000500045146000400"
    "0034000541650006500000230004200053425465430000305000400545410300000020045142530005400003452400000451"
    "0000100034000150030040015425641540003500004100005164000436005600000230010040053454362500540002005164"
    "0004600003200100400530004514524630000410300100010034543600540003000500415454000005345400004105000010"
    "0100150030030400215340000352000500150035005004230010020032543500004005400051400400100412453000300400"
    "3452000200400123500030032500001452300100200520004532000300350004541254325423654230000400400650006500"
    "0236500060060042360000360005461000600400514260002004360003001003253246000600400360005600015600053000"
    "4324500000325000054124600600600543060060002360010010300423000200534123546254320000430005002400026530"
    "0006004260002600054564000060005425600010500201000254356426001002004006420000516420000465400006006410"
    "0003652500000156000650004634000300360060054154600200053640004160065000106003041000160035005004104300"
    "0100235264000400260005140040010015200053003004125432542365000500600230004005410000541250003500010003"
    "2500500500430030054125400005430100001200040053412354265000500200400545600000542500105000025435460004"
    "0051460004600010063000460005415460000534004106000300105004002510300010500421542354200005410000514004"
    "3000023005004200035452430500041050002002004005415423005000035452000005410500001000154125000540001000"
    "5345340045000030041541000053453000041030000100012500500350050034200200410001253000520003520005100034"
    "2435005003001002350001001420020043000125342500001400400342000015400053000352430001400400240001540005"
    "3000142435000300450002350001004342500020045000323000100145230010020052000435200050035000454120030012"
    "0004100100145005004500350004541200300120030041001001452000500450035000"
  ),
  (
    "1452434526000600526006006020064004003526030060062002006500500464050040500615005001500500423460200620"
    "0200604006400400236250002500060061200012000254352600600620020065005003625005002500500650050043620020"
    "0600632000320006514500260060045005001420020040051425000250050045005001420020040044532456006005600600"
    "4600600145005004300300324604006030046006001400400532563003200063003006500500160200350003263500035000"
    "6001600300453256300300600650010016020030032630030060016000352560060016006002600600156200200600560001"
    "4245345260340006002604006005260300600260060046050060500342640040060026050060046006005352365004006006"
    "0026300400600650050032650045000604006300300456450050045005006401004100120005615200050015200200500612"
    "0020012002002543256040060056006006500500362500500250050065400050043620024000602006320400200320040015"
    "6425000250050042500600250065000642002400600424006002600640005465005006500500460400610040044532452360"
    "0060060340005236000600236000046500500650050014560005004350003500032464004500500630050046006001640040"
    "0430030053252360400600600362004006006500500152006003500032635000345000061001001602003001453256040060"
    "0605006050032604006006005325400400610006200200324006006003452536000340005002604006005254000600240005"
    "4300043000145424360003605006006400400236500500600612000120006424004002350005002440500350050044005002"
    "5463500032000632000320004635000350050063500500320500500651460060200400146006020040500154200206004500"
    "2500500540040500454342600600260060014004003260500600160030043450052000160040035206002060016005005432"
    "6006001600013260060060032600004352060020600160050013250060060032500600014542436500500600365005006006"
    "4010041001200023265005006050065002006120001200400246450050045005006530030053200032000464050045005006"
    "5100100514000160002546320003200200632040020032004004653003005320003200063250050050032500500500165420"
    "0240060045020025005060054620020026006400045600600250065005005460400610040046500500650050045434260500"
    "6002605006001640040043003003265005006100100160200300434520600600520600600164004500500640040035260060"
    "0602001650050060500541326006006003260060060013240060060032000413520600602006050032500500600123500600"
    "6500500325000043451624030040024030040064520020052300100230010045300300523001003200100162400024000643"
    "0032001060043003200105005162356006005600600500235200200500500652364004006400400160036006400023640006"
    "4004001600640040052340500140040010340040023400410010010430030016236400060060023400400062365005006500"
    "5001600650050032540040054004001540040054004001452645005200200450052002006400400264026000402500064004"
    "0052652364000060023600060052340004002340000615005001500500262635000500600254004004006100100456451000"
    "5120030012003004510300103005120030012003006410300160036000414003001500320005635126400400064004001260"
    "0064004005125000500120040035124000450050012400040051250005001200400631625000500650050015400050031540"
    "0400540040015005003615234652500020052500020065236500500500600263003000523540040050002340000456006005"
    "6300300600465005006510005002436500500650003652600060052300020065005004600610010053245652002005006600"
    "2006526540005400065005006240002400052540300400510002403004004561050010500610010056105600010500610600"
    "1004516235000023000625005002500061230002600012002005612350000235005005001235000023500500061230002300"
    "0123000230003426560005006510005002656200200640005240004006510010050046152000520005100100651200300320"
    "0051200300300152435260002600056006003526354004005003540040050060026340003400060056300300600451000512"
    "6000600600324560060056230002400062400040200410500160060042500026500500600542355600600640040051560060"
    "0560060016006005160035005001600360040032562540300400540002540300400540006240300400240300400512600056"
    "0060016006005123560060050060023560060056006005600600123600002360060060042356006005610010060051600300"
    "1030032654020040054023000402300051600600600153260000326000035260006005600600152465236006006002360000"
    "5235000300324000065236006006003620020005325001000324000064150060015600060041500500150050042626350005"
    "0060025300300500661001001006265005006100100215400400354000016003005463512600062500020012600060051250"
    "0050012006003512350000253000500234004001005120050012004006352630010300106002600600152000540003521500"
    "3500010300234004004001540005400046316250005006500500150050031520020052300030015005003663250005003200"
    "5003250050045000615003001400400344512640500450050064004004365005006500510010036502005200200651001005"
    "1050010012640040300604004360200640040063200105003200105005162354004005005002356006005400400500652340"
    "5001400400103400500234004100100104300300523450060014060045005001400340500450050023406001400400140034"
    "0040016234004004002340500400400362450050054004002450050045005006514004004001450050054004001654235256"
    "0060002600053400060051000235263540040050034050050064004002634000403006005630034000604005610010060300"
    "4235600600500150060023652400040200540200402006105001500500631000350050054235625000240006200200560400"
    "6006500500236542002350000420023600005245003650050050040024060040056400400640040065400400540040042365"
    "0054000650050061001002364500523000200450052600060064050045005006403004036000654235540200240040064004"
    "0051540040054006001400600512600035005001600360040032562450053000540040045002530005006240300400402300"
    "0516020065005400016006400400512365005004006002635005004050040600126300340006006230002400042356004005"
    "1400600140060051030010300326540230004023000540230004023000561001004060031245005006004500560060045100"
    "0560060054235650040500640040056150050015005006100140040051604003605005600400160043006002365450025300"
    "3005004023000545002650050065000460062400020056140500405001450050045005006401004100100563402500040100"
    "1400340500400641003001400340040043265005400400650051004006510010015200400540040032645005230003004500"
    "5620006400064500500450050064500520030014500500450050041452465005240002006520020052300023000640500450"
    "0500246400402006250002500064004010052652350004002340000523540040040040023400040061500500150050026254"
    "0040040025400400405006100140040045645103001030051200300120030045140043005001400403005123000350050012"
    "3000320006414003400400150035005004140054004001500350050056351250400045005001240004005125000500120040"
    "0351254004000450050012400042002005125000540040012400040063154004005400400154000500315400400540040015"
    "4004005400400154265235000023400005235600400600600234000600615005001560005002653240040060043200032000"
    "5342600060060043600036000615600056000156006006500500426253003005002534000400605006100160060062450050"
    "0160030400245600600650050016400064000546351250002500500240010051200500120040035125360003600002560040"
    "0400124000420020051240004001400400635425000210300042002001540040054004003524600600400426000200154004"
    "0054000436152003005240003001524000400540040061500500145000450003645003200045600600630050061400400140"
    "0400435416240002400064300360004300300162630030060023040006326500500650005600600325005005400400461400"
    "4050045005100061250050053600600360001250050053200034000154642002004200200625600600600254004001004640"
    "5004050065260002005200200546430030500430500305006356006005400400354004001500500464050045005006530030"
    "0530100304003651324650050065600600520004610006100100462002006250002500034265005006500500265640006005"
    "4004006500500465005006530030053003003412560060060056006001256300300635000300650050056260002400062500"
    "0250004152600026000560060012560060050600563000630030053412350050005260060026000123562004006006050060"
    "0265400400540300400560060041256000500516006006001256006006003560060056006004125300300500352600025000"
    "5600500312536000360500600506005264004006006250002400015260002500600536006003506005001546265005006002"
    "5200010062650050016006002154004005001600300465260002600052010020100625600600150050052100100215000100"
    "5463650050051001003530030015005003663500030035004006103001030046350600500350051001006356006005100100"
    "3530030015005003445164020043002004630030400632005003200500436500500650050016500500650053003005162340"
    "0400400234004004006324050050054004003245005004050054004001652002005320040024000653400034004005324000"
    "4003402004005641235400050050032540040054000514004004003123654004005400400650050065005002654030040054"
    "0300400564004006001254060060060500354060040600450056000412365005006500500650040032650054000650050065"
    "1000540040031263450052000400345005600600405006400406006425000253003005002450056006004500500126405004"
    "5005006400400645005300045005300064132500500520020035240002500500540050031253604006003650040060056006"
    "0056240002400062400024050050015240060024050060054030045003500041325600600560060056006040035260060026"
    "0400600560400650040031256403004036000640350004035000650400504005640230004200260006402500042002500015"
    "2640040060026400400640005640040064030040500414524604006500500640040100465005006500500526540040054004"
    "0061001400400652400400204005240040024004004564305003500500434005400035005100046500500650050056354004"
    "0015005003540040015400050065340010034001005340010034001001546252001001002540040016006006245005001600"
    "3040024560006001640006400400465201002010052400600250010065124000400124000400524001600600246000160060"
    "0546353003001500500354004001400400364500300450063000614004001400400463500510010035600500510010036540"
    "0400540040061500500510010034246500500653000530030041605005600600165005005600600326540600406005403200"
    "0403001652002005400400654004005400400126540040054004006500540040065400400540040041425600600605002560"
    "0600605004536006003600600356006005600012546006006400400654004005400400345600600560060045600056006003"
    "4142356006005600600650050400235600600560060065005020045264004006040026400400604002653003005300300560"
    "0600326450053500500320005460065005004600630030016450050054020040200564004060064004001256400403006400"
    "4030065400400540040056402004200200640300420020041425460030046006005600604002560300603005600600453460"
    "0200460060034600600460060053602006003602006001254603006004600600546006004600600345600600560060045600"
    "6005003424650050065005300300451600600160060051600600160060036254060040600512004001400400254030045005"
    "0051400400140040012564004006400400650400540040065400400540040500414526000260005260060026006004536006"
    "0036006005360003600600152640040064004002640040064004003546006004600600450600560060034462540040051001"
    "0400524001400400245003050014600600405002563010036006006350050035006500500156020062002500600650500560"
    "3006500500312654030043003500054300360004350050036500500600654004200200542002004206002600600654200260"
    "0042500025060050054260002640000425005002650050060015264004060064004200026405004500500640200460500500"
    "5640300420060064500500450200506004164520024000520023000452400400245005006040052300300230500605004536"
    "4004004600600364004500500604005360200600362002006050016542002004200230030054230030020024301003004603"
    "5001001600035460200600462002006200200456006005060043145234560060056006004500500420020023460060040040"
    "0253560200600500362002006005200200452453600104006030056300300360005410304001030041030010024630030400"
    "3600600410500105005235602006005604006005104001040023650050060400104005412345240002005200050041000513"
    "2400400420003425300010500200412305005005342500100041200534200041053040000004003100100314200042000124"
    "0004300012352000500500325400010500125000500423412005001001420020043000140030023140040012003001030034"
    "5235620020060015005001200350002362002001001030032545000400510400100524001002010014523000200520004532"
    "0003003500500435412345260400060200526000260004560005004250010020023456040046006005605006004516040045"
    "6006005600014004600051500560060010600415600053600456000560003046000510350051060001030600123526040002"
    "6040005300400250050023562500040064004005145000460004600051200430001043000412346400402006200200460004"
    "2002002346400400650050041450050045005001500600416005430030040010530001236250002400030020023650045000"
    "4150050060012600045000541234524560005000240005252000020054100001420004003124534500500400340005350003"
    "0054000542534600041600604001060043010030051043060400300104300025306003001053000424306003004105000260"
    "0054123542246000002004200054000100512346040004510003004100043254360010600300430001540005430600005123"
    "4600045000400432543000010540001253400000523400410004300003200300312400040024000325300010032500100250"
    "0031243000042600020024103000400123500003250010500253000500124340000043240010024000300123524000400500"
    "2500100312534000300500524500040024000215400035005001500350050014243250000325000041001002342000020043"
    "4123400002540005001230002500042350010010023500003123400002450000120030034512352600026000500200235600"
    "6005100053000123602000023604004003003255400400400510010052400100201001452300100200520004532000300350"
    "0500345424360010036001001400430030023605001600600103004245005001400400235005001500500452360300100106"
    "0023500500150050035260010026050010052010024001004514243000400230004342000400320004124004003400400125"
    "0003500014520020050045300300350003454123460400600460004200200234604006004540005004500500123650050010"
    "0200236500500450050060100412345005004500500450050032450050045005004500500235600600510010015005600600"
    "4532604001001200400325001500500125000500352400025001005200201004541243500030041000342500020041000123"
    "40001003240001001424500500450050025005004345005004003500100145200200500453003003500500"
  ),
)



def main():
    certify(43*50 < 227*10 and 43**3 < 108000, "rate comparison")
    lift_control()
    audit_small_range()
    branches = []
    for side, columns in enumerate(geometry_audit()):
        rows, incidence = audit_rows(side, columns)
        roots, flows = inspect_tree(side, columns, rows, incidence)
        branches.append((columns, roots, flows))
    print("Distinct positive integer log arguments", audit_xlog.cache_info().currsize)
    audit_xlog.cache_clear()
    count_audit(branches)
    small_audit()
    print("PASS all-left and all-right, n >= 3, base 43/10, K=105000 and refined K=14421")


if __name__ == "__main__":
    main()


