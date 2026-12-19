"""Oriented planar diagrams. Ports are counterclockwise from incoming under."""
from collections import Counter
from itertools import combinations
from math import comb


def require(condition, message):
    if not condition:
        raise ValueError(message)


def cycles(p):
    require(set(p) == set(p.values()), "not a permutation")
    seen = set()
    result = []
    for x in sorted(p):
        if x in seen:
            continue
        word = []
        while x not in seen:
            seen.add(x)
            word.append(x)
            x = p[x]
        result.append(tuple(word))
    return result


def braid(width, word):
    """Close an Artin braid. Return the PD and number of untouched circles."""
    require(type(width) is int and 1 <= width <= 16, "braid width")
    strands = list(range(width))
    last = [None] * width
    first = {}
    rows = []
    for i, g in enumerate(word):
        require(type(g) is int and 0 < abs(g) < width, "Artin generator")
        j = abs(g) - 1
        l, r = last[j:j + 2]
        a, b = 2*i + 1, 2*i + 2
        if g > 0:
            row = [1, r, l, a, b]
            ports = (2, 1)
        else:
            row = [-1, l, a, b, r]
            ports = (1, 4)
        for k, port in enumerate(ports, j):
            if last[k] is None:
                first[k] = i, port
        rows.append(row)
        last[j:j + 2] = [a, b]
        strands[j:j + 2] = strands[j:j + 2][::-1]
    for k, (i, port) in first.items():
        rows[i][port] = last[k]
    pd = tuple(map(tuple, rows))
    loose = width - len(first)
    require(len(cycles(dict(enumerate(strands)))) == len(inspect(pd, loose)['gauss']),
            "braid closure cycles")
    return pd, loose


def inspect(pd, loose=0):
    """Check edge incidence, rotation system and orientation. Recover Gauss words."""
    n = len(pd)
    require(type(loose) is int and 0 <= loose <= 16 and n + loose > 0, "empty link")
    incoming, outgoing, steps, visit = {}, {}, {}, {}
    for i, row in enumerate(pd):
        require(len(row) == 5 and all(type(a) is int for a in row), "signed PD tuple")
        s, *ports = row
        require(s in (-1, 1), "crossing sign")
        for j in (0, 2-s):
            x, y = ports[j], ports[j ^ 2]
            incoming[x] = 4*i + j
            outgoing[y] = 4*i + (j ^ 2)
            steps[x] = y
            visit[x] = (i+1) * (1 if j else -1)
    labels = set(range(1, 2*n+1))
    require(set(incoming) == set(outgoing) == labels, "edge incidence or orientation")
    mate = {}
    for x in incoming:
        a, b = incoming[x], outgoing[x]
        mate[a], mate[b] = b, a
    faces = cycles({a: (b & ~3) + ((b+1) % 4) for a, b in mate.items()})
    # Check each connected projection separately on its own sphere.
    remaining = set(range(n))
    blocks = 0
    reduced = True
    while remaining:
        stack = [min(remaining)]
        vertices = set()
        while stack:
            i = stack.pop()
            if i in vertices:
                continue
            vertices.add(i)
            stack.extend(mate[4*i+j]//4 for j in range(4))
        remaining -= vertices
        boundary = [f for f in faces if f[0]//4 in vertices]
        require(len(boundary) == len(vertices)+2, "positive genus rotation system")
        reduced &= all(len({a//4 for a in f}) == len(f) for f in boundary)
        blocks += 1
    components = cycles(steps)
    words = [tuple(visit[x] for x in c) for c in components] + [()] * loose
    require(sorted(visit.values()) == [k for k in range(-n, n+1) if k], "Gauss incidence")
    alt = all((x > 0) != (y > 0) for c in words for x, y in zip(c, c[1:] + c[:1]))
    owner = {x: i for i, c in enumerate(components) for x in c}
    linking = Counter()
    for s, u, v, _, _ in pd:
        linking[tuple(sorted((owner[u], owner[v])))] += s
    lk = [linking[p] for p in combinations(range(len(words)), 2)]
    require(not any(x % 2 for x in lk), "odd linking sum")
    return dict(gauss=words, blocks=blocks, faces=len(faces), reduced=int(reduced),
                alternating=int(alt), linking=[x//2 for x in lk], writhe=sum(r[0] for r in pd))


def clean(p):
    return {k: v for k, v in sorted(p.items()) if v}


def bracket(pd, loose=0):
    """Kauffman's cube of smoothings. Count circles by edge contractions."""
    n = len(pd)
    ans = Counter()
    for state in range(1 << n):
        roots = list(range(2*n+1))
        loops = loose
        for i, (_, a, b, c, d) in enumerate(pd):
            if state >> i & 1:
                b, d = d, b
            for x, y in ((a, d), (b, c)):
                while roots[x] != x:
                    x = roots[x]
                while roots[y] != y:
                    y = roots[y]
                if x == y:
                    loops += 1
                else:
                    roots[x] = y
        k = loops-1
        e = n - 2*state.bit_count() + 2*k
        for j in range(k+1):
            ans[e-4*j] += (-1)**k * comb(k, j)
    return clean(ans)


def skein(pd, loose=0):
    """Independent boundary-pairing recursion, working with an unnormalized trace."""
    def loop(poly):
        result = Counter()
        for k, v in poly.items():
            result[k-2] -= v
            result[k+2] -= v
        return clean(result)

    def resolve(rest, dangling):
        if not rest:
            require(not dangling, "open skein")
            return {0: 1}
        _, a, b, c, d = rest[-1]
        poly = Counter()
        for shift, joins in ((-1, ((a, b), (c, d))), (1, ((a, d), (b, c)))):
            ends = dangling.copy()
            circles = 0
            for x, y in joins:
                if x == y or ends.get(x) == y:
                    ends.pop(x, None)
                    ends.pop(y, None)
                    circles += 1
                else:
                    x, y = ends.pop(x, x), ends.pop(y, y)
                    ends[x], ends[y] = y, x
            q = resolve(rest[:-1], ends)
            for _ in range(circles):
                q = loop(q)
            for k, v in q.items():
                poly[k+shift] += v
        return clean(poly)

    trace = resolve(pd, {})
    for _ in range(loose):
        trace = loop(trace)
    # Divide once by -A^2 - A^-2.
    answer = {}
    while trace:
        k = max(trace)
        v = trace.pop(k)
        require(k > -4 * (len(pd)+loose+1), "nonintegral trace quotient")
        answer[k-2] = -v
        trace[k-4] = trace.get(k-4, 0) - v
        if not trace[k-4]:
            del trace[k-4]
    return clean(answer)


def jones(br, writhe):
    """Exponents in q=t^(1/2)=A^(-2)."""
    terms = {}
    for e, v in br.items():
        exponent, rem = divmod(3*writhe-e, 2)
        require(not rem, "Jones parity")
        terms[exponent] = (-1)**(writhe % 2)*v
    return clean(terms)


def orient(rows):
    """Accept signed rows, or infer unique signs from incoming-under four-tuples."""
    require(len(rows) <= 16 and all(len(r) in (4, 5) and all(type(x) is int for x in r)
                                    for r in rows), "PD entries")
    pd = [tuple(r) for r in rows]
    # On each arc between two underpasses, propagate the orientation from
    # either end. Components seen only over may need an explicit sign.
    while any(len(r) == 4 for r in pd):
        incoming, outgoing = set(), set()
        for row in pd:
            a, b, c, d = row[-4:]
            incoming.add(a)
            outgoing.add(c)
            if len(row) == 5:
                require(row[0] in (-1, 1), "crossing sign")
                incoming.add(row[3-row[0]])
                outgoing.add(row[3+row[0]])
        progress = False
        for i, row in enumerate(pd):
            if len(row) == 4:
                _, b, _, d = row
                positive = b in outgoing or d in incoming
                negative = b in incoming or d in outgoing
                require(not (positive and negative), "inconsistent PD")
                if positive or negative:
                    pd[i] = (1 if positive else -1, *row)
                    progress = True
        require(progress, "ambiguous overpass orientation, supply signed rows")
    return tuple(pd)
