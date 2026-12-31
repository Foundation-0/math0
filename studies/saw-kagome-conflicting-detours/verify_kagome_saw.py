"""Reconstruct the honeycomb and Kagome spine transfer and check rational SAW bounds.

Python 3, standard library only. Every quantity is an int or a Fraction.
Reads only certificates/bounds.json, certificates/honeycomb.v and
certificates/kagome.v. With --check-sha256 it verifies SHA256SUMS instead.
"""
from fractions import Fraction
import hashlib
import json
import sys


ROOT = (__file__.rsplit("/", 1)[0] + "/" if "/" in __file__ else "") + "certificates/"
NAMES = ("honeycomb", "kagome")
SHORT = {
    "honeycomb": (1, 3, 6, 12, 24, 48, 90, 174, 336, 648, 1218, 2328, 4416),
    "kagome": (1, 4, 12, 32, 88, 240, 652, 1744, 4616, 12208),
}
# Known-answer regression values for the reconstructed transfer. The
# unweighted row is the brute-force honeycomb walk count; the weighted row is
# the contact-weighted path sum. Both are re-derived at run time from the
# geometric definition (geometric_sums) before being compared here.
PATH_DEPTH = 12
KNOWN_UNWEIGHTED = (1, 3, 6, 12, 24, 48, 90, 174, 336, 648, 1218, 2328, 4416)
KNOWN_WEIGHTED = (
    1,
    30000000000000,
    600000000000000000000000000,
    12000000000000000000000000000000000000000,
    240000000000000000000000000000000000000000000000000000,
    4424472436931340000000000000000000000000000000000000000000000000000,
    82489448738626800000000000000000000000000000000000000000000000000000000000000000,
    1552236218465670000000000000000000000000000000000000000000000000000000000000000000000000000000,
    29093669243176080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    538177999249771201162989516300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    10011658514067723620933811293400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    184834938778498776558234967824000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    3418015408818022107500866187897461362910842000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
)
MIN_SLACK = {"honeycomb": 237270335000, "kagome": 11105900350000000000000}
BASE = 128
HEX = (1, BASE, BASE-1, -1, -BASE, 1-BASE)


def require(ok, why):
    if not ok:
        raise ValueError(why)


def unique(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate key")
    return obj


def bad_number(token):
    raise ValueError("noninteger input")


def spec():
    with open(ROOT + "bounds.json", encoding="ascii") as f:
        data = json.load(f, parse_float=bad_number, parse_constant=bad_number,
                         object_pairs_hook=unique)
    validate(data)
    return data


def validate(data):
    require(type(data) is dict and set(data) == set(NAMES), "lattice list")
    for name, row in data.items():
        fields = {"p", "q", "k", "states", "edges"}
        if name == "honeycomb":
            fields.update(("above", "below", "den"))
        if name == "kagome":
            fields.update(("b", "B", "r", "P", "Q"))
        require(type(row) is dict and set(row) == fields, "parameter list")
        require(all(type(x) is int and x > 0 for x in row.values()), "positive integers")
        require(2 <= row["k"] <= 32, "packing radius")
    h, t = data["honeycomb"], data["kagome"]
    require(all(h[f] == t[f] for f in ("states", "edges", "k")), "shared spine")
    require(1 < t["r"] <= 128 and t["b"] < t["B"], "moment parameters")
    above_h(h["p"], h["q"])
    above_h(h["above"], h["den"])
    below_h(h["below"], h["den"])
    contact_test(t)
    moment_test(h, t)
    p, q = t["p"], t["q"]
    # The Kagome claim against the transfer bound g(h): p/q lies below the
    # rational 25674465/10^7, which itself lies below g(h) by the bracket.
    require(p*p*h["den"] < h["below"]*q*(p+q), "g(h) comparison")
    a, b = 25674465, 10**7
    require(p*b < a*q, "g(h) gap")
    require(a*a*h["den"] < h["below"]*b*(a+b), "g(h) bracket")


def above_h(p, q):
    u = p*p - 2*q*q
    require(p > 0 and q > 0 and u > 0 and u*u > 2*q**4, "honeycomb upper")


def below_h(p, q):
    u = p*p - 2*q*q
    require(p > 0 and q > 0 and u > 0 and u*u < 2*q**4, "honeycomb lower")


def contact_test(t):
    p, q, r = t["p"], t["q"], t["r"]
    require(t["B"] * (p*(p+2*q))**r <= t["b"] * (p+q)**(2*r), "contact penalty")


def contact_weight_test(t, factor):
    # Each contact weight is checked against its exact definition at the
    # point of use: factor[c]/B must dominate a^(r*c) with
    # a = p*(p+2*q)/(p+q)^2, for c = 0, 1, 2.
    p, q, r, B = t["p"], t["q"], t["r"], t["B"]
    for c in (0, 1, 2):
        require(factor[c] * (p+q)**(2*r*c) >= B * (p*(p+2*q))**(r*c),
                "contact weight definition")


def moment_test(h, t):
    p, q, r = t["p"], t["q"], t["r"]
    left = (q*(p+q))**r * h["above"]**(r-1) * t["P"]
    right = p**(2*r) * h["den"]**(r-1) * t["Q"]
    require(left < right, "moment convergence")


def read_bytes(name, suffix):
    with open(ROOT + name + suffix, "rb") as f:
        return f.read()


def vector(name, row):
    raw = read_bytes(name, ".v")
    require(len(raw) == 6*row["states"], "weight count")
    v = [int.from_bytes(raw[i:i+6], "little") for i in range(0, len(raw), 6)]
    require(min(v) > 0, "nonpositive weight")
    return v


def geometry():
    # Directions are packed coordinates. Group elements permute direction indices.
    steps = HEX
    d = len(steps)
    group = [tuple((s*i+j) % d for i in range(d))
             for j in range(d) for s in (1, -1)]
    require(d == 6, "degree")
    require(len(set(steps)) == d and all(-x in steps for x in steps), "directions")
    require(len(group) == len(set(group)) == 12, "group order")
    alphabet = bytes(range(d))
    tables = [[] for _ in steps]
    for g in group:
        require(sorted(g) == list(range(d)), "permutation")
        tables[g.index(0)].append(bytes.maketrans(alphabet, bytes(g)))
    require(all(len(t)*d == 12 for t in tables), "stabilizer size")
    return steps, tables


def canonical(word, tables):
    # An isometry sending the first symbol to zero always exists.
    maps = tables[word[0]]
    if len(maps) == 2:
        return min(word.translate(maps[0]), word.translate(maps[1]))
    return min(word.translate(m) for m in maps)


def honey_neighbors(x):
    y, a = divmod(x+BASE//2, BASE)
    colour = (a-BASE//2-y) % 3
    require(colour != 2, "deleted honeycomb vertex")
    return tuple(x+s for s in HEX[colour::2])


def kagome_neighbors(edge):
    for a in edge:
        for b in honey_neighbors(a):
            if b not in edge:
                yield (min(a, b), max(a, b))


def short_test(name):
    # Direct physical walks. The Kagome site is an unoriented honeycomb edge.
    if name == "kagome":
        start, adjacent = (0, 1), kagome_neighbors
    else:
        start, adjacent = 0, honey_neighbors
    counts = [0]*len(SHORT[name])
    seen = {start}

    def visit(x, i):
        counts[i] += 1
        if i+1 < len(counts):
            for y in adjacent(x):
                if y not in seen:
                    seen.add(y)
                    visit(y, i+1)
                    seen.remove(y)
    visit(start, 0)
    require(tuple(counts) == SHORT[name], "short SAW counts")


def lift_test():
    # A second short Kagome count using runs at distinct honeycomb vertices.
    counts = [1] + [0]*(len(SHORT["kagome"])-1)
    start = (0, 1)

    def extend(spine, edges):
        at = spine[-1]
        for adj in honey_neighbors(at):
            out = (min(at, adj), max(at, adj))
            if out in edges:
                continue
            choices = [edges + (out,)]
            for other in honey_neighbors(at):
                third = (min(at, other), max(at, other))
                if third != out and third not in edges:
                    choices.append(edges + (third, out))
            for path in choices:
                n = len(path)-1
                if n < len(counts):
                    counts[n] += 1
                    if n+1 < len(counts) and adj not in spine:
                        extend(spine + (adj,), path)
    for a in start:
        extend((a,), (start,))
    require(tuple(counts) == SHORT["kagome"], "Kagome lift")


def honey_distances(k):
    dist, queue = {0: 0}, [0]
    for x in queue:
        if dist[x] < k+1:
            for y in honey_neighbors(x):
                if y not in dist:
                    dist[y] = dist[x]+1
                    queue.append(y)
    return dist


def spine_child(word, pos, d, back, k, dist, tables):
    # Keep the longest recent path whose length plus the distance back to its
    # oldest vertex is at most k, then recentre at the new tip.
    m = len(word)
    while m+1+dist[d-pos[m]] > k:
        m -= 1
    child = canonical(back + word[:m], tables)
    require(len(child) < k, "memory capacity")
    return child


def row_slack(p, q, weight, total):
    require(weight > 0, "nonpositive row weight")
    slack = p*weight - q*total
    require(slack > 0, "Collatz-Wielandt")
    return slack


def path_sums(transitions, factor, weighted, count):
    cur = [0]*count
    cur[0] = 1
    out = [1]
    for _ in range(PATH_DEPTH):
        nxt = [0]*count
        for s in range(count):
            c = cur[s]
            if c:
                for j, contacts in transitions[s]:
                    if weighted:
                        nxt[j] += c*factor[contacts]
                    else:
                        nxt[j] += c
        cur = nxt
        out.append(sum(cur))
    return out


def geometric_sums(factor, depth):
    # Ground truth, straight from the definition: enumerate every honeycomb
    # walk from the origin and weight each step by factor[c], where c counts
    # the already visited neighbours of the new tip other than the old tip.
    counts = [0]*(depth+1)
    weighted = [0]*(depth+1)
    seen = {0}

    def visit(x, n, w):
        counts[n] += 1
        weighted[n] += w
        if n == depth:
            return
        for y in honey_neighbors(x):
            if y in seen:
                continue
            c = 0
            for z in honey_neighbors(y):
                if z != x and z in seen:
                    c += 1
            seen.add(y)
            visit(y, n+1, w*factor[c])
            seen.remove(y)
    visit(0, 0, 1)
    return counts, weighted


def path_sum_test(transitions, factor, count):
    unweighted = path_sums(transitions, factor, False, count)
    weighted = path_sums(transitions, factor, True, count)
    require(tuple(unweighted) == KNOWN_UNWEIGHTED, "path sum known answer")
    require(tuple(weighted) == KNOWN_WEIGHTED, "path sum known answer")
    counts, geo = geometric_sums(factor, PATH_DEPTH)
    require(tuple(counts) == KNOWN_UNWEIGHTED, "geometric count")
    require(tuple(geo) == tuple(weighted), "path sum cross-check")


def honey(h, t, v, w):
    steps, tables = geometry()
    short_test("honeycomb")
    short_test("kagome")
    lift_test()
    k = h["k"]
    dist = honey_distances(k)
    b, B = t["b"], t["B"]
    factor = (B, b, (b*b+B-1)//B)
    contact_weight_test(t, factor)
    states, ids = [b""], {b"": 0}
    edges = 0
    frequencies = [0, 0, 0]
    signatures = set()
    least = h["p"]*v[0]
    weighted = t["P"]*B*w[0]
    bn, bd, bi = 0, 1, 0
    cn, cd, ci = 0, 1, 0
    transitions = []
    moves = [(d, bytes([steps.index(-d)]), tuple(x for x in honey_neighbors(d) if x))
             for d in honey_neighbors(0)]
    for i, word in enumerate(states):
        pos = [0]
        for a in word:
            pos.append(pos[-1]+steps[a])
        total = tilted = 0
        targets = []
        row = []
        for d, back, others in moves:
            if d in pos:
                continue
            contacts = (others[0] in pos) + (others[1] in pos)
            frequencies[contacts] += 1
            child = spine_child(word, pos, d, back, k, dist, tables)
            j = ids.get(child)
            if j is None:
                j = len(states)
                require(j < len(v), "unlisted state")
                ids[child] = j
                states.append(child)
            total += v[j]
            tilted += factor[contacts]*w[j]
            targets.append(3*j+contacts)
            row.append((j, contacts))
            edges += 1
        signatures.add(tuple(sorted(targets)))
        least = min(least, row_slack(h["p"], h["q"], v[i], total))
        weighted = min(weighted, row_slack(t["P"]*B, t["Q"], w[i], tilted))
        if total*bd > bn*v[i]:
            bn, bd, bi = total, v[i], i
        if tilted*cd > cn*B*w[i]:
            cn, cd, ci = tilted, B*w[i], i
        transitions.append(row)
    require(len(states) == len(v), "graph size")
    require(edges == h["edges"], "spine size")
    path_sum_test(transitions, factor, len(states))
    require(least == MIN_SLACK["honeycomb"], "row sum regression")
    require(weighted == MIN_SLACK["kagome"], "row sum regression")
    return (len(signatures), frequencies, least, weighted,
            (bn, bd, bi), (cn, cd, ci))


def decimal(p, q, upper):
    scale = 10**12
    rounded = (p*scale + (q-1 if upper else 0))//q
    whole, tail = divmod(rounded, scale)
    return str(whole) + "." + str(tail).zfill(12)


def announce(name, row):
    p, q = row["p"], row["q"]
    print(name, "upper", Fraction(p, q), decimal(p, q, True),
          "k", row["k"], "states", row["states"], "moves", row["edges"])


def check_sha256():
    base = ROOT[:-len("certificates/")]
    with open(base + "SHA256SUMS", encoding="ascii") as f:
        lines = f.read().splitlines()
    count = 0
    for line in lines:
        if not line.strip():
            continue
        digest = line[:64]
        name = line[64:].strip()
        if name.startswith("*"):
            name = name[1:]
        if name.startswith("./"):
            name = name[2:]
        with open(base + name, "rb") as f:
            raw = f.read()
        require(hashlib.sha256(raw).hexdigest() == digest, "sha256 mismatch " + name)
        count += 1
    print("sha256 verified", count, "files against SHA256SUMS")


def main():
    if "--check-sha256" in sys.argv[1:]:
        check_sha256()
        return
    data = spec()
    h, t = data["honeycomb"], data["kagome"]
    v = vector("honeycomb", h)
    w = vector("kagome", t)
    distinct, freq, least, weighted, best, bestw = honey(h, t, v, w)
    announce("honeycomb", h)
    print("  joint row classes", distinct, "contacts 0/1/2", *freq)
    print("  minimum slack", least, "strict True")
    print("  tightest row ratio", Fraction(best[0], best[1]), "row", best[2],
          "<=", decimal(best[0], best[1], True))
    print("  exact bracket", Fraction(h["below"], h["den"]),
          "< sqrt(2+sqrt(2)) <", Fraction(h["above"], h["den"]))
    print("  path sums match known answers and the geometric enumeration",
          "through n =", PATH_DEPTH)
    announce("kagome", t)
    print("  moment", t["r"], "weighted upper", Fraction(t["P"], t["Q"]),
          "minimum slack", weighted, "strict True")
    print("  tightest weighted ratio", Fraction(bestw[0], bestw[1]), "row", bestw[2],
          "<=", decimal(bestw[0], bestw[1], True))
    print("  strictly below g(h), improvement above 0.00203482")
    print("  path sums match known answers and the geometric enumeration",
          "through n =", PATH_DEPTH)
    print("PASS")


if __name__ == "__main__":
    main()
