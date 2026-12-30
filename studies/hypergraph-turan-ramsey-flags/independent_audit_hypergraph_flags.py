#!/usr/bin/env python3
"""Independent exact audit. Read only certificate JSON, never any supplied program or report.
Run with a certificate directory as the sole optional argument. Output includes all
canonical targets and their slacks, to permit set comparison outside this program.
"""
from collections import Counter
from fractions import Fraction as R
from functools import cache
from hashlib import sha256
from itertools import combinations, permutations, product
import json
from math import comb, factorial, gcd, prod
from pathlib import Path
import sys


def check(condition, reason):
    if not condition:
        raise ValueError(reason)


def reject(token):
    raise ValueError(token)


def unique(pairs):
    d = dict(pairs)
    check(len(pairs) == len(d), "duplicate member")
    return d


def fields(d, names):
    check(type(d) is dict and set(d) == set(names.split()), names)


def integer(v):
    check(type(v) is int, "integer required")
    return v


def rational(s):
    check(type(s) is str and s.isascii(), "rational")
    x = R(s)
    check(str(x) == s, "noncanonical rational")
    return x


@cache
def positions(k, n):
    # Colexicographic order makes initial vertex segments low bits.
    return tuple(sorted(combinations(range(n), k), key=lambda e: e[::-1]))


@cache
def numbering(k, n):
    return {e: 1 << i for i, e in enumerate(positions(k, n))}


def mask(k, n, edges):
    check(type(edges) is list, "edge list")
    result = 0
    for e in edges:
        check(type(e) is list and all(type(x) is int for x in e), "edge")
        bit = numbering(k, n)[tuple(e)]
        check(not result & bit, "repeated edge")
        result |= bit
    return result


def graph(k, spec):
    fields(spec, "vertices edges")
    n = integer(spec["vertices"])
    check(0 <= n <= (7 if k == 2 else 6), "graph order")
    return n, mask(k, n, spec["edges"])


def embedding(k, n, vertices):
    # Bit in the large graph corresponding to each edge in the small one.
    ix = numbering(k, n)
    return tuple(ix[tuple(sorted(vertices[j] for j in e))] for e in positions(k, len(vertices)))


def expand(bits, word):
    return sum(b for j, b in enumerate(bits) if word >> j & 1)


def transforms(k, n, fixed):
    prefix = tuple(range(fixed))
    for p in permutations(range(fixed, n)):
        yield embedding(k, n, prefix + p)


def chunk_tables(bits):
    # Precompute all subsets of each seven-bit chunk of a permutation.
    chunks = []
    for start in range(0, len(bits), 7):
        images = [0]
        for bit in bits[start:start+7]:
            images += [x | bit for x in images]
        chunks.append(images)
    return (chunks + [[0]] * 3)[:3]


@cache
def universe(k, n):
    # First unseen word in increasing order is the minimum over its entire orbit.
    width = comb(n, k)
    check(width <= 21, "orbit budget")
    seen = bytearray(1 << width)
    maps = [chunk_tables(bits) for bits in transforms(k, n, 0)]
    out = {}
    for w in range(len(seen)):
        if seen[w]:
            continue
        a, b, c = w & 127, w >> 7 & 127, w >> 14
        images = {x[a] | y[b] | z[c] for x, y, z in maps}
        check(min(images) == w and factorial(n) % len(images) == 0, "orbit")
        for u in images:
            check(not seen[u], "orbit overlap")
            seen[u] = 1
        out[w] = tuple(sorted(images))
    check(all(seen) and sum(map(len, out.values())) == 1 << width, "orbit cover")
    return out


@cache
def exclusions(k, n, bans):
    return frozenset(expand(embedding(k, n, p), f)
                     for v, f in bans for p in permutations(range(n), v))


def permitted(w, exclude):
    return all(w & f != f for f in exclude)


@cache
def canonical_flags(k, m, t):
    # Work over all extensions before intersecting with the forbidden family.
    images = list(transforms(k, m, t))
    return tuple(min(expand(p, w) for p in images) for w in range(1 << comb(m, k)))


def pivots(Q, size):
    """Symmetric complete diagonal pivoting, fraction-free Schur updates.
    At step i, A/(prev*den) is the actual residual. Retain every zero.
    """
    fields(Q, "denominator upper")
    den = integer(Q["denominator"])
    rows = Q["upper"]
    check(den > 0 and type(rows) is list and len(rows) == size, "triangle")
    for i, row in enumerate(rows):
        check(type(row) is list and len(row) == size-i, "row length")
        for x in row:
            integer(x)
    check(gcd(den, *(x for row in rows for x in row)) == 1, "common divisor")
    mat = [[rows[min(i,j)][abs(i-j)] for j in range(size)] for i in range(size)]
    check(mat == list(map(list, zip(*mat))), "symmetry")
    A = [r[:] for r in mat]
    order = list(range(size))
    history = []
    prev = 1
    for i in range(size):
        tail = range(i, size)
        for j in tail:
            check(A[j][j] >= 0, "negative diagonal")
            if A[j][j] == 0:
                check(all(A[j][l] == A[l][j] == 0 for l in tail), "nonzero null row")
        p = max(tail, key=lambda j: A[j][j])
        order[p], order[i] = order[i], order[p]
        A[p], A[i] = A[i], A[p]
        for row in A:
            row[p], row[i] = row[i], row[p]
        d = A[i][i]
        history.append(R(d, prev*den))
        if d:
            for j in range(i+1, size):
                for l in range(i+1, j+1):
                    value, rem = divmod(d*A[j][l] - A[j][i]*A[i][l], prev)
                    check(rem == 0, "inexact division")
                    A[j][l] = A[l][j] = value
            prev = d
    record = dict(rank=sum(d > 0 for d in history), size=size, order=order,
                  pivots=list(map(str, history)))
    return mat, den, record


def build_blocks(k, n, bans, blocks):
    check(type(blocks) is list and blocks, "blocks")
    shapes, forms, proof = {}, [], []
    for index, b in enumerate(blocks):
        fields(b, "Q type flags flag_vertices")
        t, sigma = graph(k, b["type"])
        m = integer(b["flag_vertices"])
        check(t < m and 2*m-t <= n, "disjoint tails")
        check(permitted(sigma, exclusions(k, t, bans)), "forbidden type")
        limit = (1 << comb(t, k))-1
        canonical = canonical_flags(k, m, t)
        bad = exclusions(k, m, bans)
        complete = {w for w in set(canonical) if w & limit == sigma and permitted(w, bad)}
        check(type(b["flags"]) is list and complete, "empty flags")
        flags = [canonical[mask(k, m, es)] for es in b["flags"]]
        check(len(flags) == len(complete) and set(flags) == complete, "flag universe")
        table = shapes.setdefault((t,m), {})
        for j, w in enumerate(flags):
            check(w not in table, "duplicate typed flag")
            table[w] = (index, j)
        mat, den, item = pivots(b["Q"], len(flags))
        item.update(t=t, m=m, sigma=sigma)
        forms.append((mat, den))
        proof.append(item)
    samplers = []
    for (t,m), table in shapes.items():
        # First flag on [0,m), second on [0,t) union [m,2m-t).
        # Unmatched labelled types contribute zero, without conditioning.
        lookup = [table.get(w) for w in canonical_flags(k, m, t)]
        later = embedding(k, n, tuple(range(t))+tuple(range(m, 2*m-t)))
        projection = [0]*comb(n, k)
        for j, bit in enumerate(later):
            projection[bit.bit_length()-1] = 1 << j
        samplers.append((lookup, chunk_tables(projection)))
    return samplers, forms, proof


def correction(orbit, samplers, forms, digest):
    # Each labelled image has the same number of preimages in S_n.
    # Accordingly counts/len(orbit) are all ordered P entries, zeros implicit.
    total = R(0)
    for lookup, (lo,mid,hi) in samplers:
        take = len(lookup)-1
        counts = Counter()
        for w in orbit:
            left = lookup[w & take]
            if left is None:
                continue
            right = lookup[lo[w & 127] | mid[w >> 7 & 127] | hi[w >> 14]]
            block, a = left
            check(right is not None and right[0] == block, "inconsistent type")
            counts[block,a,right[1]] += 1
        sums = Counter()
        for (b,i,j), count in counts.items():
            check(counts[b,j,i] == count, "pair symmetry")
            sums[b] += count * forms[b][0][i][j]
        digest.update(str((orbit[0], len(orbit), sorted(counts.items()))).encode("ascii"))
        for b, num in sums.items():
            total += R(num, len(orbit)*forms[b][1])
    return total


def density(w, k, n, objectives):
    ans = R(0)
    for v, wanted, weight in objectives:
        hits = 0
        for s in combinations(range(n), v):
            induced = sum(1 << j for j, bit in enumerate(embedding(k, n, s)) if w & bit)
            hits += induced in wanted
        ans += weight*R(hits, comb(n,v))
    return ans


def problem(key):
    # Define mathematical questions independently, including non-induced bans.
    k = 2 if key.startswith("G") else 3
    def full(v):
        return v, (1 << comb(v,k))-1
    def cycle():
        return [[(i+j) % 5 for j in range(k)] for i in range(5)]
    def structure(v, es):
        return (v, mask(k, v, [sorted(e) for e in es]))
    minus = (4, 7)
    bans, terms = [], [full(k)]
    if key in ("G01","G04"):
        bans = [full(3)]
        if key == "G04":
            terms = [structure(5,cycle())]
    elif key == "G02":
        bans = [full(4)]
    elif key in ("G03","G05","G06"):
        v = 3 if key == "G03" else 4
        terms = [full(v), (v,0)]
    elif key == "H01":
        bans = [structure(5,[(0,1,2),(0,1,3),(2,3,4)])]
    elif key in ("H02","H03"):
        bans = [full(4)]
    elif key in ("H04","H05","H08"):
        bans = [minus]
        if key == "H08":
            bans.append(structure(5,[(0,1,i) for i in range(2,5)]+[(2,3,4)]))
    elif key in ("H06","H07"):
        bans = [structure(5,cycle()[:5 if key == "H06" else 4])]
    elif key in ("I01","I02"):
        terms = [minus]
        if key == "I02":
            bans = [full(4)]
    else:
        reject(key)
    return k, bans, terms, ("min" if len(terms) == 2 else "max")


def orbit_of(k, g):
    v, w = g
    return frozenset(expand(p,w) for p in transforms(k,v,0))


def core_edge(u,v):
    # Cartesian coordinates in M4 x K4 x ((K3 x K3) composed with K2).
    def coords(i):
        return i//18 % 4, i//72, i//6 % 3, i//2 % 3, i % 2
    a,b,c,d,e = coords(u)
    f,g,h,i,j = coords(v)
    last = ((c != h) ^ (d != i)) or (c == h and d == i and e != j)
    return ((a ^ f) == 1) ^ (b != g) ^ last


def ramsey_core(edges):
    n = 288
    check(edges == {e for e in combinations(range(n), 2) if core_edge(*e)}, "core")
    # Count cliques by increasing vertices. Blue permits repeated part indices.
    mono = 0
    for red in (True,False):
        neighbors = [0]*n
        for i,j in combinations(range(n),2):
            if ((i,j) in edges) == red:
                neighbors[i] |= 1 << j
        sizes = [0,n,0,0,0]
        for i,j in combinations(range(n),2):
            if neighbors[i] >> j & 1:
                sizes[2] += 1
                common = neighbors[i] & neighbors[j]
                sizes[3] += common.bit_count()
                while common:
                    bit = common & -common
                    common ^= bit
                    sizes[4] += (common & neighbors[bit.bit_length()-1]).bit_count()
        for s in range(1,5):
            onto = sum((-1)**(s-q)*comb(s,q)*q**4 for q in range(s+1))
            if not red or s == 4:
                mono += sizes[s]*onto
    return R(mono, n**4)


def witness(k, bans, objectives, spec):
    fields(spec, "claimed_density description kind parts pattern_edges recursive_parts weights")
    check(spec["kind"] == "weighted-pattern-blowup" and type(spec["description"]) is str, "construction")
    r = integer(spec["parts"])
    weights = list(map(rational,spec["weights"]))
    check(1 <= r <= 288 and len(weights) == r and min(weights) > 0 and sum(weights) == 1, "parts")
    rec = set(map(integer,spec["recursive_parts"]))
    check(rec <= set(range(r)) and len(rec) == len(spec["recursive_parts"]), "recursion")
    edges = {tuple(map(integer,e)) for e in spec["pattern_edges"]}
    check(len(edges) == len(spec["pattern_edges"]), "duplicate pattern")
    for e in edges:
        check(len(e) == k and 0 <= min(e) and max(e) < r and sorted(e) == list(e), "pattern")
        check(len(set(e)) != 1 or e[0] not in rec, "double rule")
    if r == 288:
        check(not bans and not rec and len(set(weights)) == 1 and k == 2 and
              {(v, s, a) for v,s,a in objectives} ==
              {(4, frozenset([w]), R(1)) for w in (0,63)}, "Ramsey")
        result = ramsey_core(edges)
    else:
        check(r <= 6, "small pattern")
        def image(x, e):
            return tuple(sorted(x[i] for i in e))
        for v, word in bans:
            required = [e for j,e in enumerate(positions(k,v)) if word >> j & 1]
            for x in product(range(r), repeat=v):
                if len(set(x)) == 1 and x[0] in rec:
                    continue  # finite-depth induction, empty leaves
                possible = True
                for e in required:
                    y = image(x,e)
                    if y not in edges and not (len(set(y)) == 1 and y[0] in rec):
                        possible = False
                        break
                check(not possible, "forbidden assignment")
        result = R(0)
        for v, wanted, weight in objectives:
            check(not rec or v == k, "recursion needs edge objective")
            mass = R(0)
            for x in product(range(r), repeat=v):
                if len(set(x)) == 1 and x[0] in rec:
                    continue
                w = sum(1 << j for j,e in enumerate(positions(k,v)) if image(x,e) in edges)
                if w in wanted:
                    mass += prod(weights[i] for i in x)
            back = sum(weights[i]**v for i in rec)
            check(back < 1, "noncontractive")
            result += weight * mass / (1-back)
    check(result == rational(spec["claimed_density"]), "construction value")
    return result


def certify(path):
    data = path.read_bytes()
    c = json.loads(data.decode("utf-8"), object_pairs_hook=unique,
                   parse_float=reject, parse_constant=reject)
    fields(c, "blocks bound claims construction forbidden id n notes novelty objective schema sense title uniformity")
    check(c["schema"] == "hypergraph-flag-cert/1" and c["id"] == path.stem, "identity")
    key = path.stem[:3]
    k, forbidden, terms, sense = problem(key)
    n = integer(c["n"])
    check(k == integer(c["uniformity"]) and n == int(path.stem.rsplit("_n",1)[1])
          and k <= n <= (7 if k == 2 else 6) and sense == c["sense"], "question")
    check(c["novelty"] == "N0" and all(type(c[s]) is str and c[s] for s in ("title","notes")), "metadata")
    bans = tuple(graph(k, g) for g in c["forbidden"])
    def signature(items):
        return sorted((v, min(orbit_of(k,(v,w)))) for v,w in items)
    check(signature(bans) == signature(forbidden), "forbidden set")
    requested = []
    for term in c["objective"]:
        fields(term, "graph weight")
        check(rational(term["weight"]) == 1, "weight")
        requested.append(graph(k,term["graph"]))
    check(signature(terms) == signature(requested), "objective")
    objectives = [(g[0],orbit_of(k,g),R(1)) for g in terms]
    check(all(v <= n for v,_ in bans+tuple(terms)), "too small model order")
    sampler, matrices, proof = build_blocks(k,n,bans,c["blocks"])
    boundary = rational(c["bound"])
    side = 1 if sense == "max" else -1
    excluded = exclusions(k,n,bans)
    rows, slack_values, labelled = [], [], 0
    digest = sha256()
    for w, orbit in universe(k,n).items():
        if not permitted(w,excluded):
            continue
        labelled += len(orbit)
        d = density(w,k,n,objectives)
        adjustment = correction(orbit,sampler,matrices,digest)
        slack = side*(boundary - d) - adjustment
        check(slack >= 0, (key,w,d,adjustment,slack))
        rows.append([w,len(orbit),str(d),str(adjustment),str(slack)])
        slack_values.append(slack)
    check(rows, "empty domain")
    claims = c["claims"]
    fields(claims,"models labelled_models min_slack tight_models psd_ranks slack_digest")
    rank = [f"{b['rank']}/{b['size']}" for b in proof]
    check(integer(claims["labelled_models"]) == labelled and
          integer(claims["models"]) == len(rows) and rank == claims["psd_ranks"] and
          integer(claims["tight_models"]) == slack_values.count(0) and
          rational(claims["min_slack"]) == min(slack_values), "proof statistics")
    value = witness(k,bans,objectives,c["construction"])
    gap = side*(boundary-value)
    check(gap >= 0, "inconsistent construction")
    # Strictness: for t <= 1 the type is certain. Every limiting extension
    # vector is a probability vector. Q positive definite gives a uniform gap
    # >= det(Q)/trace(Q)^(m-1) / m by eigenvalue bounds and Cauchy-Schwarz.
    gain = min(slack_values)
    for item, (mat, den) in zip(proof, matrices):
        size = item["size"]
        if item["t"] <= 1 and item["rank"] == size:
            tr = R(sum(mat[i][i] for i in range(size)),den)
            gain += prod(map(R,item["pivots"])) / (size*tr**(size-1))
    check(gap >= gain and (gap == 0 or gain > 0), "sharpness undecided")
    return dict(id=c["id"], n=n, uniformity=k, sha256=sha256(data).hexdigest(),
                bound=str(boundary), sense=sense, models=len(rows), labelled_models=labelled,
                min_slack=str(min(slack_values)), tight_models=slack_values.count(0),
                construction=str(value), gap=str(gap), sharp=gap == 0,
                strict_improvement_at_least=str(gain), novelty=c["novelty"], status="PASS",
                psd_ranks=rank, blocks=proof, pair_counts_sha256=digest.hexdigest(), targets=rows)


def main():
    base = (Path(sys.argv[1]) if len(sys.argv) > 1 else
            Path(__file__).resolve().parent/"certificates")
    files = sorted(base.glob("*.json"))
    check([p.stem[:3] for p in files] ==
          [f"{kind}{i:02d}" for kind, num in zip("GHI",(6,8,2)) for i in range(1,num+1)], "inventory")
    results = [certify(p) for p in files]
    print(json.dumps(dict(certificates=results,
                          columns=["colex_min","labelled","objective","Q_dot_P","slack"]),
                     sort_keys=True, separators=(",",":")))


if __name__ == "__main__":
    main()
