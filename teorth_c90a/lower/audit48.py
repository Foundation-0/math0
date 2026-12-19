"""Replay the Zhao–Bi minimum 48 cover in Python 3.10+.

Pass the directory verifier/lean48 at 46a5ade. Only the integer data files
are read. No Lean code or external SAT solver is imported or executed.
"""
import gzip
import hashlib
import math
import sys
from collections import defaultdict
from pathlib import Path


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def prime(p):
    return p > 1 and all(p % t for t in range(2, math.isqrt(p)+1))


def graph(lines):
    root = int(next(lines))
    tree = []
    support = []
    # prefixes[i][p] contains precisely the digit words leading to an
    # arrow on axis p below i, in least significant digit order.
    prefixes = []
    for i, raw in enumerate(lines):
        p, arrow, *rest = map(int, raw.split())
        require(len(rest) % 2 == 0 and bool(rest) == (i >= 2), "edge list")
        require(p == 0 or (prime(p) and p < 491), "invalid prime")
        require(arrow in (0, 1) and (p or not arrow), "invalid arrow")
        bits, starts = 0, defaultdict(set)
        if p:
            bits |= 1 << p
        if arrow:
            starts[p].add(())
        edges = []
        for d, j in zip(rest[::2], rest[1::2]):
            require(0 < j < i and d >= 0, "bad reference")
            require(not edges or edges[-1][0] < d, "unordered digits")
            require(not p or d + arrow < p, "digit outside alphabet")
            require(not arrow or not (support[j] >> p & 1), "axis below arrow")
            bits |= support[j]
            edges.append((d, j))
            for q, words in prefixes[j].items():
                if p == q:
                    starts[q].update((d,) + w for w in words)
                else:
                    starts[q].update(words)
        support.append(bits)
        prefixes.append(starts)
        tree.append((p, arrow, edges))
    require(root == len(tree) - 1 and root > 1 and tree[root][0] == 0, "root")
    require(tree[:2] == [(0, 0, []), (0, 0, [])], "terminals")
    return tree, support, prefixes[root]


def smooth(n, base):
    # All valuations of n are smaller than bit_length(n).
    return pow(base, n.bit_length(), n) == 0


def small(tree, roots):
    """Rule out equality of distinct path moduli over all repeat counts."""
    buckets = defaultdict(list)
    stack = [(i, 1, 1, 1) for i in roots]
    while stack:
        i, m, rays, radical = stack.pop()
        if i == 1:
            group = buckets[radical]
            for n, other in group:
                g = math.gcd(m, n)
                if smooth(m // g, other) and smooth(n // g, rays):
                    raise ValueError("duplicate modulus in small tree")
            group.append((m, rays))
            continue
        p, a, edges = tree[i]
        require(p <= 83, "large factor in small tree")
        if p:
            m *= p
            if a:
                rays *= p
            if radical % p:
                radical *= p
        stack.extend((j, m, rays, radical) for _, j in edges)
    return sum(map(len, buckets.values()))


def outer(tree, support, order, start):
    """Decode exponents from left to right.

    Distinct frontier nodes at the same consumed depths must never
    produce the same residual node. Across different consumed depths,
    the exponent of the current prime already distinguishes paths.
    """
    frontier = {start}
    for p in order:
        require(prime(p), "bad axis")
        done = set()
        while frontier:
            following = []
            rays = set()
            for i in frontier:
                q, a, edges = tree[i]
                if q != p:
                    require(not (support[i] >> p & 1), "hidden factor")
                    done.add(i)
                else:
                    rays.add(a)
                    following.extend(j for _, j in edges)
            require(len(rays) <= 1, "mixed layers")
            frontier = set(following)
            require(len(frontier) == len(following), "duplicate continuation")
        frontier = done
    require(frontier == {1}, "unfinished table")


def separate(tree, support, orders):
    low, high = [], {}
    for _, i in tree[-1][2]:
        p, a, edges = tree[i]
        if p <= 83:
            low.append(i)
        else:
            require(a and len(edges) == p-1 and p not in high, "outer prime")
            require(support[i].bit_length() == p+1, "wrong largest prime")
            high[p] = i
    count = len(high)
    for row in orders:
        axis = list(map(int, row.split()))
        require(axis and axis[0] in high, "order mismatch")
        outer(tree, support, axis, high.pop(axis[0]))
    require(not high, "missing order")
    return count, small(tree, low)


def tail_keys(starts):
    require(prime(491), "closing prime")
    for p, group in sorted(starts.items()):
        words = sorted(group, key=lambda w: (len(w), w))
        for rank, word in enumerate(words):
            base = sum(d * p**j for j, d in enumerate(word)) - p**len(word)
            for d in range(491):
                exponent = len(word) + 491 * rank + d + 1
                require(exponent <= len(word) + 491 * len(words), "tail too deep")
                # CRT with the two prescribed residues. The inverse
                # is computed on small residues to avoid huge powers.
                step = pow(p, exponent, 491)
                k = (d-base) * pow(step, -1, 491) % 491
                require((base + step*k) % 491 == d, "CRT")
                yield p, exponent


def minimum_row(tree, least):
    """Follow a minimum path and reconstruct its CRT residue."""
    x, m, i = 0, 1, len(tree)-1
    while i != 1:
        p, _, edges = tree[i]
        d, i = min(edges, key=lambda pair: least[pair[1]])
        if p:
            power = 1
            while m % (power * p) == 0:
                power *= p
            x += m * (((d - x // power) * pow(m // power, -1, p)) % p)
            m *= p
    return x, m


def inventory(tree, starts):
    # A path contributes one class per independently chosen arrow depth.
    # Longest lengths are coordinatewise maxima, exactly the LCM profile.
    least = [0, 1]
    classes = [0, 1]
    paths = [0, 1]
    exps = [{}, {}]
    for p, a, edges in tree[2:]:
        n = len(starts.get(p, ())) * 491 if a else 1
        require(n > 0, "unreachable arrow")
        least.append((p or 1) * min(least[j] for _, j in edges))
        classes.append(n * sum(classes[j] for _, j in edges))
        paths.append(sum(paths[j] for _, j in edges))
        profile = {}
        for _, j in edges:
            for q, power in exps[j].items():
                if power > profile.get(q, 0):
                    profile[q] = power
        if p:
            profile[p] = profile.get(p, 0) + n
        exps.append(profile)
    keys = set()
    profile = exps[-1]
    for p, e in tail_keys(starts):
        require((p, e) not in keys, "duplicate tail modulus")
        keys.add((p, e))
        profile[p] = max(profile[p], e)
    profile[491] = 1
    lcm = math.prod(p**e for p, e in profile.items())
    residue, minimum = minimum_row(tree, least)
    require(minimum == least[-1], "minimum path")
    return (paths[-1], classes[-1] + len(keys), len(keys), residue, minimum,
            lcm.bit_length(), hashlib.sha256(lcm.to_bytes((lcm.bit_length()+7)//8, 'big')).hexdigest())


def formula(tree, support):
    """Produce the compact missed-point formula in the given LRAT order.

    On each prime axis write the digits as runs of p-1 terminated by
    exits in [0,p-2]. The cursor records completed runs and the number
    already consumed from the next run. Arrows jump directly to its exit.
    A missed input cannot stay on a matching arrow past the cutoff, since
    its tail class at the input's residue modulo 491 would then hit.
    """
    ids = {True: 1}
    rows = [(1,)]
    replacements = {}

    def fresh(key):
        ids[key] = len(ids)+1
        return ids[key]

    def expand(row):
        return tuple(w for v in row for w in replacements.get(v, (v,)))

    def visit(i, state):
        if i == 1:
            return -1
        live = tuple(sorted((q, pair) for q, pair in state.items() if support[i] >> q & 1))
        key = (i, live)
        if key in ids:
            return ids[key]
        g = fresh(key)
        p, arrow, edges = tree[i]
        implications = []

        def imply(*body):
            row = (-g, *body)
            implications.append(row)
            rows.append(row)

        if not p:
            for _, j in edges:
                imply(visit(j, state))
        else:
            k, u = state.get(p, (0, 0))
            if p > 2 and ('exit', p, k, 0) not in ids:
                rows.append(tuple(fresh(('exit', p, k, d)) for d in range(p-1)))
            guard = ()
            if not arrow:
                cut = ('more', p, k, u)
                if cut not in ids:
                    v = fresh(cut)
                    if u:
                        rows.append((-v, ids['more', p, k, u-1]))
                guard = (ids[cut],)
                if edges[-1][0] == p-1:
                    imply(-ids[cut], visit(edges[-1][1], {**state, p: (k, u+1)}))
            after = {**state, p: (k+1, 0)}
            for d, j in edges:
                if d != p-1:
                    target = visit(j, after)
                    match = () if p == 2 else (-ids['exit', p, k, d],)
                    imply(*guard, *match, *((target,) if target != -1 else ()))
        # Inline single-implication gates. Since the graph descends,
        # any replacement used here has already been determined.
        if len(implications) == 1:
            body = expand(implications[0][1:])
            if len(body) <= 12:
                replacements[g] = body
        return g

    rows.append((visit(len(tree)-1, {}),))
    return len(ids), [None] + [expand(c) for c in rows if -c[0] not in replacements]


def same_dimacs(source, top, db):
    require(next(source).split() == [b'p', b'cnf', str(top).encode(), str(len(db)-1).encode()],
            "CNF size")
    for i in range(1, len(db)):
        require(tuple(map(int, next(source).split())) == db[i]+(0,), "CNF mismatch")
    require(next(source, None) is None, "extra CNF data")


def rup(source, db):
    """Each checked clause is implied by the preceding database."""
    first = len(db)
    for line in source:
        row = list(map(int, line.split()))
        require(row[0] == len(db) and row[-1] == 0, "LRAT indexing")
        k = row.index(0)
        clause = tuple(row[1:k])
        # Assume every literal of the proposed clause false.
        false = set(clause)
        conflict = False
        for hint in row[k+1:-1]:
            require(0 < hint < len(db) and not conflict, "invalid RUP hint")
            unit = None
            for lit in db[hint]:
                if lit not in false:
                    require(unit is None or unit == lit, "non-unit hint")
                    unit = lit
            if unit is None:
                conflict = True
            else:
                false.add(-unit)
        require(conflict, "no RUP contradiction")
        db.append(clause)
    require(len(db) > first and not db[-1], "no final empty clause")
    return len(db) - first


def run(base):
    with (base/'tree.dat').open('rb') as f:
        tree, support, starts = graph(f)
    with (base/'orders.txt').open('rb') as f:
        high, low = separate(tree, support, f)
    n, size, tails, a, m, bits, digest = inventory(tree, starts)
    require((len(tree), high, low, tails) == (18849, 70, 432070, 71195), "geometry")
    require((a, m) == (22, 48), "wrong minimum")
    print(f"nodes={len(tree)} outer={high} small_paths={low} paths={n} tails={tails}")
    print(f"classes={size} minimum={m} residue={a} duplicate_moduli=0")
    print(f"lcm_bits={bits} lcm_sha256_big_endian={digest}", flush=True)
    top, db = formula(tree, support)
    with gzip.open(base/'full.cnf.gz', 'rb') as f:
        same_dimacs(f, top, db)
    print(f"variables={top} clauses={len(db)-1}", flush=True)
    with gzip.open(base/'core.lrat.gz', 'rb') as f:
        checked = rup(f, db)
    print(f"rup={checked} uncovered_lcm_residues=0")


if __name__ == '__main__':
    run(Path(sys.argv[1]))
