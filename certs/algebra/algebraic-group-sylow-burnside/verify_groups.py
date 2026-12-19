"""Check finite groups from faithful actions and enumerate subgroups via G/H."""

from itertools import combinations, permutations, product
from math import factorial


NAMES = ([f"C{n}" for n in range(1, 13)] + [f"D{n}" for n in range(3, 9)]
         + ["Q8", "S3", "S4", "S5", "A4", "A5", "SL2(3)", "Frob20"])


def require(condition, message):
    if not condition:
        raise ValueError(message)


def compose(left, right):
    return tuple(left[i] for i in right)


def even(perm):
    unseen = set(range(len(perm)))
    parity = len(perm) % 2
    while unseen:
        x = min(unseen)
        parity ^= 1
        while x in unseen:
            unseen.remove(x)
            x = perm[x]
    return parity == 0


def faithful_action(name):
    """Return canonical labels and independently realized permutations of points."""
    if name == "SL2(3)" or name == "Q8":
        vectors = list(product(range(3), repeat=2))[1:]
        if name == "SL2(3)":
            matrices = [(a, b, c, d) for a, b, c, d in product(range(3), repeat=4)
                        if (a*d - b*c) % 3 == 1]
            one = (1, 0, 0, 1)
            matrices.remove(one)
            matrices.insert(0, one)
            labels = [list(m) for m in matrices]
        else:
            # I,J square to -1 in SL(2,3) and anticommute. K = IJ.
            labels = ["1", "-1", "i", "-i", "j", "-j", "k", "-k"]
            basis = [(1, 0, 0, 1), (0, 1, -1, 0), (1, 1, 1, -1), (1, -1, -1, -1)]
            matrices = [tuple(s*t for t in m) for m in basis for s in (1, -1)]
        moves = [tuple(vectors.index(((a*x + b*y) % 3, (c*x + d*y) % 3))
                       for x, y in vectors) for a, b, c, d in matrices]
        return labels, moves
    if name == "Frob20":
        labels = [[a, b] for a in range(1, 5) for b in range(5)]
        return labels, [tuple((a*x + b) % 5 for x in range(5)) for a, b in labels]
    n = int(name[1:])
    if name[0] == "C":
        points = list(range(n))
        return points, [tuple(points[t:] + points[:t]) for t in points]
    if name[0] == "D":
        labels = [[t, b] for t in range(n) for b in (0, 1)]
        moves = [tuple((t + (1-2*b)*x) % n for x in range(n)) for t, b in labels]
        return labels, moves
    moves = [p for p in permutations(range(n)) if name[0] == "S" or even(p)]
    require(len(moves) == factorial(n) // (2 if name[0] == "A" else 1), name)
    return [list(p) for p in moves], moves


def orbit(maps, seed):
    queue = [seed]
    seen = {seed}
    for x in queue:
        for move in maps:
            y = move[x]
            if y not in seen:
                seen.add(y)
                queue.append(y)
    return seen


def check_axioms(row):
    name = row["name"]
    labels, moves = faithful_action(name)
    n = len(labels)
    points = list(range(n))
    require(row["elements"] == labels and len(set(moves)) == n, f"{name} action")
    table = row["table"]
    require(len(table) == n, f"{name} table height")
    for a, line in enumerate(table):
        require(sorted(line) == points, f"{name} closure or left translation {a}")
        require(all(moves[c] == compose(moves[a], moves[b]) for b, c in enumerate(line)),
                f"{name} product in faithful action {a}")
    units = [a for a in points if table[a] == points and all(table[x][a] == x for x in points)]
    require(units == [0], f"{name} identity")
    inv = row["inverse"]
    require(len(inv) == n, f"{name} inverse length")
    for a in points:
        require([x for x in points if table[a][x] == table[x][a] == 0] == [inv[a]],
                f"{name} inverse {a}")
        # Every b and every entry c of its row, including repeated elements.
        for b, ab in enumerate(table[a]):
            require([table[a][bc] for bc in table[b]] == table[ab], f"{name} associativity")
    gens = []
    reached = {0}
    while len(reached) < n:
        gens.append(min(set(points) - reached))
        reached = orbit([table[g] for g in gens], 0)
    require(gens == row["generators"], f"{name} generators")
    translations = [tuple(line) for line in table]
    require(len(set(translations)) == n, f"{name} regular action")
    for g in gens:
        for x in points:
            require(compose(translations[g], translations[x]) == translations[table[g][x]],
                    f"{name} Cayley generator {g}")
    orders = [len(orbit([line], 0)) for line in table]
    require(row["orders"] == orders, f"{name} element orders")
    return [[table[line[x]][inv[g]] for x in points] for g, line in enumerate(table)]


def check_classes(row, conjugations):
    table = row["table"]
    points = range(len(table))
    pending = set(points)
    center = []
    classes = []
    total = 0
    inner = [conjugations[g] for g in row["generators"]]
    while pending:
        x = min(pending, key=lambda i: (row["orders"][i], i))
        members = orbit(inner, x)
        direct = {c[x] for c in conjugations}
        centralizer = [g for g in points if table[x][g] == table[g][x]]
        require(members == direct and members <= pending, "conjugacy partition")
        index, remainder = divmod(len(table), len(centralizer))
        require(remainder == 0 and index == len(members), "centralizer index")
        if index == 1:
            center.append(x)
        else:
            total += index
        classes.append(dict(members=sorted(members), centralizer=centralizer))
        pending -= members
    require(len(center) + total == len(table), "class equation")
    require(row["center"] == sorted(center) and row["classes"] == classes,
            f"{row['name']} class data")


def cosets(table, subgroup):
    """Partition by left cosets, rejecting overlaps even when the sizes add up."""
    labels = [-1] * len(table)
    blocks = []
    for x, index in enumerate(labels):
        if index >= 0:
            continue
        block = sorted(table[x][h] for h in subgroup)
        for y in block:
            require(labels[y] == -1, "overlapping cosets")
            labels[y] = len(blocks)
        blocks.append(block)
    require(-1 not in labels and len(subgroup)*len(blocks) == len(table), "Lagrange")
    return labels, blocks


def lattice(row):
    """Reach all overgroups of H using the induced action on left cosets.

    For x outside H, the orbit of H under the generators of H together
    with x consists of exactly the H-cosets inside <H,x>. One x per
    coset suffices. Each K > H contains such an x, so induction on the
    remaining index reaches every subgroup, including non-normal ones.
    """
    table = row["table"]
    queue = [((0,), ())]
    seen = {(0,)}
    expected = []
    for subgroup, gens in queue:
        members = set(subgroup)
        require(all(table[a][b] in members for a in subgroup for b in subgroup),
                "subgroup closure")
        labels, blocks = cosets(table, subgroup)
        expected.append(dict(subgroup=list(subgroup), cosets=blocks))
        reps = [block[0] for block in blocks]

        def induced(g):
            return [labels[table[g][r]] for r in reps]

        base = [induced(g) for g in gens]
        for x in reps[1:]:
            chosen = orbit([*base, induced(x)], 0)
            extension = tuple(sorted(y for i in chosen for y in blocks[i]))
            if extension not in seen:
                seen.add(extension)
                queue.append((extension, gens + (x,)))
    expected.sort(key=lambda item: item["subgroup"])
    require(row["partitions"] == expected, f"{row['name']} subgroup census or cosets")
    return [item["subgroup"] for item in expected]


def factors(n):
    for p in range(2, n + 1):
        power = 1
        while n % p == 0:
            power *= p
            n //= p
        if power > 1:
            yield p, power


def check_sylow(name, n, subgroups, conjugations, rows):
    primes = list(factors(n))
    require(len(rows) == len(primes), f"{name} Sylow coverage")
    for (p, power), row in zip(primes, rows):
        syl = [s for s in subgroups if len(s) == power]
        count = len(syl)
        require(count > 0 and count % p == 1 and (n // power) % count == 0,
                f"{name} Sylow existence or congruence")
        indices = {tuple(s): i for i, s in enumerate(syl)}
        witnesses, normalizers = [], []
        for i, source in enumerate(syl):
            first = [None] * count
            normalizer = []
            for g, move in enumerate(conjugations):
                dest = tuple(sorted(move[x] for x in source))
                require(dest in indices, "conjugate missing")
                j = indices[dest]
                if i == j:
                    normalizer.append(g)
                if first[j] is None:
                    first[j] = g
            require(None not in first, "intransitive Sylow action")
            require(len(normalizer)*count == n and (len(normalizer) == n) == (count == 1),
                    "normalizer index")
            witnesses.append(first)
            normalizers.append(normalizer)
        require(row == dict(name=name, p=p, power=power, count=count, subgroups=syl,
                            normalizers=normalizers, witnesses=witnesses),
                f"{name} Sylow {p} data")
    if name == "A5":
        require([r["count"] for r in rows] == [5, 10, 6], "A5 splitting")


def verify_group(row, sylow):
    require(set(row) == {"name", "elements", "table", "generators", "orders", "inverse",
                         "center", "classes", "partitions"}, "group schema")
    conjugations = check_axioms(row)
    check_classes(row, conjugations)
    subgroups = lattice(row)
    check_sylow(row["name"], len(row["table"]), subgroups, conjugations, sylow)
    return conjugations


def commutators(group, h):
    # xy(yx)^-1, computed without using the conjugation permutations.
    table = group["table"]
    return {table[table[x][y]][group["inverse"][table[y][x]]] for x in h for y in h}


def check_series(group, series, sizes):
    require(list(map(len, series)) == sizes, "derived lengths")
    require(series[0] == list(range(len(group["table"]))), "derived start")
    for current, claimed in zip(series, series[1:]):
        values = commutators(group, current)
        # Intersection inside the full independently computed lattice.
        generated = set(current)
        for entry in group["partitions"]:
            subgroup = set(entry["subgroup"])
            if values <= subgroup:
                generated &= subgroup
        require(claimed == sorted(generated), "derived subgroup")


def check_a4(group, row):
    require(set(row) == {"name", "failures", "odd_order"}, "A4 schema")
    require(len(row["failures"]) == 924, "A4 subset count")
    table = group["table"]
    subsets = combinations(range(12), 6)
    for subset, failure in zip(subsets, row["failures"], strict=True):
        escapes = [[x, y, table[x][y]] for x in subset for y in subset if table[x][y] not in subset]
        require(escapes and escapes[0] == failure, "A4 closure witness")
    # On two left cosets each odd-order element induces the identity.
    # In particular it fixes H, so it must belong to H.
    odd = [x for x, order in enumerate(group["orders"]) if order % 2]
    swap = (1, 0)
    for x in odd:
        perm = (0, 1)
        for _ in range(group["orders"][x]):
            perm = compose(perm, swap)
        require(perm != (0, 1), "odd order cannot induce the swap")
    require(row["odd_order"] == odd and len(odd) == 9 > 6, "A4 index two")
    require(all(len(e["subgroup"]) != 6 for e in group["partitions"]), "A4 subgroup")


def check_a5(group, row):
    require(set(row) == {"name", "candidates", "derived"}, "A5 schema")
    classes = [set(c["members"]) for c in group["classes"]]
    require(list(map(len, classes)) == [1, 15, 20, 12, 12], "A5 class sizes")
    choices = {s for n in range(1, 4) for s in combinations(range(1, 5), n)}
    require(len(row["candidates"]) == len(choices) == 14, "A5 class union count")
    for mask, candidate in enumerate(row["candidates"], 1):
        indices = tuple(candidate["classes"])
        require(indices in choices and sum(2**(i-1) for i in indices) == mask, "A5 subset")
        choices.remove(indices)
        union = {0}.union(*(classes[i] for i in indices))
        require(candidate == dict(classes=list(indices), order=len(union)) and 60 % len(union),
                "A5 proper nontrivial normal subgroup candidate")
    check_series(group, row["derived"], [60, 60])


def check_s4(group, row):
    require(set(row) == {"name", "derived"}, "S4 schema")
    check_series(group, row["derived"], [24, 12, 4, 1])
    alternating = [i for i, p in enumerate(group["elements"]) if even(p)]
    klein = [i for i in alternating if group["orders"][i] in (1, 2)]
    require(row["derived"][1:3] == [alternating, klein], "S4 intermediate subgroups")


def check_q8(group, row):
    table = group["table"]
    subgroups = [p["subgroup"] for p in group["partitions"]]
    require(len(subgroups) == 6 and table[2][4] != table[4][2], "Q8 nonabelian")
    for h in subgroups:
        for x in range(8):
            require({table[x][y] for y in h} == {table[y][x] for y in h}, "Q8 normality")
    values = sorted(commutators(group, range(8)))
    require(values == [0, 1] and row == dict(name="Q8", subgroups=subgroups,
            noncommuting=[2, 4, table[2][4], table[4][2]], commutators=values), "Q8 data")


OBSTRUCTIONS = {"A4": check_a4, "A5": check_a5, "S4": check_s4, "Q8": check_q8}


def check_exterior(rows):
    """Verify the central extension using the cocycle law and actual products."""
    require(len(rows) == 1, "exterior census")
    row = rows[0]
    f = row["cocycle"]
    vectors = range(16)
    require(len(f) == 16 and all(len(line) == 16 for line in f), "cocycle shape")
    for x, y in product(vectors, repeat=2):
        # Pack the three nonzero rows of a strict upper triangle.
        expected = ((y >> 1 if x & 1 else 0)
                    | ((y >> 2) << 3 if x & 2 else 0)
                    | ((y >> 3) << 5 if x & 4 else 0))
        require(f[x][y] == expected, "tensor coordinates")
        for z in vectors:
            require(f[x][y] ^ f[x ^ y][z] == f[y][z] ^ f[x][y ^ z], "cocycle identity")

    # Low four bits encode v, high six encode the central coordinate.
    def multiply(x, y):
        return x ^ y ^ (f[x & 15][y & 15] << 4)

    for x in range(1024):
        inv = x ^ multiply(x, x)
        require(multiply(x, 0) == multiply(0, x) == x, "extension identity")
        require(multiply(inv, x) == multiply(x, inv) == 0, "extension inverse")
    # xy and yx agree modulo the central coordinate. Their difference is
    # [x,y]. Enumerate all lifts, including all choices of central inputs.
    values = {(multiply(x, y) ^ multiply(y, x)) >> 4
              for x in range(1024) for y in range(1024)}
    require(len(values) == 36 and {1, 32} <= values and 33 not in values, "commutator set")
    require(row == dict(order=1024, cocycle=f, values=sorted(values),
                        pairs=[[1, 2], [4, 8]], product=33), "commutator witness")
    for (x, y), target in zip(row["pairs"], (1, 32)):
        require(multiply(x, y) ^ multiply(y, x) == target << 4, "commutator product")


def verify(groups, sylow, obstructions, exterior):
    require([g["name"] for g in groups] == NAMES, "group census")
    require([s["name"] for s in sylow] ==
            [g["name"] for g in groups for _ in factors(len(g["elements"]))], "Sylow inventory")
    catalog = {g["name"]: g for g in groups}
    for name, row in catalog.items():
        verify_group(row, [s for s in sylow if s["name"] == name])
    require([r["name"] for r in obstructions] == list(OBSTRUCTIONS), "obstruction census")
    for row in obstructions:
        name = row["name"]
        OBSTRUCTIONS[name](catalog[name], row)
    check_exterior(exterior)
