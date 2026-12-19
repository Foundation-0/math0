"""Construct exact finite groups and certificate witnesses from their group laws."""

from itertools import combinations, permutations, product


def quaternion(x, y):
    negative = x.startswith("-") != y.startswith("-")
    u, v = x[-1], y[-1]
    if "1" in (u, v):
        unit = v if u == "1" else u
    elif u == v:
        unit = "1"
        negative = not negative
    else:
        unit, = set("ijk") - {u, v}
        negative ^= u + v not in ("ij", "jk", "ki")
    return ("-" if negative else "") + unit


def matrix_product(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return ((a*e + b*g) % 3, (a*f + b*h) % 3, (c*e + d*g) % 3, (c*f + d*h) % 3)


def affine_product(x, y):
    a, b = x
    c, d = y
    return (a*c % 5, (a*d + b) % 5)


def even(perm):
    return sum(a > b for a, b in combinations(perm, 2)) % 2 == 0


def models():
    """Each list starts with the identity. Multiplication applies the right map first."""
    for n in range(1, 13):
        yield f"C{n}", list(range(n)), lambda x, y, n=n: (x + y) % n
    for n in range(3, 9):
        def dihedral(x, y, n=n):
            r, b = x
            s, c = y
            return ((r + (-1)**b * s) % n, b ^ c)
        yield f"D{n}", list(product(range(n), range(2))), dihedral
    yield "Q8", "1 -1 i -i j -j k -k".split(), quaternion
    for family, degrees in (("S", (3, 4, 5)), ("A", (4, 5))):
        for n in degrees:
            labels = [p for p in permutations(range(n)) if family == "S" or even(p)]
            yield f"{family}{n}", labels, lambda x, y: tuple(x[i] for i in y)
    matrices = [(1, 0, 0, 1)]
    for a, b, c, d in product(range(3), repeat=4):
        if (a*d - b*c) % 3 == 1 and (a, b, c, d) != matrices[0]:
            matrices.append((a, b, c, d))
    yield "SL2(3)", matrices, matrix_product
    yield "Frob20", list(product(range(1, 5), range(5))), affine_product


def prime_powers(n):
    """Yield the maximal power of each distinct prime factor, in increasing prime order."""
    p = 2
    while n > 1:
        q = 1
        while n % p == 0:
            q *= p
            n //= p
        if q > 1:
            yield p, q
        p += 1


class Group:
    def __init__(self, name, labels, multiply):
        self.name = name
        self.elements = [list(x) if isinstance(x, tuple) else x for x in labels]
        self.indices = range(len(labels))
        index = {x: i for i, x in enumerate(labels)}
        self.table = [[index[multiply(x, y)] for y in labels] for x in labels]
        self.inverse = [row.index(0) for row in self.table]
        self.cyclic = [self.closure([x]) for x in self.indices]
        self.orders = list(map(len, self.cyclic))
        # conjugation[g][x] = gxg^-1
        self.conjugation = [[self.table[gx][inv] for gx in row]
                            for row, inv in zip(self.table, self.inverse)]

    def closure(self, generators, limit=None):
        """Walk positive words. In a finite group this also reaches every inverse."""
        reached = {0}
        pending = [0]
        while pending:
            row = self.table[pending.pop()]
            for g in generators:
                if row[g] not in reached:
                    reached.add(row[g])
                    if limit is not None and len(reached) > limit:
                        return None
                    pending.append(row[g])
        return tuple(sorted(reached))

    def generators(self):
        chosen = []
        reached = (0,)
        for x in self.indices:
            if x not in reached:
                chosen.append(x)
                reached = self.closure(chosen)
        return chosen

    def classes(self):
        seen = set()
        classes = []
        for x in self.indices:
            if x not in seen:
                members = {row[x] for row in self.conjugation}
                centralizer = [g for g in self.indices if self.conjugation[g][x] == x]
                classes.append(dict(members=sorted(members), centralizer=centralizer))
                seen.update(members)
        classes.sort(key=lambda c: self.orders[c["members"][0]])
        return classes

    def partition(self, subgroup):
        cosets = {tuple(sorted(row[h] for h in subgroup)) for row in self.table}
        if len(cosets) * len(subgroup) != len(self.indices):
            raise ArithmeticError("Lagrange index mismatch")
        return dict(subgroup=list(subgroup), cosets=[list(c) for c in sorted(cosets)])

    def subgroups(self):
        """Adjoin a generator for each cyclic subgroup, visiting new subgroups once.

        Each x in a target H can be replaced by the chosen generator for <x>
        without leaving H or changing the subgroup generated at any step.
        """
        representatives = {h: x for x, h in enumerate(self.cyclic)}
        seen = {(0,)}
        pending = [((0,), ())]
        while pending:
            h, word = pending.pop()
            for x in representatives.values():
                if x in h:
                    continue
                generators = (*word, x)
                k = self.closure(generators)
                if k not in seen:
                    seen.add(k)
                    pending.append((k, generators))
        return sorted(seen)

    def certificate(self):
        classes = self.classes()
        center = sorted(c["members"][0] for c in classes if len(c["members"]) == 1)
        return dict(name=self.name, elements=self.elements, table=self.table,
                    generators=self.generators(), inverse=self.inverse, orders=self.orders,
                    center=center, classes=classes,
                    partitions=[self.partition(h) for h in self.subgroups()])

    def sylow_subgroups(self, q):
        """Search by adjoining one p-element at a time, q the full p-part.

        Every intermediate subgroup inside a target is a p-group. Extensions
        exceeding q or having order not dividing q cannot occur on such a path.
        """
        candidates = [x for x in self.indices if q % self.orders[x] == 0]
        reached = {(0,)}
        pending = [(0,)]
        while pending:
            h = pending.pop()
            for x in candidates:
                if x in h:
                    continue
                k = self.closure((*h, x), limit=q)
                if k is None or q % len(k) or k in reached:
                    continue
                reached.add(k)
                if len(k) < q:
                    pending.append(k)
        return sorted(h for h in reached if len(h) == q)

    def sylow_certificate(self, p, q):
        subgroups = self.sylow_subgroups(q)
        normalizers, witnesses = [], []
        for h in subgroups:
            transport = {}
            for g, row in enumerate(self.conjugation):
                image = tuple(sorted(row[x] for x in h))
                transport.setdefault(image, []).append(g)
            normalizers.append(transport[h])
            witnesses.append([transport[k][0] for k in subgroups])
        count = len(subgroups)
        if count % p != 1 or len(self.indices) % (q * count):
            raise ArithmeticError("Sylow count mismatch")
        if any(count * len(n) != len(self.indices) for n in normalizers):
            raise ArithmeticError("normalizer index mismatch")
        return dict(name=self.name, p=p, power=q, count=count,
                    subgroups=[list(h) for h in subgroups],
                    normalizers=normalizers, witnesses=witnesses)

    def commutators(self, h):
        return sorted({self.table[self.conjugation[x][y]][self.inverse[y]]
                       for x in h for y in h})

    def derived(self):
        h = tuple(self.indices)
        series = [list(h)]
        while len(h) > 1:
            k = self.closure(self.commutators(h))
            series.append(list(k))
            if h == k:
                break
            h = k
        return series


def obstructions(groups):
    a4 = groups["A4"]
    failures = []
    for subset in combinations(a4.indices, 6):
        failure = next(([x, y, a4.table[x][y]] for x, y in product(subset, repeat=2)
                        if a4.table[x][y] not in subset), None)
        if failure is None:
            raise ArithmeticError("closed six-element subset")
        failures.append(failure)
    odd = [x for x in a4.indices if a4.orders[x] % 2 == 1]
    yield dict(name="A4", failures=failures, odd_order=odd)

    a5 = groups["A5"]
    classes = a5.classes()
    candidates = []
    for mask in range(1, (1 << (len(classes) - 1)) - 1):
        chosen = [i for i in range(1, len(classes)) if mask & (1 << (i - 1))]
        order = 1 + sum(len(classes[i]["members"]) for i in chosen)
        if len(a5.indices) % order == 0:
            raise ArithmeticError("possible proper nontrivial normal subgroup")
        candidates.append(dict(classes=chosen, order=order))
    yield dict(name="A5", candidates=candidates, derived=a5.derived())
    yield dict(name="S4", derived=groups["S4"].derived())

    q = groups["Q8"]
    subgroups = set()
    for size in range(1, len(q.indices) + 1):
        for subset in combinations(q.indices, size):
            if q.closure(subset) == subset:
                if any(row[x] not in subset for row in q.conjugation for x in subset):
                    raise ArithmeticError("non-normal quaternion subgroup")
                subgroups.add(subset)
    i, j = q.elements.index("i"), q.elements.index("j")
    yield dict(name="Q8", subgroups=[list(h) for h in sorted(subgroups)],
               noncommuting=[i, j, q.table[i][j], q.table[j][i]],
               commutators=q.commutators(q.indices))


def datasets():
    """Return JSON-compatible rows in canonical group and prime order."""
    groups = {name: Group(name, labels, multiply) for name, labels, multiply in models()}
    certificates, sylow = [], []
    for group in groups.values():
        rows = [group.sylow_certificate(p, q) for p, q in prime_powers(len(group.indices))]
        certificates.append(group.certificate())
        sylow.extend(rows)
    return dict(groups=certificates, sylow=sylow, obstructions=list(obstructions(groups)))
