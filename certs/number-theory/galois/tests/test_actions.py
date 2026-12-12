"""Exhaust the small permutation groups independently of the field arithmetic."""

from collections import Counter
from itertools import combinations, permutations
from unittest import TestCase

from galois.proofs import CYCLES


def _table(n):
    perms = list(permutations(range(n)))
    return {g: {h: tuple(g[i] for i in h) for h in perms} for g in perms}


def _closure(mul, generators):
    # Positive words suffice because each permutation has finite order.
    pending = [next(iter(mul))]  # identity first in lexicographic order
    group = set(pending)
    while pending:
        products = mul[pending.pop()]
        for g in generators:
            x = products[g]
            if x not in group:
                pending.append(x)
                group.add(x)
    return frozenset(group)


def _subgroups(mul):
    trivial = _closure(mul, ())
    pending, seen = [(trivial, ())], {trivial}
    while pending:
        group, generators = pending.pop()
        yield group
        outside = mul.keys() - group
        while outside:
            g = outside.pop()
            # All of gH generate the same overgroup when adjoined to H.
            outside.difference_update(mul[g][h] for h in group)
            new = generators + (g,)
            bigger = _closure(mul, new)
            if bigger not in seen:
                seen.add(bigger)
                pending.append((bigger, new))


def _derived_orders(mul, group):
    sizes = [len(group)]
    inverse = {g: tuple(map(g.index, range(len(g)))) for g in group}
    while len(group) > 1:
        commutators = {mul[mul[g][h]][inverse[mul[h][g]]] for g in group for h in group}
        derived = _closure(mul, commutators)
        sizes.append(len(derived))
        if derived == group:
            break
        group = derived
    return tuple(sizes)


def _cycle_type(g):
    unseen = set(g)
    sizes = []
    while unseen:
        i = next(iter(unseen))
        size = 0
        while i in unseen:
            unseen.remove(i)
            i = g[i]
            size += 1
        sizes.append(size)
    return "".join(map(str, sorted(sizes)))


def _odd(g):
    return sum(a > b for a, b in combinations(g, 2)) % 2 == 1


def _quartic(group):
    fixed = []
    for j in range(1, 4):
        # A pairing is determined by the block containing 0.
        block = {0, j}
        if all((g[0] in block) == (g[j] in block) for g in group):
            fixed.append(block)
    if not fixed:
        return "S4" if any(map(_odd, group)) else "A4"
    if len(fixed) == 3:
        return "V4"
    block, = fixed
    return "C4" if all((g[0] not in block) == _odd(g) for g in group) else "D4"


def _pentagon(order):
    edges = frozenset(tuple(sorted((a, b))) for a, b in zip(order, order[1:] + order[:1]))
    diagonals = frozenset(combinations(range(5), 2)) - edges
    return frozenset((edges, diagonals))


# Identify each action by order, separating C4 and V4 by exponent.
SERIES = {
    3: {"C3": (3, 1), "S3": (6, 3, 1)},
    4: {"C4": (4, 1), "V4": (4, 1), "D4": (8, 2, 1),
        "A4": (12, 4, 1), "S4": (24, 12, 4, 1)},
    5: {"C5": (5, 1), "D5": (10, 5, 1), "F20": (20, 5, 1),
        "A5": (60, 60), "S5": (120, 60, 60)},
}


class ActionTests(TestCase):
    def test_all_subgroups(self):
        for n, count, copies in (
            (3, 6, dict(C3=1, S3=1)),
            (4, 30, dict(C4=3, V4=1, D4=3, A4=1, S4=1)),
            (5, 156, dict(C5=6, D5=6, F20=6, A5=1, S5=1)),
        ):
            mul = _table(n)
            identity = tuple(range(n))
            groups = list(_subgroups(mul))
            self.assertEqual(len(groups), count)
            if n == 5:
                classes = {g: _pentagon(g) for g in mul}
                reps = {c: g for g, c in classes.items()}
                self.assertEqual(sorted(Counter(classes.values()).values()), [20] * 6)
                # Include intransitive subgroups in the simplicity check.
                a5 = {g for g in mul if not _odd(g)}
                for h in groups:
                    if 1 < len(h) and h < a5:
                        self.assertTrue(any({mul[g][x] for x in h} != {mul[x][g] for x in h}
                                            for g in a5))
            found = Counter()
            for group in groups:
                if len({g[0] for g in group}) != n:
                    continue
                if n == 4 and len(group) == 4:
                    name = "V4" if all(mul[g][g] == identity for g in group) else "C4"
                else:
                    name, = (k for k, series in SERIES[n].items() if series[0] == len(group))
                found[name] += 1
                types = {_cycle_type(g) for g in group}
                with self.subTest(group=name, copy=found[name]):
                    self.assertEqual(types, CYCLES[name])
                    self.assertEqual(_derived_orders(mul, group), SERIES[n][name])
                    if n == 3:
                        self.assertEqual(any(map(_odd, group)), name == "S3")
                    if n == 4:
                        self.assertEqual(_quartic(group), name)
                    if n == 5:
                        fixed = sum(all(classes[mul[g][p]] == c for g in group)
                                    for c, p in reps.items())
                        self.assertEqual(fixed, int(name in {"C5", "D5", "F20"}))
                        self.assertEqual(any(map(_odd, group)), name in {"S5", "F20"})
                        self.assertEqual("113" in types, name in {"A5", "S5"})
                        self.assertEqual(bool({"23", "1112"} & types), name == "S5")
            self.assertEqual(found, copies)

    def test_reflection_does_not_force_a5(self):
        # A rotation and a reflection of the pentagon generate only D5.
        rotate = (1, 2, 3, 4, 0)
        reflect = (0, 4, 3, 2, 1)
        self.assertEqual((_cycle_type(rotate), _cycle_type(reflect)), ("5", "122"))
        dihedral = _closure(_table(5), (rotate, reflect))
        self.assertEqual(len(dihedral), 10)
        self.assertFalse(any(map(_odd, dihedral)))
