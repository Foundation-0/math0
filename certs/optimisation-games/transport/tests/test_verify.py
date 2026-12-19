"""Tests at the boundary between construction and certification."""

from fractions import Fraction as Q
from itertools import permutations, product
from unittest import TestCase

from transport_certs import Invalid, verify
from transport_certs.generate import decomposition, examples, general
from transport_certs.verify import monotone


class VerificationTests(TestCase):
    def test_cycle_oracle(self):
        # All binary 3x3 costs and every assignment. A cheaper permutation
        # exists iff one of the disjoint cycles of the reassignment improves.
        perms = list(permutations(range(3)))
        for cells in product((-1, 1), repeat=9):
            cost = [cells[i:i + 3] for i in range(0, 9, 3)]
            values = [sum(cost[i][j] for i, j in enumerate(p)) for p in perms]
            for p, value in zip(perms, values):
                plan = [[int(j == p[i]) for j in range(3)] for i in range(3)]
                self.assertEqual(monotone(cost, plan), value == min(values))

    def test_long_cycle(self):
        # Any shorter simple cycle must pay at least one expensive edge.
        n = 17
        cost = [[0 if i == j else -1 if (i + 1) % n == j else n
                 for j in range(n)] for i in range(n)]
        plan = [[int(i == j) for j in range(n)] for i in range(n)]
        self.assertFalse(monotone(cost, plan))
        cost[-1][0] = n - 1
        self.assertTrue(monotone(cost, plan))

    def test_strict_inputs(self):
        for data in (None, True, [], "", bytearray(b"OT1")):
            with self.assertRaises(Invalid):
                verify(data)
        for value in (True, "1", Q(1, 3), 0):
            with self.assertRaises(ValueError):
                general([value], [1], [[1]])

    def test_unrepresentable_emission(self):
        a, b = Q(1, 1000000007), Q(1, 1000000009)
        with self.assertRaises(ValueError):
            general([Q(1, 2)] * 2, [1], [[a], [b]])
        with self.assertRaises(ValueError):
            general([Q(1, 33)] * 33, [1], [[0]] * 33)
        with self.assertRaises(ValueError):
            decomposition([[a, 1-a, 0, 0], [1-a, a, 0, 0],
                           [0, 0, b, 1-b], [0, 0, 1-b, b]])

    def test_marginal_and_axis_symmetries(self):
        mu, nu = [Q(1, 3), Q(2, 3)], [Q(1, 2), 0, Q(1, 2)]
        c = [[-2, -7, 1], [1, -3, 3]]
        result = verify(general(mu, nu, c))
        self.assertEqual(verify(general(nu, mu, list(zip(*c)))), result)
        self.assertEqual(verify(general(mu[::-1], nu, c[::-1])), result)
        self.assertEqual(verify(general(mu, nu[::-1], [r[::-1] for r in c])), result)

    def test_published_results(self):
        results = {
            "general": "5893/37800", "sparse": "0", "line1": "67/72",
            "line2": "431/432", "concave": "5/2", "cycle2": "0", "cycle3": "0",
            "brenier": "19/15", "gap": "1/2", "impossible": "1/6",
            "sinkhorn2": "0", "sinkhorn3": "0",
        }
        for n in range(3, 9):
            results[f"birkhoff{n}"] = str((n - 1)**2 + 1)
        docs = examples()
        self.assertEqual(set(results), set(docs))
        for stem, expected in results.items():
            self.assertEqual(verify(docs[stem]).split()[-1], expected)

    def test_omissions(self):
        for data in examples().values():
            lines = data.splitlines(keepends=True)
            for i in range(len(lines)):
                with self.assertRaises(Invalid):
                    verify(b"".join(lines[:i] + lines[i+1:]))

    def test_identity_face(self):
        for n in range(3, 9):
            identity = [[int(i == j) for j in range(n)] for i in range(n)]
            self.assertEqual(verify(decomposition(identity)), "OK birkhoff 1")
