"""Single-site source mutations, each with a small distinguishing input.

Only a changed answer or a changed certificate verdict counts as a kill.
An unrelated exception, stale source anchor or broken baseline fails the suite.
"""

import inspect
import sys
import unittest
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from matroid import core, minors, obstructions as obs

REJECT = object()
ACCEPT = object()
U13 = (0, 1, 1, 1, 1, 1, 1, 1)
U23 = (0, 1, 1, 2, 1, 2, 2, 2)
U24 = U23 + (1, 2, 2, 2, 2, 2, 2, 2)
FAILURE = {0, 1, 2, 4, 6}


def rank_cases():
    yield core.linear_rank, (((1,),), 9, 1), REJECT, [
        ("isqrt(p) + 1", "isqrt(p)"),
        ("all(p % q", "any(p % q"),
    ]
    yield core.linear_rank, (((0.5,),), 0, 1), REJECT, [
        ("type(a) is int", "type(a) in (int, float)"),
    ]
    yield core.linear_rank, (((2,),), 2, 1), 0, [
        ("a % p if", "a // p if"),
    ]
    yield core.linear_rank, (((0, 1),), 3, 1), 1, [
        ("continue", "break"),
        ("range(height)", "range(height - 1)"),
    ]
    yield core.linear_rank, (((2, 1), (4, 2)), 5, 3), 1, [
        ("pow(v[i], -1, p)", "pow(v[i], 1, p)"),
        ("(a * inverse) % p", "(a + inverse) % p"),
        ("(a - v[i] * b)", "(a + v[i] * b)"),
        ("(a - v[i] * b) % p", "(a - v[i] * b) // p"),
    ]
    yield core.linear_rank, (((2, 1), (1, Fraction(1, 2))), 0, 3), 1, [
        ("1 / v[i]", "1 // v[i]"),
        ("else a * inverse", "else a + inverse"),
        ("else a - v[i] * b", "else a + v[i] * b"),
        ("else Fraction(a)", "else int(a)"),
    ]
    yield core.graphic_rank, (5, ((0, 1), (1, 2), (2, 3), (3, 4)), 7), 3, [
        ("indices(mask)", "range(len(edges))"),
        ("unseen = set(range(vertices))", "unseen = set(range(vertices - 1))"),
        ("rank -= 1", "rank += 1"),
        ("stack.extend(new)", "stack.extend(())"),
    ]
    yield core.graphic_rank, (2, ((-1, 0),), 1), REJECT, [
        ("0 <= a < vertices", "a < vertices"),
    ]
    yield core.transversal_rank, ((3, 1, 8), 7), 3, [
        ("used | b", "used & b"),
        ("slots[i] & ~used", "slots[i] & used"),
        ("bits(slots[i]", "indices(slots[i]"),
        ("max(map", "min(map"),
        ("int.bit_count", "int.bit_length"),
    ]
    yield core.partition_rank, ((1, 1, 2, 3), 7), 2, [
        ("colors[i]", "i"),
        ("indices(mask)", "range(len(colors))"),
    ]
    yield core.dual_table, (U13,), U23, [
        ("full ^ a", "full & a"),
        ("- ranks[full]", "+ ranks[full]"),
        ("a.bit_count()", "a.bit_length()"),
        ("range(full + 1)", "range(full)"),
    ]
    yield core.rank_closure, (3, FAILURE), (0, 1, 1, 1, 1, 1, 2, 2), [
        ("sizes = [-1]", "sizes = [0]"),
        ("a.bit_count()", "a.bit_length()"),
        ("max(sizes", "min(sizes"),
        ("sizes[a ^ b]", "sizes[a & b]"),
    ]
    yield core.rank_closure, (2, {1, 2}), REJECT, [
        ("sizes[0] == 0", "sizes[0] <= 0"),
    ]


def greedy_cases():
    yield core.exchange_failure, (FAILURE,), (1, 6), [
        ("a.bit_count() <", "a.bit_count() <="),
        ("not any(", "any("),
        ("a | e", "a & e"),
        ("b & ~a", "b & a"),
    ]
    yield core.greedy, (FAILURE, (3, 2, 2)), 1, [
        ("reverse=True", "reverse=False"),
        ("chosen |", "chosen &"),
        ("candidate in independent", "candidate not in independent"),
    ]
    yield core.greedy, (FAILURE, (1, 2.5, 3)), REJECT, [
        ("all(type(w)", "any(type(w)"),
    ]
    yield core.weight, (5, (1, 2, Fraction(-1, 3))), Fraction(2, 3), [
        ("indices(mask)", "range(len(weights))"),
        ("weights[i]", "int(weights[i])"),
    ]
    yield core.certify_greedy, (U23, (2, -3, -3)), ACCEPT, [
        ("r == s.bit_count()", "r < s.bit_count()"),
        ("chosen.bit_count() == ranks[-1]", "chosen.bit_count() == ranks[0]"),
        ("if s.bit_count() ==", "if s.bit_count() <="),
        ("max(scores)", "min(scores)"),
        ("scores[best]", "scores[min(scores)]"),
        ("sum(scores.values())", "len(scores)"),
    ]
    yield core._prefix_counts, (3, U13, {0, 1, 2, 4}), (13, 6), [
        ("range(n)", "range(n - 1)"),
        ("^ prefix", "& prefix"),
        ("new = chosen | e", "new = chosen & e"),
        ("else chosen", "else 0"),
        ("ranks[prefix | e]", "ranks[prefix & e]"),
        ("+= count", "= count"),
        ("states += len(layer)", "states += sum(layer.values())"),
        ("orders = sum(layer.values())", "orders = len(layer)"),
    ]
    yield core.greedy_failure, (), ACCEPT, [
        ("{0, 1, 2, 4, 6}", "{0, 1, 2, 4}"),
        ("(3, 2, 2)", "(4, 2, 2)"),
        ("max(family", "min(family"),
        ("a, b = 3, 5", "a, b = 3, 6"),
    ]


def certificate_cases():
    yield core.certify_axioms, (4, U24), ACCEPT, [
        ("r <= a.bit_count()", "r < a.bit_count()"),
        ("a.bit_count() == r}", "a.bit_count() >= r}"),
        ("(sub - 1) & a", "(sub - 1) & sub"),
        ("a.bit_count() < b.bit_count()", "a.bit_count() <= b.bit_count()"),
        ("bits(b & ~a)", "bits(b & a)"),
        ("ra + rb <", "ra + rb <="),
        ("ranks[a & b]", "ranks[a | b]"),
        ("if a not in independent", "if a in independent"),
        ("a ^ e in independent", "a | e in independent"),
        ("circuits[:i]", "circuits[i:]"),
        ("bits(a & b)", "bits(a | b)"),
        ("(a | b) ^ e", "(a & b) ^ e"),
        ("any(c & allowed", "all(c & allowed"),
    ]
    yield core.certify_axioms, (1, (0, True)), REJECT, [
        ("type(r) is int", "isinstance(r, int)"),
    ]
    yield core.intersection, ((U13, U23),), ACCEPT, [
        ("all(t[a]", "any(t[a]"),
        ("max(feasible", "min(feasible"),
        ("repeat=n", "repeat=n - 1"),
        ("parts[group] |=", "parts[group] ="),
        ("sum(values)", "min(values)"),
        ("primal <= bound", "primal < bound"),
    ]
    colors = ((0, 0, 1, 1), (0, 1, 0, 1), (0, 1, 1, 0))
    parity = tuple(tuple(core.partition_rank(c, s) for s in range(16)) for c in colors)
    yield core.intersection, (parity,), ACCEPT, [
        ("(2, 3)", "(2,)"),
        ("range(len(tables))", "range(len(tables) - 1)"),
        ("if bound < dual", "if bound <= dual"),
        ("if len(tables) == 2", "if len(tables) == 3"),
        ("dual - primal", "primal - dual"),
    ]
    yield minors.minor, (U24, 1, True), U13, [
        ("if contract else 0", "if not contract else 0"),
        ("s & low", "s | low"),
        ("s & ~low", "s & low"),
        ("- ranks[include]", "+ ranks[include]"),
    ]
    yield minors._det, ([[2, 3], [4, 5]],), -2, [
        ("(-1)**j", "1**j"),
        ("row[j+1:]", "row[j:]"),
        ("matrix[1:]", "matrix[:-1]"),
    ]
    yield minors._unimodular, (((1, 1), (1, -1)),), 0, [
        ("height + 1", "height"),
        ("abs(_det", "int(_det"),
    ]


def obstruction_cases():
    yield obs._u24, (), ACCEPT, [
        ("range(p)", "range(1, p)"),
        ("repeat=4", "repeat=3"),
        ("found += all", "found += any"),
        ("a * d - b * c", "a * d + b * c"),
        ("(a * d - b * c) % p", "(a * d - b * c)"),
        ("min(mask.bit_count(), 2)", "max(mask.bit_count(), 2)"),
    ]
    yield obs._cross, ((1, 2, 3), (4, 5, 6)), (-3, 6, -3), [
        ("y * w - z * v", "y * w + z * v"),
        ("z * u - x * w", "z * u + x * w"),
        ("x * v - y * u", "x * v + y * u"),
    ]
    yield obs._fano, (), ACCEPT, [
        ("linear_rank(cols, 2", "linear_rank(cols, 3"),
        ("1 << i", "1 >> i"),
        ("_meet(a, b, q, c)", "_meet(a, b, q, a)"),
        ("_cross(forced[1], forced[2])", "_cross(forced[2], forced[1])"),
        ("_dot(u, v) % 2", "_dot(u, v) % 3"),
        ("linear_rank(dual, 2", "linear_rank(dual, 3"),
        ("ranks[127 ^ m]", "ranks[m]"),
        ("ranks[127 ^ m] - 3", "ranks[127 ^ m] - 4"),
    ]
    yield obs._pappus_points, (2, 3), ACCEPT, [
        ("(1, x, 0)", "(1, 0, x)"),
        ("(1, 1, y)", "(1, y, 1)"),
        ("_meet(a, e, b, d)", "_meet(a, b, e, d)"),
        ("_meet(a, f, c, d)", "_meet(a, d, c, f)"),
        ("_meet(c, e, b, f)", "_meet(c, f, b, e)"),
    ]
    yield obs._non_pappus, (), ACCEPT, [
        ("combinations(range(9)", "combinations(range(8)"),
        ("if _dot", "if not _dot"),
        ("_cross(points[j], points[k])", "_cross(points[i], points[k])"),
        ("extra = (6, 7, 8)", "extra = (5, 7, 8)"),
    ]
    yield obs._drift, (), ACCEPT, [
        ("Fraction(c, a)", "Fraction(a, c)"),
        ("_binary32(_binary32(c / a) * b)", "(_binary32(c / a) * b)"),
        ("_binary32(c / a)", "_binary32(c // a)"),
        ("linear_rank(cols, 0, 3)", "linear_rank(cols, 0, 2)"),
        ("a * d - b * c", "a * d + b * c"),
    ]


def evaluate(function, args):
    try:
        return function(*args)
    except core.CertificateError:
        return REJECT


class MutationTests(unittest.TestCase):
    def test_single_site_mutations(self):
        killed = set()
        for cases in (rank_cases, greedy_cases, certificate_cases, obstruction_cases):
            for target, args, expected, edits in cases():
                baseline = evaluate(target, args)
                if expected is ACCEPT:
                    self.assertIsNot(baseline, REJECT)
                else:
                    self.assertEqual(baseline, expected)
                source = inspect.getsource(target)
                name = target.__name__
                for before, after in edits:
                    with self.subTest(function=name, before=before, after=after):
                        self.assertEqual(source.count(before), 1)
                        mutated = source.replace(before, after)
                        self.assertNotIn(mutated, killed)
                        # Compile only the local function, with a private global namespace.
                        scope = target.__globals__.copy()
                        exec(compile(mutated, f"<mutant {name}>", "exec"), scope)
                        self.assertNotEqual(evaluate(scope[name], args), baseline)
                        killed.add(mutated)
        self.assertEqual(len(killed), 128)


if __name__ == "__main__":
    unittest.main()
