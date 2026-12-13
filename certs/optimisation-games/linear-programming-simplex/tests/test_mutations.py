"""Change one verifier expression at a time and demand a changed verdict."""

from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "tests"), str(ROOT / "src")]
import examples
from test_exact import negatives


def substitutions():
    # Matching the diagnostic disambiguates identical expressions in different checks.
    signs = (
        ("t >= 0 for t in x", "negative-primal"),
        ("t >= 0 for t in slack", "primal-infeasible"),
        ("t >= 0 for t in y", "negative-dual"),
        ("t >= 0 for t in slack", "dual-infeasible"),
        ("t >= 0 for t in y", "negative-farkas"),
        ("t >= 0 for t in transpose_times(a, y, len(c))", "farkas-column"),
        ("t >= 0 for t in d", "negative-direction"),
        ("dot(row, d) <= 0 for row in a", "recession"),
    )
    comparisons = ("<", "<=", "==", "!=", ">=", ">")
    for predicate, reason in signs:
        original = f'all({predicate}), "{reason}"'
        op = predicate.split(" 0 for ")[0].split()[-1]
        for replacement in comparisons:
            if replacement != op:
                yield original, original.replace(op, replacement)
        yield original, original.replace("all(", "any(")
        yield original, f'True, "{reason}"'
        # Replace zero by a permissive unit threshold.
        yield original, original.replace(" 0 for ", " -1 for " if op == ">=" else " 1 for ")

    for condition in ("contradiction < 0", "gain > 0", 'rational(record["value"]) == pv',
                      'rational(record["contradiction"]) == contradiction',
                      'rational(record["slope"]) == gain'):
        op = condition.split()[-2]
        for replacement in comparisons:
            if replacement != op:
                yield condition, condition.replace(op, replacement)
        yield condition, "True"

    # Under feasibility, zero gap and complementarity imply one another.
    # Removing one of these redundant checks would be an equivalent mutant.
    for condition in ("pv == dv", "t == 0 for t in rows", "t == 0 for t in cols"):
        for replacement in ("<", ">", "!="):
            yield condition, condition.replace("==", replacement)

    for expression, alternatives in (
        ("a * b for a, b", ("a + b for a, b", "a - b for a, b", "-a * b for a, b")),
        ("bound - dot(row, x)", ("bound + dot(row, x)", "dot(row, x) - bound", "bound")),
        ("cost - target", ("cost + target", "target - cost", "cost")),
        ("row[j] for row", ("row[-1] for row", "row[0] for row")),
        ("dot(c, x), dot(b, y)", ("-dot(c, x), dot(b, y)", "dot(c, x), -dot(b, y)")),
        ("s * t for s, t in zip(p, y", ("s + t for s, t in zip(p, y", "s - t for s, t in zip(p, y")),
        ("s * t for s, t in zip(q, x", ("s + t for s, t in zip(q, x", "s - t for s, t in zip(q, x")),
        ("contradiction = dot(b, y)", ("contradiction = -dot(b, y)", "contradiction = sum(y)")),
        ("primal(a, b, x0)", ("None", "primal(a, b, d)")),
        ("gain = dot(c, d)", ("gain = dot(c, x0)", "gain = -dot(c, d)", "gain = sum(d)")),
    ):
        for replacement in alternatives:
            yield expression, replacement


def verdict(module, record):
    try:
        module["verify"](record)
    except module["Rejected"]:
        return False
    return True


def load(source):
    # Compile only this repository's trusted checker with fixed substitutions.
    namespace = {}
    exec(compile(source, "exact.py", "exec"), namespace)
    return namespace


class Mutations(unittest.TestCase):
    def test_kill(self):
        source = (ROOT / "src" / "exact.py").read_text(encoding="utf-8")
        positive = examples.records() + [
            examples.encode("unbounded", "axis", [[-1, 0], [0, 0]], [1, 0],
                            [1, 0], x0=[0, 0], d=[1, 0], slope=1)]
        cases = [(r, True) for r in positive] + [(r, False) for r, _ in negatives()]
        baseline = load(source)
        for record, valid in cases:
            self.assertEqual(verdict(baseline, record), valid)
        seen = set()
        for before, after in substitutions():
            with self.subTest(before=before, after=after):
                self.assertEqual(source.count(before), 1)
                modified = source.replace(before, after)
                self.assertNotIn(modified, seen)
                seen.add(modified)
                mutant = load(modified)
                self.assertTrue(any(verdict(mutant, r) != valid for r, valid in cases),
                                "mutant survived")
        self.assertEqual(len(seen), 127)


if __name__ == "__main__":
    unittest.main()
