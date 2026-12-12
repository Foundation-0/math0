"""Targeted single-site source mutations of the mathematical verifiers.

Only trusted, local library functions are compiled here. Each changed function
runs against an unchanged certificate. No certificate text enters the compiler.
"""

import ast
import inspect
from fractions import Fraction as Q
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from markovcert import chains, probability, suite
from markovcert.codec import decode


# Each tuple specifies a function, a fixture and independent expression edits.
# Edits change the mathematics, including endpoint conventions, signs, powers,
# orientation, scaling, normalization and how states or events are counted.
MUTATIONS = [
    (chains.check_chain, "barbell", [
        ("pi[i] * P[i][j] for", "pi[j] * P[i][j] for"),
        ("P[i][j] for i", "P[j][i] for i"),
        ("pi[j] * P[j][i]", "pi[j] * P[i][j]"),
        ("== pi[j] *", "== pi[i] *"),
    ]),
    (chains._check_cut, "barbell", [
        ("(1 << i) |", "(1 << i) &"),
        ("volume > len(edges)", "volume >= len(edges)"),
        ("subset >> i", "subset >> (i + 1)"),
        ("0 < (subset & pair)", "0 <= (subset & pair)"),
        ("(subset & pair) < pair", "(subset & pair) <= pair"),
        ("crossing * phi.denominator", "crossing * phi.numerator"),
        ("volume * phi.numerator", "volume * phi.denominator"),
        ("subset >= mask", "subset > mask"),
        ("crossing * phi.denominator -", "crossing * phi.denominator +"),
    ]),
    (chains._check_spectrum, "path", [
        ("hi <= 2 * phi", "hi <= phi / 2"),
        ("len(degree), 2 * len(edges)", "len(degree), len(edges)"),
        ("k + 1) for k", "k) for k"),
        ("row[i] = Q(1)", "row[i] = Q(0)"),
        ("row[k] * L[j][k]", "row[k] * L[i][k]"),
        ("* D[k] for", "* D[j] for"),
        ("range(j + 1)", "range(j)"),
        ("else -int(i in adj[j])", "else int(i in adj[j])"),
        ("vol * (i == j) -", "vol * (i == j) +"),
        ("vol**2 * entry", "vol * entry"),
        ("vol * lap - lo", "vol * lap - hi"),
        ("(x[i] - x[j])**2", "(x[i] + x[j])**2"),
        ("x[i] - x[j] for", "x[i] + x[j] for"),
        ("for d, z in zip(degree, x)) / vol", "for d, z in zip(degree, x)) / n"),
        ("(z - mean)**2", "z**2"),
        ("energy == hi * variance", "energy == lo * variance"),
        ("else lo + _WIDTH", "else hi"),
        ("t * degree[i]", "t + degree[i]"),
        ("x[i] - mean", "x[i] + mean"),
    ]),
    (chains._check_polynomial, "barbell", [
        ("a * hi + b", "a * hi - b"),
        ("x[i] - sum", "x[i] + sum"),
        (" / degree[i]", " / len(degree)"),
        ("a * z + b * v", "a * v + b * z"),
        ("+ c * w", "- c * w"),
        ("z - t * v", "z + t * v"),
    ]),
    (chains._check_commute, "barbell", [
        ("abs(z[v])", "abs(z[u])"),
        ("(hu, u)", "(hu, v)"),
        ("(hv, v)", "(hv, u)"),
        ("i == target", "i != target"),
        ("else 1 + sum", "else sum"),
        ("/ len(neighbors)", "/ n"),
        ("z[i] - z[j]", "z[j] - z[i]"),
        ("current - (i == u)", "current + (i == u)"),
        ("+ (i == v)", "- (i == v)"),
        ("z[u] - z[v]", "z[v] - z[u]"),
        ("hu[v] + hv[u]", "hu[u] + hv[v]"),
        ("2 * len(edges)", "len(edges)"),
    ]),
    (chains._verify_obstruction, "kolmogorov", [
        ("cycle[1:] + cycle[:1]", "cycle[1:]"),
        ("prod(P[i][j]", "prod(P[j][i]"),
        ("prod(P[j][i]", "prod(P[i][j]"),
    ]),
    (chains._verify_obstruction, "period-two", [
        ('read_q(r["eigenvalue"]) == -1', 'read_q(r["eigenvalue"]) == 1'),
        ("== -x[i]", "== x[i]"),
    ]),
    (probability._check_ruin, "ruin-biased", [
        ('("win", 0, 1)', '("win", 1, 1)'),
        ('("duration", 1, 0)', '("duration", 0, 0)'),
        ("v[n] == endpoint", "v[n - 1] == endpoint"),
        ("up * v[k + 1]", "(1 - up) * v[k + 1]"),
        ("v[k + 1]", "v[k]"),
        ("v[k - 1]", "v[k + 1]"),
        ("(1 - up) *", "up *"),
    ]),
    (probability._check_doubling, "doubling-stop", [
        ("s * a == 1", "s * a == 0"),
        ("s * b +", "s * b -"),
        ("(1 - s) * win", "(1 + s) * win"),
        ("== 2 ** k", "== 2 ** (k + 1)"),
        ("mass *= s", "mass += s"),
        ("wealth = a * wealth + b", "wealth = a * wealth - b"),
        ("(1 - mass) * win", "(1 + mass) * win"),
        ("+ mass * wealth", "- mass * wealth"),
    ]),
    (probability._check_lll, "lll-sat-asymmetric", [
        ("abs(literal)", "literal"),
        (" - {i}", ""),
        ("count += all", "count += any"),
        ("1 << len(event)", "2 << len(event)"),
        ("threshold = witnesses[i]", "threshold = witnesses[0]"),
        ("threshold -= threshold", "threshold += threshold"),
        ("threshold * witnesses[j]", "threshold * witnesses[i]"),
        ("ps[i] > rhs[i]", "ps[i] < rhs[i]"),
    ]),
    (probability._check_lll, "lll-color-symmetric", [
        ("len(set(bits)) == 1", "len(set(bits)) == 2"),
        ("count += len", "count -= len"),
    ]),
    (probability._check_moments, "moments-forged", [
        ("(x - mu) * p", "x * p"),
        ("(x - mu) ** 2", "x ** 2"),
        ("var + mu * mu", "var - mu * mu"),
        ("x < a,", "x <= a,"),
        ("x < mu + t, var, t", "x <= mu + t, var, t"),
        ("x < mu + t, var, var", "x <= mu + t, var, var"),
        ("var + t * t", "var + t"),
        ("x < theta * mu", "x > theta * mu"),
        ("(mu - theta * mu) ** 2", "(mu - theta * mu)"),
        ("mass + sum", "mass - sum"),
        ("bound * denominator", "bound / denominator"),
        ("fake + t * t", "fake + t"),
        ('bound < read_q(w["cantelli"][0])', 'bound >= read_q(w["cantelli"][0])'),
    ]),
    (probability._check_azuma, "azuma-adaptive", [
        ("2 * len(parents)", "len(parents)"),
        ("lo + hi", "lo - hi"),
        ("hi - parent <= cap", "hi - parent < cap"),
        ("parent > 0", "parent >= 0"),
        ("cap * cap", "cap"),
        ("1 << len(steps)", "2 << len(steps)"),
        ("y >= threshold", "y > threshold"),
        ("2 * variance_proxy", "variance_proxy"),
    ]),
    (probability._check_independent, "independent-coins", [
        ("law[sum(bits)]", "law[max(bits)]"),
        ("if b else 1 - a", "if b else a"),
        ("k * m for", "(k + 1) * m for"),
        ("(k - mu) ** 2", "k ** 2"),
        ("abs(bit - a)", "abs(bit + a)"),
        ("k - mu >= t", "k - mu > t"),
        ("2 * t * t / n", "t * t / n"),
        ("6 * variance", "3 * variance"),
        ("2 * radius * t", "2 * radius"),
    ]),
    (probability._check_upper, "independent-coins", [
        ("degree, 0, -1", "degree - 1, 0, -1"),
        ("1 + polynomial", "1 - polynomial"),
        ("x / i", "x * i"),
        ("bound * polynomial", "bound + polynomial"),
    ]),
]


# Removing an entire check must allow the associated forgery to pass.
BYPASSES = [
    (chains._check_cut, "cut minimality or tie", "cycle", {"cut": 14}),
    (chains._check_commute, "hitting or voltage residual", "path", {"residual": "1"}),
    (chains._check_commute, "commute time", "barbell", {"commute": "51"}),
    (chains._verify_graph, "graph fields", "path", {"unknown": 1}),
    (chains._check_polynomial, "wrong rational root", "cycle", {"gap_poly": [3, -1]}),
    (probability._check_lll, "incorrect dependency graph", "lll-color-symmetric",
     {"neighbors": [[], [], []]}),
    (probability._check_lll, "wrong LLL verdict", "lll-sat-failure", {"violations": []}),
    (probability._check_doubling, "incorrect stopped expectation", "doubling-stop",
     {"mean": "1"}),
    (probability._check_moments, "wrong forged bound", "moments-forged",
     {"forged_bound": "1/6"}),
    (probability._check_independent, "bad Bernstein parameters", "independent-coins",
     {"variance": "1"}),
    (probability._check_independent, "incorrect sum tail", "independent-coins", {"tail": "0"}),
    (probability._check_azuma, "wrong Azuma tail", "azuma-adaptive", {"tail": "0"}),
    (probability._check_upper, "wrong Taylor bound", "azuma-adaptive", {"azuma": ["8/15", "0"]}),
]


def remove_check(function, message):
    tree = ast.parse(inspect.getsource(function))
    matches = [node for node in ast.walk(tree)
               if isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
               and node.func.id == "require" and isinstance(node.args[1], ast.Constant)
               and node.args[1].value == message]
    if len(matches) != 1:
        raise RuntimeError(f"stale guard mutation: {message}")
    matches[0].args[0] = ast.Constant(True)
    return compile_mutant(function, ast.fix_missing_locations(tree))


def mutant(function, before, after):
    source = inspect.getsource(function)
    if before == after or source.count(before) != 1:
        raise RuntimeError(f"stale mutation at {function.__name__}: {before!r}")
    return compile_mutant(function, source.replace(before, after))


def compile_mutant(function, source):
    namespace = {}
    exec(compile(source, "<mutant>", "exec"),
         function.__globals__, namespace)
    return namespace[function.__name__]


def replace_function(fn, changed, record):
    module = inspect.getmodule(fn)
    if module is probability and fn is not probability._check_upper:
        kind = record["kind"]
        make, check = probability._METHODS[kind]
        if check is not fn:
            raise RuntimeError("wrong verification target")
        return patch.dict(probability._METHODS, {kind: (make, changed)})
    return patch.object(module, fn.__name__, changed)


class MutationTests(unittest.TestCase):
    def test_verifier_mutations(self):
        with suite.DEFAULT.open("rb") as stream:
            fixtures = {r["id"]: r for r in map(decode, stream)}
        seen = set()
        for fn, name, edits in MUTATIONS:
            record = fixtures[name]
            module = inspect.getmodule(fn)
            module.verify(record)
            for before, after in edits:
                with self.subTest(fn=fn.__name__, before=before, after=after):
                    changed = mutant(fn, before, after)
                    self.assertNotIn((fn, before, after), seen)
                    with replace_function(fn, changed, record), self.assertRaises(ValueError) as caught:
                        module.verify(record)
                    self.assertIsNone(caught.exception.__cause__)
                    seen.add((fn, before, after))
        total = sum(len(edits) for _, _, edits in MUTATIONS)
        self.assertEqual(len(seen), total)
        for fn, message, name, edits in BYPASSES:
            with self.subTest(removed=message):
                forged = dict(fixtures[name], **edits)
                verify = inspect.getmodule(fn).verify
                with self.assertRaisesRegex(ValueError, message):
                    verify(forged)
                with replace_function(fn, remove_check(fn, message), forged):
                    verify(forged)
                seen.add((fn, message))

        # A sign error at the lower endpoint can preserve all true examples.
        # Probe the polynomial checker directly with both endpoints above the root.
        r = fixtures["barbell"]
        adj = [set() for _ in r["pi"]]
        for i, j in r["edges"]:
            adj[i].add(j)
            adj[j].add(i)
        args = r, adj, list(map(len, adj)), Q(1, 8), Q(1, 7)
        with self.assertRaisesRegex(ValueError, "isolate"):
            chains._check_polynomial(*args)
        mutant(chains._check_polynomial, "a * lo + b", "a * lo - b")(*args)
        total += len(BYPASSES) + 1
        self.assertEqual(total, 128)
        self.assertEqual(len(seen) + 1, total)
        print(f"Verifier mutations killed {total}/{total}", flush=True)


if __name__ == "__main__":
    unittest.main()
