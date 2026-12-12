"""Exercise single-site changes to the actual library in fresh module namespaces."""

from collections import Counter
import importlib.util
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / "src" / "martingale"
sys.path.insert(0, str(SOURCE.parent))
import martingale


# Each left side must match exactly once. Stale selectors and import failures
# abort the campaign. Only a failed test of a loaded mutant counts as a kill.
EDITS = {
    "finite": """
p <= 0 => p < 0
sum(weights) != 1 => sum(weights) > 1
sum(weights) != 1 => sum(weights) < 1
type(x) not in (int, Fraction) => type(x) not in (int, Fraction, bool)
type(x) not in (int, Fraction) => type(x) not in (int, Fraction, float)
len(cells) != 1 => len(cells) < 1
label < 0 => label < -1
type(label) is not int => not isinstance(label, int)
t > 0 and not _measurable => t > 2 and not _measurable
len(values) != len(self.probabilities) => len(values) < len(self.probabilities)
len(rows) != len(self.atoms) => len(rows) > len(self.atoms)
not _measurable(row, self._cells[t]) => False
p * x for p, x => x for p, x
0 <= t <= self.horizon: => 0 < t <= self.horizon:
0 <= t <= self.horizon: => 0 <= t < self.horizon:
p[i] * values[i] => values[i]
p[i] * values[i] => p[i] * values[cell[0]]
/ mass => / 1
means[i] = mean => means[cell[0]] = mean
not all(_RELATION => not any(_RELATION
_RELATION[kind](m, x) => _RELATION[kind](x, m)
_RELATION[kind](m, x) => eq(m, x)
_RELATION[kind](m, x) => ge(m, x)
_RELATION[kind](m, x) => le(m, x)
a + m - y => m - y
a + m - y => a + y - m
drift[t], means, x[t] => drift[t], means, x[0]
y - x0 - a => y - a
y - x0 - a => y - x0 + a
any(m[0]) or any(a[0]) => any(m[0])
any(m[0]) or any(a[0]) => any(a[0])
_measurable(a[t], self._cells[t - 1]) => _measurable(a[t], self._cells[t])
y != start + z + b => y != z + b
y != start + z + b => False
self.check(m) => self.check(x)
self.check(m) => self._adapted(m)
len(times) != len(self.probabilities) => len(times) > len(self.probabilities)
not 0 <= t <= self.horizon for t in times => t > self.horizon for t in times
not 0 <= t <= self.horizon for t in times => t < 0 for t in times
s == t for s in times => s < t for s in times
s == t for s in times => s == 0 for s in times
min(t, s) => max(t, s)
x[min(t, s)][i] => x[min(t, s)][0]
any(y < 0 for row => any(y <= 0 for row
any(y < 0 for row => any(y < -10 for row
if c <= 0 => if c < 0
path if y >= c => path if y > c
int(y >= c) => int(y > c)
probability, c * probability, limit => probability, probability, limit
self._maximal(process, threshold, "submartingale") => self._maximal(process, threshold, "supermartingale")
self._maximal(process, threshold, "supermartingale") => self._maximal(process, threshold, "submartingale")
max(path) for path => path[-1] for path
y * y for y in peaks => y for y in peaks
rhs = 4 * => rhs = 3 *
z * z for z in x[-1] => z for z in x[-1]
len(b) != self.horizon => len(b) < self.horizon
any(v < 0 for v in b) => any(v <= 0 for v in b)
d <= 0 => d < 0
abs(y - z) > bound => abs(y - z) >= bound
abs(y - z) > bound => y - z > bound
y - x[0][0] >= d => y >= d
y - x[0][0] >= d => y - x[0][0] > d
exponent = d * d => exponent = d
sum(v * v for v in b) => sum(b)
Fraction(self.horizon, 2) => Fraction(self.horizon, 4)
1 / (1 + exponent) => 1 / exponent
term *= x / k => term *= x / (k + 1)
remainder * (1 << 40) => remainder * (1 << 12)
1 / (total + remainder) => 1 / total
""",
    "growth": """
type(value) not in (int, Fraction) => type(value) not in (int, Fraction, float)
Fraction(1, 2) < p => Fraction(1, 2) <= p
p < 1 or => p <= 1 or
(x - 1) / (x + 1) => (x - 1) / x
ratio = z * z => ratio = z
2 * power / (2 * k + 1) => power / (2 * k + 1)
2 * k + 1 => 2 * k + 2
power *= ratio => power *= ratio * ratio
tail = 2 * power => tail = power
(1 - ratio) => (1 + ratio)
type(terms) is not int => not isinstance(terms, (int, Fraction))
return -hi, -lo => return -lo, -hi
lo += exponent * lo2 => lo += lo2
hi += exponent * hi2 => hi += hi2
p * win_lo => (1 - p) * win_lo
(1 - p) * lose_hi => p * lose_hi
if bet == 0: => if bet <= Fraction(1, 2):
if bet == 1: => if bet >= Fraction(1, 2):
(d + b) ** m => (d + b) ** (n - m)
(d - b) ** (n - m) => (d - b) ** m
> d**n => > d**m
if lo > 0: => if hi > 0:
if hi < 0: => if lo < 0:
type(bits) is not int => not isinstance(bits, int)
range(bits) => range(bits - 1)
if growth_sign(p, mid) > 0 => if growth_sign(p, mid) < 0
2 * p - 1 - bet => 2 * p - 1 + bet
1 - bet * bet => 1 + bet * bet
-p / (1 + bet) => -p / (1 - bet)
- (1 - p) / (1 - bet) => + (1 - p) / (1 - bet)
star = 2 * p - 1 => star = p
gap = (bet - star) ** 2 => gap = (bet - star)
2 * (1 - star * star) => 2 * (1 + star * star)
""",
    "ruin": """
type(a) is not int => not isinstance(a, int)
type(n) is not int => not isinstance(n, int)
0 <= a <= n or => 0 < a <= n or
0 <= a <= n or => 0 <= a < n or
n < 1: => n < 0:
steps < 0 => steps <= 0
total - counts.get(0, 0) => total
- counts.get(n, 0) => + counts.get(n, 0)
2 * (elapsed + live) => 2 * elapsed + live
2 * (elapsed + live) => 2 * live
if state == 0 or state == n => if state == 0
updated.get(state, 0) + 2 * count => updated.get(state, 0) + count
state - 1, state + 1 => state, state + 1
updated.get(child, 0) + count => count
total *= 2 => total += 2
i * i * mass => i * mass
square - elapsed => square + elapsed
Fraction(counts.get(n, 0), total) => Fraction(counts.get(0, 0), total)
Fraction(counts.get(0, 0), total) => Fraction(counts.get(n, 0), total)
1 - hit - ruined => 1 - hit
Fraction(elapsed, total) => Fraction(elapsed, total + 1)
Fraction(position, total) => Fraction(square, total)
Fraction(square, total) => Fraction(position, total)
1 << n => 1 << (n + 1)
Fraction(a, n) => Fraction(n - a, n)
n * n * hit => n * hit
n * n * hit - a * a => n * n * hit - a
prev_d, d = 0, n - 1 => prev_d, d = 0, n
2 * h - prev_h => 2 * h + prev_h
2 * d - prev_d - 2 => 2 * d - prev_d - 1
steps < 1 => steps < 0
1 << steps => 1 << (steps - 1)
Fraction(1 - paths) => Fraction(-paths)
Fraction(1, paths) => Fraction(1, paths + 1)
1 - loss_prob => loss_prob
win_prob + loss * loss_prob => win_prob - loss * loss_prob
abs(loss) * loss_prob => abs(loss) * win_prob
""",
    "rounding": """
precision not in (8, 24) => precision not in (7, 8, 24)
if x == 0 => if x <= 0
exponent -= 1 => exponent += 1
-126 <= exponent => -127 <= exponent
exponent + 1 - precision => exponent - precision
2 * rem > step => 2 * rem >= step
whole % 2 => whole % 2 == 0
whole += 1 => whole += 2
result >= 2**128 => result > 2**128
return -result if x < 0 else result => return result
nearest(1 - p, precision) => 1 - win
p * reward - (1 - p) => p * reward - lose
nearest(win * reward, precision) => win * reward
range(10) => range(9)
nearest(total + tenth, precision) => total + tenth
""",
}


def run_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


def exercise(name, path):
    # Reload the tests too, so their direct imports point at the changed code.
    with patch.dict(sys.modules), patch.object(sys, "path", sys.path.copy()):
        run_module(f"martingale.{name}", path)
        tests = run_module(f"test_{name}", HERE / f"test_{name}.py")
        suite = unittest.defaultTestLoader.loadTestsFromModule(tests)
        if not suite.countTestCases():
            raise RuntimeError("empty test suite")
        result = unittest.TestResult()
        result.failfast = True
        suite.run(result)
        return result.wasSuccessful()


def run():
    killed = Counter()
    survivors = []
    with tempfile.TemporaryDirectory() as directory:
        for name, edits in EDITS.items():
            original = SOURCE / f"{name}.py"
            if not exercise(name, original):
                raise RuntimeError(f"baseline failed for {name}")
            code = original.read_text(encoding="utf-8")
            distinct = set()
            for i, edit in enumerate(edits.strip().splitlines()):
                before, after = edit.split(" => ")
                if code.count(before) != 1:
                    raise RuntimeError(f"ambiguous or stale edit in {name}: {edit}")
                changed = code.replace(before, after)
                if changed == code or changed in distinct:
                    raise RuntimeError(f"ineffective or duplicate edit in {name}: {edit}")
                distinct.add(changed)
                path = Path(directory) / f"{name}_{i}.py"
                path.write_text(changed, encoding="utf-8")
                if exercise(name, path):
                    survivors.append((name, edit))
                else:
                    killed[name] += 1
    n = sum(killed.values())
    print(f"killed {n}/{n + len(survivors)} mutants", dict(killed))
    if n < 100 or survivors:
        raise RuntimeError(f"insufficient mutation coverage, survivors {survivors}")


if __name__ == "__main__":
    run()
