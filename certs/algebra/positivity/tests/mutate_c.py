"""Compile one distinct C source change at a time and require a verdict difference."""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os
import shlex
import subprocess
from tempfile import TemporaryDirectory

from tests.vectors import boundaries, overflows

ROOT = Path(__file__).resolve().parents[1]
# The overflow builtins always store a defined result. Suppress only the branch,
# so the changed program itself still has defined arithmetic.
CHANGES = """
__builtin_add_overflow(x, y, &z) => __builtin_add_overflow(x, y, &z) && false
__builtin_sub_overflow(x, y, &z) => __builtin_sub_overflow(x, y, &z) && false
__builtin_mul_overflow(x, y, &z) => __builtin_mul_overflow(x, y, &z) && false
negative ? -digit : digit => negative ? digit : -digit
low <= x && x <= high => low < x && x <= high
low <= x && x <= high => low <= x && x < high
require(z > 0) => require(z >= 0)
degree -= power => degree -= 0 * power
require(p->coefficient[i] != 0) => require(p->coefficient[i] >= 0)
require(p->exp[j] != p->exp[i]) => require(p->exp[j] == p->exp[i])
require(degree <= 16) => require(degree <= 18)
require(r->grid == 0 || r->grid >= 4) => require(r->grid == 0 || r->grid >= 3)
divide_exact(minus(a, b), previous) => divide_exact(plus(a, b), previous)
divide_exact(minus(a, b), previous) => divide_exact(minus(b, a), previous)
odd = !odd => odd = false
return odd ? minus(0, det) : det => return odd ? det : minus(0, det)
bareiss(r->order) == r->determinant => bareiss(r->order) <= r->determinant
matrix[i][i] < 0 => matrix[i][i] <= 0
matrix[i][i] < 0 => matrix[i][i] > 0
if (matrix[i][j] != 0) => if (matrix[i][j] == 0)
if (matrix[i][j] != 0) => if (matrix[i][j] < 0)
matrix[i][j] != matrix[j][i] => matrix[i][j] > matrix[j][i]
if (p == -1) => if (p <= 0)
if (!psd(r->order)) => if (psd(r->order))
get(&left, e) != get(&right, e) => get(&left, e) == get(&right, e)
get(&right, e) != 0 => get(&right, e) < 0
plus(p->value[k], value) => minus(p->value[k], value)
times(r->scale, p->coefficient[i]) => times(1, p->coefficient[i])
r->basis[i] + r->basis[j] => r->basis[i] + r->basis[i]
(2u << (5 * i)) => (1u << (5 * i))
expand_target(r, r->degree) => expand_target(r, 0)
times(r->weights[i], q->coefficient[j]) => times(1, q->coefficient[j])
if (r->mask[i] & (1 << j)) { => if (r->mask[i] & (1 << (j+1))) {
times(x, b->coefficient[j]) => times(x, b->coefficient[0])
if (!psd(n)) => if (psd(n))
v[i] + v[j] => v[i] + v[i]
plus(pairing, times(moment, => minus(pairing, times(moment,
return pairing < 0 => return pairing <= 0
return pairing < 0 => return pairing > 0
times(x, z) >= times(y, y) => times(x, z) > times(y, y)
times(x, z) >= times(y, y) => times(x, z) <= times(y, y)
if (node < roots[i]) => if (node > roots[i] + 1)
projected ? roots[i] * roots[i] => projected ? roots[i] + roots[i]
projected ? r->grid * r->grid => projected ? r->grid
r->crossed[2 * i] => r->crossed[i]
return dot >= 0 => return dot > 0
return dot >= 0 => return dot <= 0
r->crossed[i] != ((i & 1) => r->crossed[i] < ((i & 1)
(i & 1) ? 0 : times(2, h[i]) => (i & 1) ? h[i] : times(2, h[i])
times(2, h[i]) => times(1, h[i])
h[1] > h[0] => h[1] >= h[0]
h[3] > h[2] => h[3] >= h[2]
h[4] > h[3] => h[4] >= h[3]
times(h[i + j], h[k + l]) < => times(h[i + j], h[k + l]) <=
bareiss(3) < 0 => bareiss(3) <= 0
bareiss(3) < 0 => bareiss(3) > 0
minus(h[1], h[2]) => minus(h[2], h[1])
minus(h[2], h[3]) => minus(h[1], h[3])
minus(h[3], h[4]) => minus(h[4], h[3])
all_facets(r, roots, 4, 0) && => all_facets(r, roots, 4, 0) ||
"""


def run(cases):
    src = (ROOT / "csrc/positivity_cert.c").read_text()
    edits = [line.split(" => ") for line in CHANGES.strip().splitlines()]
    if len(set(map(tuple, edits))) != len(edits):
        raise RuntimeError("duplicate change")
    for before, after in edits:
        if src.count(before) != 1 or before == after:
            raise RuntimeError(f"nonunique mutation site {before}")
    population = ([(x.line, x.expected) for x in cases] + list(boundaries())
                  + [(x, "OVERFLOW") for x in overflows()])
    batch = "".join(line + "\n" for line, _ in population).encode()
    expected = [v for _, v in population]
    cc = shlex.split(os.environ.get("CC", "cc"))

    def evaluate(index, source):
        binary = Path(tmp) / f"check-{index}"
        subprocess.run([*cc, "-std=c11", "-O0", "-Wall", "-Wextra", "-Werror",
                        "-x", "c", "-", "-o", binary], input=source.encode(), check=True)
        result = subprocess.run([binary], input=batch, capture_output=True, check=True)
        answers = result.stdout.decode().splitlines()
        if result.stderr or len(answers) != len(expected):
            raise RuntimeError("unexpected mutant process behavior")
        return answers

    def killed(item):
        index, (before, after) = item
        return evaluate(index, src.replace(before, after)) != expected

    with TemporaryDirectory() as tmp:
        if evaluate("baseline", src) != expected:
            raise RuntimeError("C baseline mismatch")
        with ThreadPoolExecutor(max_workers=3) as pool:
            dead = list(pool.map(killed, enumerate(edits)))
    survivors = [e for e, hit in zip(edits, dead, strict=True) if not hit]
    if survivors:
        raise RuntimeError(f"C survivors {survivors}")
    return len(edits)
