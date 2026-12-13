"""Single-expression faults in the C algorithms.

Each row names a valid witness followed by a source expression and one
replacement. A test build selects the original expression or its mutant
with the conditional operator. One selected site is live per proof. We
require acceptance with selector zero and a normal rejection with the
selected fault in both builds. A crash or diagnostic fails the suite.
"""

from pathlib import Path
from shutil import copyfile
import subprocess
from tempfile import TemporaryDirectory


# Arithmetic and number representation
_ARITHMETIC = """
positive    (Q){n, 1} => (Q){n, 2}
unique      (Q){-a.n, a.d} => (Q){a.n, a.d}
unique      product(a.n, b.d / g) => product(a.n, a.d / g)
unique      product(b.n, a.d / g) => product(b.n, b.d / g)
unique      product(a.d / g, b.d / h) => product(a.d, b.d / h)
unique      add(a, neg(b)) => add(b, neg(a))
tangents    product(a.n / g, b.n / h) => product(a.n, b.n / h)
tangents    product(a.d / h, b.d / g) => product(a.d, b.d / g)
tangents    (Q){-b.d, -b.n} => (Q){b.d, -b.n}
index-six   (Q){b.d, b.n} => (Q){b.n, b.d}
unique      x > y ? dir : -dir => x < y ? dir : -dir
unique      r ? dir : -dir => r ? -dir : dir
positive    sum(product(n, 10), *s - '0') => sum(product(n, 8), *s - '0')
unique      d > 1 && gcd_i(n, d) == 1 => d > 2 && gcd_i(n, d) == 1
unique      x.n >= lo => x.n > lo
unique      x.n <= hi => x.n < hi
negative    (Q){negative ? -n : n, d} => (Q){n, d}
"""

# Reachability, component period, weighted paths and cycle certificates
_GRAPH = """
positive    reach[i] = tight[i] => reach[i] = bit(i)
positive    reach[i] & bit(k) => reach[k] & bit(k)
positive    reach[i] |= reach[k] => reach[i] &= reach[k]
period-six  reach[j] & bit(i) => reach[i] & bit(j)
positive    integer(i, i) => integer(j, j)
positive    integer(j, j) => integer(i, i)
positive    gcd_i(depth[i] + 1 - depth[j], g) => gcd_i(depth[i] - depth[j], g)
period-six  g > 0 => g > 2
period-six  product(period / gcd_i(period, g), g) => gcd_i(period, g)
dag         (Distance){1, q(0)} => (Distance){1, q(1)}
dag         add(path[i][k].w, path[k][j].w) => sub(path[i][k].w, path[k][j].w)
dag         sign * cmp(via, p->w) > 0 => sign * cmp(via, p->w) < 0
dag         (Distance){1, via} => (Distance){1, neg(via)}
shortest    eq(read_q(), path[i][j].w) => eq(read_q(), path[j][i].w)
negative    strcmp(mode, "max") == 0 ? 1 : -1 => strcmp(mode, "max") == 0 ? -1 : 1
positive    last = i * n + j => last = j * n + i
positive    (Arc){i, j, w} => (Arc){j, i, w}
positive    (Distance){1, w} => (Distance){1, neg(w)}
positive    (k + 1) % length => (k + length - 1) % length
positive    add(total, edge.w) => sub(total, edge.w)
positive    mul(mean, q(length)) => mul(mean, q(n))
positive    add(mean, x[i]) => sub(mean, x[i])
positive    add(arcs[k].w, x[j]) => add(arcs[k].w, x[i])
positive    tight[i] |= bit(j) => tight[i] |= bit(i)
period-six  sign * cmp(mean, q(0)) > 0 => sign * cmp(mean, q(0)) >= 0
"""

# Permutations, dual constraints, deletion bounds
_ASSIGNMENT = """
singleton   integer(1, N) => integer(2, N)
unique      add(weight, matrix[i][j]) => add(weight, matrix[i][i])
unique      perm[i] = j => perm[i] = i
singular    other && j != other[i] => other && j > other[i] + 1
unique      add(total, u[i]) => sub(total, u[i])
unique      add(total, v) => sub(total, v)
unique      i == ban && j == perm[i] => i == ban && j != perm[i]
unique      add(u[i], v) => sub(u[i], v)
unique      ban < 0 && j == perm[i] => ban < 0 && j != perm[i]
unique      !strcmp(kind, "TIE") => strcmp(kind, "TIE") != 0
unique      sub(best, gap) => add(best, gap)
unique      dual(n, matrix, perm, i, bound) => dual(n, matrix, perm, i, second)
"""

# Oriented minors, lift, basis dimension, dual graph
_NEWTON = """
grid        mul(a, d) => mul(a, c)
grid        mul(b, c) => mul(b, d)
mixed       (i + 1) % 3 => (i + 2) % 3
mixed       add(sum, mul(m[0][i], minor)) => add(sum, mul(m[1][i], minor))
grid        sub(origin->height, t->height) => add(origin->height, t->height)
grid        t->exponent[j] - origin->exponent[j] => t->exponent[j] + origin->exponent[j]
index-six   m[i][j] = h[i] => m[i][j] = h[0]
index-six   divide(geo_det(m, dim), det) => mul(geo_det(m, dim), det)
grid        m[i][j] = saved[i] => m[i][j] = saved[0]
grid        sub(terms[i].height, origin->height) => add(terms[i].height, origin->height)
grid        terms[i].exponent[j] - origin->exponent[j] => origin->exponent[j] - terms[i].exponent[j]
grid        mul(q(dx), cell->point[j]) => mul(q(dx), cell->point[0])
grid        delta.n > 0 => delta.n < 0
grid        !delta.n => delta.n <= 0
grid        cell->mask |= 1 << i => cell->mask |= 1 << (n - 1 - i)
grid        tied == dim + 1 => tied == dim
grid        det.n < 0 ? neg(det) : det => det
grid        shared & (1 << i) => shared & (1 << (i / 2))
grid        cells[pos].mask < candidate.mask => cells[pos].mask > candidate.mask
coarse      cells[pos].mask != candidate.mask => cells[pos].mask == candidate.mask
grid        cells[i].mask & cells[j].mask => cells[i].mask | cells[j].mask
mixed       integer(0, count - 1) == i => integer(0, count - 1) == j
grid        integer(0, count - 1) == j => integer(0, count - 1) == i
"""

# Signed subset sums, proportional lines, intersections and chamber signs
_RELU = """
concurrent  u->coeff[0].n ? u->coeff[0] : u->coeff[1] => u->coeff[0]
concurrent  mul(u->coeff[0], x) => mul(u->coeff[0], y)
concurrent  mul(u->coeff[1], y) => mul(u->coeff[1], x)
concurrent  cmp(units[i].weight, q(0)) != sign => cmp(units[i].weight, q(0)) == sign
coincident  sign == 1 ? units[i].weight : neg(units[i].weight) => units[i].weight
coincident  mul(w, units[i].coeff[j]) => units[i].coeff[j]
coincident  integer(1, 1 << n) == (1 << size) => integer(1, 1 << n) == size
tangents    mask & (1 << i) => mask & (1 << (size - 1 - i))
coincident  add(sum, scaled[i][j]) => sub(sum, scaled[i][j])
tangents    divide(units[i].coeff[j], pivot) => mul(units[i].coeff[j], pivot)
canceled    pivot.n < 0 ? neg(pivot) : pivot => pivot
coincident  eq(lines[k].coeff[j], canonical.coeff[j]) => eq(lines[k].coeff[j], neg(canonical.coeff[j]))
coincident  add(lines[k].weight, canonical.weight) => sub(lines[k].weight, canonical.weight)
canceled    lines[k].weight.n => lines[k].weight.n >= 0
concurrent  geo_minor(a[0], a[1], b[0], b[1]) => geo_minor(a[0], a[2], b[0], b[2])
concurrent  !eq(cuts[k], cut) => eq(cuts[k], cut)
tangents    count += distinct + 1 => count += distinct
concurrent  mul(units[i].weight, units[i].coeff[j]) => units[i].coeff[j]
coincident  hinge_polynomial(n, units, 1) => hinge_polynomial(n, units, -1)
coincident  hinge_polynomial(n, units, -1) => hinge_polynomial(n, units, 1)
canceled    integer(0, n) == size => integer(1, n) == size
tangents    integer(1, 1 + n * (n + 1) / 2) => integer(1, 1 + n * (n - 1) / 2)
concurrent  mask > previous => mask > previous + 1
concurrent  hinge_value(&lines[j], x, y) => hinge_value(&lines[j], y, x)
concurrent  hinge_affine(n, units, x, y) => hinge_affine(n, units, y, x)
"""


def _instrument(dst, cases):
    """Locate each expression in the original tree before any replacements."""
    (dst / "csrc").mkdir()
    copyfile("Makefile", dst / "Makefile")
    probes = []
    sources = {
        "csrc/tropical_cert.c": _ARITHMETIC + _GRAPH + _ASSIGNMENT,
        "csrc/geometry.h": _NEWTON + _RELU,
    }
    for path, table in sources.items():
        source = Path(path).read_text()
        edits = []
        for row in table.splitlines():
            if not row:
                continue
            case, change = row.split(maxsplit=1)
            old, new = change.split(" => ")
            if source.count(old) != 1 or old == new:
                raise RuntimeError(f"ambiguous mutation {row}")
            probes.append((row, cases[case]))
            start = source.index(old)
            edits.append((start, start + len(old),
                          f"(fault == {len(probes)} ? ({new}) : ({old}))"))
        previous = len(source)
        for start, end, replacement in sorted(edits, reverse=True):
            if end > previous:
                raise RuntimeError(f"overlapping faults in {path}")
            source = source[:start] + replacement + source[end:]
            previous = start
        if path.endswith(".c"):
            # Parse the test harness's own small selector separately from
            # the proof grammar. Even arithmetic faults leave it intact.
            source = "#include <stdlib.h>\nstatic int fault;\n" + source
            if source.count("fields = 0;") != 1:
                raise RuntimeError("missing selector injection point")
            source = source.replace("fields = 0;", "fields = 0; fault = atoi(token());")
        (dst / path).write_text(source)
    return probes


def run(cases):
    """Return the common kill count, requiring full agreement."""
    with TemporaryDirectory() as temp:
        root = Path(temp)
        probes = _instrument(root, cases)
        if len(probes) != 102:
            raise RuntimeError("unexpected number of C fault sites")
        builds = ["build/tropical_cert", "build/tropical_cert_san"]
        subprocess.run(["make", "-s", *builds], cwd=root, check=True)
        trials = [(0, proof, "OK") for proof in cases.values()]
        trials.extend((i, proof, "REJECT") for i, (_, proof) in enumerate(probes, 1))
        batch = "".join(f"{i} {proof}" for i, proof, _ in trials).encode("ascii")
        for exe in builds:
            result = subprocess.run([exe, "--batch"], cwd=root, input=batch, capture_output=True)
            if result.returncode != 1 or result.stderr:
                raise RuntimeError(f"{exe} returned {result.returncode}: {result.stderr!r}")
            lines = result.stdout.splitlines(keepends=True)
            for verdict, (i, _, expected) in zip(lines, trials, strict=True):
                if verdict.decode("ascii") != expected + "\n":
                    site = probes[i - 1][0] if i else "control"
                    raise RuntimeError(f"{exe} unexpected verdict for {site}")
    return len(probes)
