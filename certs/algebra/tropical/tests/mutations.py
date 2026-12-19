"""Single-site mutations and the invalid proofs that expose them.

The C and Python source trees in a temporary directory are instrumented
with one switch per fault. Selector zero keeps the original predicates.
A positive selector weakens exactly one predicate on that record. The
unmodified production binaries have no switch or alternate input syntax.
"""

from pathlib import Path
from shutil import copytree, copyfile
import subprocess
import tempfile



def edit(text, before, after):
    if text.count(before) != 1:
        raise RuntimeError(f"mutation anchor must occur once: {before}")
    return text.replace(before, after)


def sites(cases):
    # Each tuple specifies an invalid proof and the matching expressions
    # in the two independent verifiers. Keep the input reads intact.
    graph = cases["period-six"]
    yield (edit(graph, "CYCLE 2 0 1", "CYCLE 1 5"),
           "total == len(cycle) * mean", "eq(total, mul(mean, q(length)))")
    yield (edit(graph, "CYCLE 2 0 1", "CYCLE 4 0 1 0 1"),
           "cycle and len(set(cycle)) == len(cycle)", "!(seen & bit(i))")
    yield (edit(cases["positive"], "14/9 3/2 CRITICAL", "14/9 99 CRITICAL"),
           'slack >= 0, "infeasible graph potential"', 'slack >= 0);\n            if (!slack')
    yield (edit(cases["dag"], "POT 0 2 1 3", "POT 3 2 1 0"),
           "all(rank[i] < rank[j] for i, j in graph)", "rank[arcs[k].i] < rank[arcs[k].j]")
    yield (edit(cases["dag"], "0 1 4 0 2 1/2", "0 2 1/2 0 1 4"),
           "previous < edge", "i * n + j > last")

    unique = cases["unique"]
    tie = cases["singular"]
    yield (edit(tie, "TIE 1 0 2", "TIE 0 1 2"),
           "_permutation(r, matrix, best) != perm", "!other || distinct")
    yield ("ASSIGN 2 0 0 0 0 BEST 0 0 0 0 0 0 0 TIE 1 0\n",
           "len(set(perm)) == n", "!(seen & bit(j))")
    yield ("ASSIGN 2 0 1 -1 0 BEST 0 0 1 0 0 0 0 TIE 1 0\n",
           "bound >= weight", "slack >= 0);\n            if (ban")
    yield (edit(unique, "GAP 1/6", "GAP 1/12"),
           "sum(matrix[i][j] for i, j in enumerate(perm)) == value",
           "eq(weight, target)")
    yield (edit(unique, "BAN 27/4 5/2", "BAN 27/4 7/2"),
           "sum(u) + sum(v) == value", "eq(total, target)")
    yield (edit(unique, "BAN 27/4 5/2", "BAN 31/4 7/2"),
           "value <= second", "cmp(bound, second) <= 0")
    yield (edit(tie, "TIE 1 0 2", "GAP 0 1 0 2" + " BAN 27/4 5/2 2 7/4 1/2 0 0" * 3),
           "gap > 0", "gap.n > 0")

    yield (edit(cases["mixed"], "30 1 1 1", "30 1 2 1"),
           "_ties(terms, point) == mask", "eq(read_q(), cells[i].point[j])")
    yield (edit(cases["index-six"], "1/6 6 DUAL", "1/6 1 DUAL"),
           "volume == expected", "eq(read_q(), cells[i].volume)")
    example = cases["coincident"]
    yield (edit(example, "F 16 0", "F 16 1"),
           "tuple(r.q() for _ in range(3)) == _sum_forms(chosen)", "eq(read_q(), sum)")
    yield (edit(example, "LINES 1 1 0", "LINES 1 1 1"),
           "tuple(r.q() for _ in range(4)) == line", "eq(read_q(), lines[i].coeff[j])")
    yield (edit(example, "REGIONS 2 0 0 0 0 0 0", "REGIONS 2 0 2 0 4 0 -4"),
           "_signs(lines, x, y) == mask", "(value.n > 0) == ((mask >> j) & 1)")
    yield (edit(example, "1 2 0 4 0 -4", "1 2 0 4 0 -3"),
           "tuple(r.q() for _ in range(3)) == _local_form(units, x, y)",
           "eq(read_q(), form[j])")


def instrument(dst, probes):
    """Compile both C variants from the modified sources, never from caches."""
    for item in ("tropical", "csrc"):
        copytree(item, dst / item)
    for item in ("cert.py", "Makefile"):
        copyfile(item, dst / item)
    opt = dst / "tropical/opt.py"
    geo = dst / "tropical/geometry.py"
    main = dst / "tropical/__init__.py"
    c = dst / "csrc/tropical_cert.c"
    h = dst / "csrc/geometry.h"
    data = {p: p.read_text() for p in (opt, geo, main, c, h)}
    for i, (_, py, cc) in enumerate(probes, 1):
        # Context after a duplicated predicate uniquely identifies its site.
        a = py.split(', "')[0]
        b = cc.split(');\n')[0]
        for p, key, value in (
            (opt if py in data[opt] else geo, py, py.replace(a, f"({a}) or fault == {i}")),
            (c if cc in data[c] else h, cc, cc.replace(b, f"({b}) || fault == {i}")),
        ):
            data[p] = edit(data[p], key, value)
    data[c] = edit(data[c], "static int fields;", "static int fields, fault;")
    data[c] = edit(data[c], "fields = 0;", "fields = 0; fault = integer(0, 1000);")
    data[main] = edit(data[main], '    r = Reader(text)\n    op = r.token()\n    if op in',
                      '    r = Reader(text)\n    from . import opt, geometry\n'
                      '    opt.fault = geometry.fault = r.integer(0, 1000)\n'
                      '    op = r.token()\n    if op in')
    for p, text in data.items():
        p.write_text(text)
    subprocess.run(["make", "-s", "build/tropical_cert", "build/tropical_cert_san"],
                   cwd=dst, check=True)


def source_gate(cases, compare):
    probes = list(sites(cases))
    invalid = [proof for proof, _, _ in probes]
    # A crash, compile failure or rejection by both variants never counts.
    compare([], invalid)
    original = ["0 " + proof for proof in invalid]
    exposed = [f"{i} {proof}" for i, proof in enumerate(invalid, 1)]
    unrelated = [f"{i} {proof.rstrip()} surplus\n" for i, proof in enumerate(invalid, 1)]
    controls = [f"{i} {cases['unique']}" for i in range(1, len(probes) + 1)]
    with tempfile.TemporaryDirectory() as d:
        instrument(Path(d), probes)
        compare(exposed + controls, original + unrelated, cwd=d)
    print(f"source mutations {len(probes)}/{len(probes)} per verifier")
