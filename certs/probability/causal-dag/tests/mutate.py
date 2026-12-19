"""Negative corpus tests and source-level fault injection.

A source mutant is killed only by an acceptance decision changing on a
specified input. A compile failure, crash, or sanitizer report fails the audit.
"""

from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
import os
from pathlib import Path
import shutil
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from parity import check, COMMANDS, CORPUS, STRICT

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "python"))
from scm import Model, GRAPHS, TABLES


ROOT = Path(".build/mutations")
BASE = CORPUS.read_bytes()


def edit(key, changes):
    """Replace fields in one line, preserving the rest of the corpus."""
    lines = BASE.decode("ascii").splitlines()
    index, = [i for i, line in enumerate(lines) if line.startswith(key + " ")]
    fields = lines[index].split()
    for pos, token in changes.items():
        if fields[pos] == token:
            raise ValueError(f"stale edit {key} {pos}")
        fields[pos] = token
    lines[index] = " ".join(fields)
    return ("\n".join(lines) + "\n").encode()


def null_example(name):
    # Erase one causal link numerically, then recompute *all* probabilities.
    # The invalid statement survives normalization and factorization checks.
    _, parents = GRAPHS[name]
    flat = iter(map(Fraction, TABLES[name].split()))
    tables = [[next(flat) for _ in range(1 << ps.bit_count())] for ps in parents]
    i = {"descendant": 3, "simpson": 1, "mbias": 3, "front": 1}[name]
    tables[i] = [Fraction(1, 2)] * len(tables[i])
    model = Model(name, tables)
    p = model.obs
    risks = [model.do(x)("Y") for x in "xX"]
    if name == "descendant":
        tail = [0, 0, 0]
    elif name == "simpson":
        tail = [risks[1] - risks[0]] * 3 + [v for v in risks for _ in range(2)]
    else:
        tail = [v for v in risks for _ in range(3)]
        if name == "front":
            tail = [model.do(m)("Y") for m in "mM"] + tail
    fields = [len(parents), *parents, *(a for row in tables for a in row), *p.cells, *tail]
    line = next(b for b in BASE.splitlines() if b.startswith(f"SCM {name} ".encode()))
    return BASE.replace(line, " ".join(["SCM", name, *map(str, fields)]).encode())


def records():
    lines = BASE.splitlines(keepends=True)
    yield "empty", b""
    yield "omit", b"".join(lines[:-1])
    yield "duplicate", lines[0] + BASE
    yield "extra", BASE + lines[-1]
    yield "reorder", lines[1] + lines[0] + b"".join(lines[2:])
    yield "no-lf", BASE[:-1]
    yield "oversized", b"a" * 8192 + BASE
    yield "tab", BASE.replace(b" ", b"\t", 1)
    yield "crlf", BASE.replace(b"\n", b"\r\n", 1)
    yield "binary", BASE.replace(b" ", b"\x00", 1)
    yield "non-ascii", BASE.replace(b" ", b"\xff", 1)
    yield "two-spaces", BASE.replace(b" ", b"  ", 1)
    yield "trailing-space", BASE.replace(b"\n", b" \n", 1)
    yield "extra-token", BASE.replace(b"\n", b" 0\n", 1)
    bad_numbers = {
        "neg-zero": "-0", "zero-denom": "1/0", "reducible": "2/6", "positive-sign": "+1/3",
        "leading-zero": "01/3", "den-zero-pad": "1/03", "unit-den": "1/1", "zero-over": "0/2",
        "double-slash": "1//3", "negative-den": "1/-3", "junk": "1/3x",
        "huge": "9" * 400, "out-of-range": str(1 << 127), "min-int": str(-(1 << 127)),
        "mul-overflow": "1/" + str((1 << 127) - 1),
    }
    for name, bad in bad_numbers.items():
        yield name, edit("SCM chain", {6: bad})
    for name in ("descendant", "simpson", "mbias", "front"):
        yield "null-" + name, null_example(name)
    yield "cycle", edit("GRAPH cycle_triangle", {-1: "1", -2: "2"})
    yield "false-dag", edit("GRAPH cycle_loop", {4: "DAG"})
    yield "vertex-range", edit("GRAPH chain_open", {-1: "3"})
    yield "topology", edit("GRAPH chain_open", {7: "1", 8: "0"})
    yield "duplicate-vertex", edit("GRAPH chain_open", {9: "1"})
    yield "edge", BASE.replace(b"OPEN 3 0 1 2\n", b"OPEN 2 0 2\n")
    yield "path-end", BASE.replace(b"OPEN 3 0 1 2\n", b"OPEN 2 0 1\n")
    yield "false-closed", edit("GRAPH fork_open", {13: "SEP"})
    yield "moral", edit("GRAPH chain_blocked", {-3: "0"})
    yield "ball-up", edit("GRAPH fork_blocked", {-2: "2"})
    yield "ball-down", edit("GRAPH collider_closed", {-1: "0"})
    yield "collider", BASE.replace(b"0 2 1 2 2 3\n", b"0 2 1 1 2\n")
    yield "descendant-edge", BASE.replace(b"3 1 5 9 2 3 6\n", b"2 1 9 2 3 6\n")
    yield "invalid-adjustment", edit("GRAPH mbias_empty", {-5: "8"})
    yield "pretreatment", edit("GRAPH mbias_adjusted", {-1: "2"})
    yield "rule1", edit("GRAPH front_r1", {4: "1"})
    yield "rule2", edit("GRAPH front_r2_xm", {6: "5"})
    yield "rule3", edit("GRAPH front_r3_x", {5: "2"})
    yield "napkin-cut", edit("GRAPH napkin_exchange", {6: "4"})
    yield "bad-parents", edit("SCM front", {6: "4"})
    yield "cpt-zero", edit("SCM chain", {6: "0"})
    yield "cpt-negative", edit("SCM fork", {6: "-1/5"})
    yield "factorization", edit("SCM chain", {11: "1/15", 12: "2/5"})
    yield "ci", edit("SCM fork", {-1: "1/25"})
    yield "berkson", edit("SCM collider", {-1: "0"})
    yield "berkson-descendant", edit("SCM descendant", {-1: "0"})
    yield "crude", edit("SCM simpson", {-7: "7/25"})
    yield "stratum", edit("SCM simpson", {-6: "-1/5"})
    yield "standardization", edit("SCM simpson", {-2: "1/2"})
    yield "intervention", edit("SCM simpson", {-1: "1/2"})
    yield "mbias", edit("SCM mbias", {-2: "3/5"})
    yield "mediator", edit("SCM front", {-8: "1/2"})
    yield "front-naive", edit("SCM front", {-2: "41/50"})
    yield "napkin-num", edit("SCM napkin", {-2: "1/2"})
    yield "napkin-den", edit("SCM napkin", {-1: "1/2"})
    yield "twin", edit("TWIN manski0", {6: "1/5", 7: "1/10", 10: "1/5", 11: "2/5"})
    yield "twin-ace", edit("TWIN bow", {-3: "-1/5"})
    yield "latent-negative", edit("TWIN bow", {6: "-1/10", 7: "2/5"})
    yield "manski", edit("TWIN manski1", {-1: "4/5"})
    yield "iv-row", edit("IV positive", {2: "1/5"})
    yield "iv-primal", edit("IV partial", {11: "3/20", 12: "1/5"})
    yield "iv-negative", edit("IV partial", {11: "3/10", 13: "-1/10"})
    yield "iv-value", edit("IV point", {10: "0"})
    yield "iv-infeasible-dual", edit("IV partial", {27: "4", 28: "-11"})
    yield "lower-gap", edit("IV partial", {27: "0"})
    yield "upper-gap", edit("IV partial", {52: "2"})
    yield "iv-excess", edit("IV falsify-01", {10: "1/2"})
    yield "farkas-column", edit("IV falsify-00", {11: "-1"})
    yield "farkas-strict", edit("IV falsify-00", {12: "0", 13: "0", 14: "0", 16: "0"})


# (File, unique source fragment, replacement, invalid input newly admitted).
# None means that the fault must cause a clean rejection of the valid corpus.
PY_MUTANTS = [
    ("common.py", "fmt(value) == token", "True", "reducible"),
    ("graphs.py", "or (not from_child and v in z)", "or (not from_child and v not in z)", None),
    ("graphs.py", "proof[0] == v and z & (1 << proof[-1])", "proof[0] == v", "collider"),
    ("graphs.py", "not parents[v] & ~seen", "True", "topology"),
    ("scm.py", "residual != 0", "True", "null-descendant"),
    ("scm.py", "out[0] < 0 and min(out[1:])", "min(out[1:])", "null-simpson"),
    ("scm.py", "biased != truth", "True", "null-mbias"),
    ("scm.py", 'abs(risk - p("Y", x)) > F(1, 10)', 'risk >= 0', "null-front"),
    ("scm.py", 'model.adjustment("M", False)', 'model.adjustment("M", True)', None),
    ("scm.py", 'model.check("Y", "M", "X", bar="X", under="M")',
     'model.check("Y", "M", "X", bar="X")', None),
    ("scm.py", 'p(m, x) * inner[m]', 'p(m, x) * inner[m.swapcase()]', None),
    ("scm.py", "joint == model.obs.cells", "True", "factorization"),
    ("twins.py", "xy == b", "xy[:2] == b[:2]", "twin"),
    ("twins.py", "values == [reader.rat(), reader.rat()]",
     "values[0] == [reader.rat(), reader.rat()][0]", "manski"),
    ("iv.py", "dual <= c if lower else dual >= c", "lower or dual >= c", "iv-infeasible-dual"),
    ("iv.py", "_pairing(prices, b) == effect", "True", "lower-gap"),
    ("iv.py", "_pairing(ray, b) < 0", "_pairing(ray, b) <= 0", "farkas-strict"),
    ("iv.py", "ray[u] + ray[v] >= 0", "True", "farkas-column"),
]

C_MUTANTS = [
    ("exact.h", "d > 1 && gcd_i(n, d) == 1", "d > 1", "reducible"),
    ("graphs.h", "(up & ~z) | (down & z)", "(up & ~z) | (down & ~z)", None),
    ("graphs.h", "witness.v[0] == a && (g->z & (1u << witness.v[witness.len-1]))",
     "witness.v[0] == a", "collider"),
    ("graphs.h", "rank[a] < rank[v]", "rank[a] != rank[v]", "topology"),
    ("scm.h", "!qeq(delta, qi(0))", "true", "null-descendant"),
    ("scm.h", "qcmp(crude, qi(0)) < 0", "qcmp(crude, qi(1)) < 0", "null-simpson"),
    ("scm.h", "!qeq(adjusted, truth)", "true", "null-mbias"),
    ("scm.h", "qcmp(gap, qdiv(qi(1), qi(10))) > 0", "qcmp(gap, qi(0)) >= 0", "null-front"),
    ("scm.h", "!scm_backdoor(s, X, Y, M)", "scm_backdoor(s, X, Y, M)", None),
    ("scm.h", "scm_sep(s, X, M, Y, M, X)", "scm_sep(s, X, 0, Y, M, X)", None),
    ("scm.h", "qmul(weight, inner[m])", "qmul(weight, inner[1-m])", None),
    ("scm.h", "scm_run(s, &set_z, Z, z*Z)", "scm_run(s, &set_z, 0, 0)", None),
    ("twins.h", "qeq(qadd(q[4+y], q[6+y]), b[2+y])", "true", "twin"),
    ("twins.h", 'qeq(rat(r), hi), "upper limit"', 'qcmp(rat(r), hi) <= 0, "upper limit"', "manski"),
    ("iv.h", "lower ? cmp <= 0 : cmp >= 0", "lower || cmp >= 0", "iv-infeasible-dual"),
    ("iv.h", 'qeq(ace, price), "IV duality gap"', 'qcmp(ace, price) <= 0, "IV duality gap"', "upper-gap"),
    ("iv.h", "qcmp(pairing, qi(0)) < 0", "qcmp(pairing, qi(0)) <= 0", "farkas-strict"),
    ("iv.h", 'qcmp(dual[t], qi(0)) >= 0, "IV Farkas column"', 'true, "IV Farkas column"', "farkas-column"),
]


def inject(item):
    index, (file, original, replacement, example) = item
    lang = "python" if file.endswith(".py") else "c"
    directory = ROOT / f"{lang}-{index}"
    shutil.copytree(lang, directory, dirs_exist_ok=True)
    target = directory / file
    source = target.read_text()
    if source.count(original) != 1:
        raise ValueError(f"mutation site missing or ambiguous {file} {original}")
    target.write_text(source.replace(original, replacement))
    if lang == "python":
        cmd = [*STRICT, str(directory / "verify.py")]
    else:
        output = directory / "verify"
        subprocess.run([os.environ.get("CC", "gcc"), "-std=c11", "-O1", "-Wall",
                        "-Wextra", "-Werror", "-fsanitize=address,undefined",
                        "-fno-sanitize-recover=all", "-fno-omit-frame-pointer", "-no-pie",
                        str(directory / "verify.c"), "-o", str(output)], check=True)
        cmd = [str(output)]
    check(cmd, CORPUS, example is not None)
    if example is not None:
        check(cmd, ROOT / example, True)


def main():
    ROOT.mkdir(parents=True, exist_ok=True)
    for cmd in COMMANDS[-3:]:
        check(cmd, CORPUS, True)
    seen = set()
    for label, data in records():
        if data == BASE or data in seen:
            raise ValueError(f"inactive or duplicate mutation {label}")
        seen.add(data)
        path = ROOT / label
        path.write_bytes(data)
        for cmd in COMMANDS[-3:]:
            check(cmd, path, False)
    print(f"invalid corpora killed {len(seen)}/{len(seen)} in strict Python and both C builds",
          flush=True)
    for group, label in ((PY_MUTANTS, "Python"), (C_MUTANTS, "C")):
        with ThreadPoolExecutor(max_workers=2) as pool:
            list(pool.map(inject, enumerate(group)))
        print(f"{label} source mutants killed {len(group)}/{len(group)}", flush=True)


if __name__ == "__main__":
    main()
