"""Paired, live source mutations. No production file is edited.

Each fault specifies a Python edit, an independent C edit and one discriminating
witness. In C, mutation schemata select exactly one alternative per record.
Python reloads a fresh temporary package for each single textual edit.
"""

import importlib
import os
import shutil
import subprocess
import sys
from collections import defaultdict
from dataclasses import dataclass
from itertools import combinations, combinations_with_replacement, permutations
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from hyperbolic_cert.census import ORDERS, diagram, signature
from hyperbolic_cert.records import check, encode, parse


@dataclass(frozen=True)
class Fault:
    name: str
    line: bytes
    python: tuple[str, str, str]
    native: tuple[str, str, str]
    accepts: bool = True


def faults(catalog):
    """Systematic order substitutions and face transpositions, then guard deletions."""
    records = list(map(parse, catalog.splitlines(keepends=True)))
    solids = [args for tag, args in records if tag == "S"]
    chambers = [args for tag, args in records if tag == "V"]
    f = next(args for tag, args in records if tag == "F")
    main = "hyperbolic_cert.c"
    for x, y in permutations(ORDERS, 2):
        # Distinguish every cosine substitution by a genuine change of inertia.
        for t in combinations_with_replacement(ORDERS, 3):
            altered = tuple(y if a == x else a for a in t)
            sig = signature(diagram(3, t))
            if x in t and sig != signature(diagram(3, altered)):
                break
        else:
            raise RuntimeError("no separating triangle")
        yield Fault(f"cosine {x}->{y}", encode("G", (3, *sig, *t)),
                    ("field.py", "COS[t]", f"COS[{y} if t == {x} else t]"),
                    ("field.h", "gram4(i==j ? 1 : g[i][j])",
                     f"gram4(i==j ? 1 : g[i][j]=={x} ? {y} : g[i][j])"))
        s = next(s for s in solids if x in s[6:])
        yield Fault(f"word {x}->{y}", encode("S", s),
                    ("census.py", "m = g[i][j]", f"m = {y} if g[i][j] == {x} else g[i][j]"),
                    (main, "gram4(label)", f"gram4(label=={x} ? {y} : label)"))

    for face in range(4):
        for a, b in combinations(range(4), 2):
            i, j = 4*face+a, 4*face+b
            order = [0, 1, 2, 3]
            order[a], order[b] = b, a
            yield Fault(f"pairing {face} swap {a} {b}", encode("F", f),
                        ("ideal.py", "yield p", f"yield tuple(p[t] for t in {order}) if f == {face} else p"),
                        ("ideal.h", "table[i]", f"table[i=={i} ? {j} : i=={j} ? {i} : i]"))

    for k in range(5):
        for j in range(2):
            pair = ["int(m)", "int(n)"]
            pair[j] += f" + (len(periods) == {k})"
            value = f"period[2*k{'+1' if j else ''}]"
            yield Fault(f"translation {k} coordinate {j}", encode("F", f),
                        ("ideal.py", "(int(m), int(n))", "(" + ", ".join(pair) + ")"),
                        ("ideal.h", value, f"{value} - (k=={k})"))

    v = encode("V", next(a for a in chambers if a[:2] == (9, 10)))
    for i in range(8):
        for label, py, c in (("reverse", "a - b", "(j == i + 1) - (j == i + 2)"),
                             ("sum", "b + a", "(j == i + 2) + (j == i + 1)")):
            yield Fault(f"mirror {i} {label}", v,
                        ("vinberg.py", "b - a for a, b", f"({py} if i == {i+1} else b - a) for a, b"),
                        ("vinberg.h", "(j == i + 2) - (j == i + 1)",
                         f"i=={i} ? {c} : (j == i + 2) - (j == i + 1)"))
    orders = (2, 3, 4, 6, 0)
    for x in (2, 3, 4, 0):
        for y in orders:
            if x == y:
                continue
            altered = tuple(y if m == x else m for m in orders)
            line = v if x else encode("V", chambers[0])
            yield Fault(f"lattice angle {x}->{y}", line,
                        ("vinberg.py", "(2, 3, 4, 6, 0)[ratio]", f"{altered}[ratio]"),
                        ("vinberg.h", "ratio * den", f"(m=={x} ? {orders.index(y)} : ratio) * den"))

    # Negative witnesses must be *accepted* after the corresponding guard
    # is removed. A crash, diagnostic or failure to compile is never a kill.
    yield Fault("unchecked signature", b"G 2 1 0 1 2\n",
                ("records.py", "signature(g) != args[1:4]", "False"),
                (main, "sig[k]!=a[k+1]", "false"), False)
    yield Fault("unchecked ideal mask", b"S 3 2 1 0 2 3 0 0 0\n",
                ("records.py", "classification(g) != args[4:6]", "classification(g)[0] != args[4]"),
                (main, "a[5]==mask", "true"), False)
    yield Fault("unchecked quadratic overflow", b"Q 5 1 9223372036854775807 1\n",
                ("records.py", "d*b*b >= 1 << 127", "False"),
                (main, "times128(p[0],times128(p[2],p[2]))", "0"), False)
    yield Fault("unchecked sign", b"Q 2 1 -1 1\n",
                ("records.py", "field.sign(field.element(a, b)) != sign", "False"),
                (main, "p[3]==sign", "true"), False)
    puncture = chambers[1]
    yield Fault("uncapped finite chamber", encode("V", (*puncture[:2], 1, *puncture[3:])),
                ("vinberg.py", "ideals != -1", "False"),
                ("vinberg.h", "args[2] != -1", "false"), False)
    yield Fault("unchecked light cone", encode("V", (*puncture[:-3], puncture[-3]+1, *puncture[-2:])),
                ("vinberg.py", "dot(u, u) != 0", "False"),
                ("vinberg.h", "vb_dot(n, u, u) != 0", "false"), False)
    yield Fault("skip cusp", encode("F", (3,1,2,3,1,8) + f[6:32] + (7,)),
                ("ideal.py", "_periods(shapes, pairings) != args[22:32]", "False"),
                ("ideal.h", "ideal_link(args[32], args+6, z, d, args+22)", "true"), False)
    yield Fault("edge winding", encode("F", f),
                ("ideal.py", "turns != 1", "turns != 2"),
                ("ideal.h", "turns != 1", "turns != 2"))
    yield Fault("affine equality", b"T 2 3 6 0\n",
                ("census.py", "total >= 1", "total > 1"),
                (main, "sum>=denominator", "sum>denominator"))


def changed(text, before, after):
    if before == after or text.count(before) != 1:
        raise RuntimeError(f"ambiguous mutation {before!r}")
    return text.replace(before, after)


def verdict(checker, line):
    try:
        checker(*parse(line))
    except ValueError:
        return False
    return True


def python_mutations(work, tests):
    package = "hyperbolic_cert"
    target = work / package
    shutil.copytree(ROOT / package, target, ignore=shutil.ignore_patterns("__pycache__"))
    sys.path.insert(0, str(work))
    for test in tests:
        path, before, after = test.python
        file = target / path
        original = file.read_text()
        file.write_text(changed(original, before, after))
        for name in tuple(sys.modules):
            if name == package or name.startswith(package + "."):
                del sys.modules[name]
        mutant = importlib.import_module(package + ".records")
        if not mutant.__file__.startswith(str(target)) or verdict(mutant.check, test.line) == test.accepts:
            raise RuntimeError("surviving Python mutant " + test.name)
        file.write_text(original)


_DRIVER = r"""
static int variant;
#define main original_main
#include "hyperbolic_cert.c"
#undef main
int main(void) {
    char buf[LINE_LIMIT+1];
    while (scanf("%d:", &variant)==1) {
        record r;
        if (!fgets(buf,sizeof(buf),stdin) || !decode(buf,(int)strlen(buf),&r)) return 2;
        puts(verify(&r,false) ? "1" : "0");
    }
    return ferror(stdin) || !feof(stdin);
}
"""


def native_mutations(work, tests):
    target = work / "csrc"
    shutil.copytree(ROOT / "csrc", target)
    edits = defaultdict(list)
    for index, test in enumerate(tests, 1):
        path, before, after = test.native
        edits[path, before].append((index, after))
    for (path, before), alternatives in edits.items():
        expression = before
        for index, after in alternatives:
            expression = f"(variant=={index} ? ({after}) : ({expression}))"
        file = target / path
        file.write_text(changed(file.read_text(), before, expression))
    driver = target / "driver.c"
    driver.write_text(_DRIVER)
    payload = b"".join(b"0:" + t.line + f"{i}:".encode() + t.line
                       for i, t in enumerate(tests, 1))
    for flags in (["-O3"], ["-O1", "-fno-inline", "-fno-omit-frame-pointer", "-no-pie",
                             "-fsanitize=address,undefined", "-fno-sanitize-recover=all"]):
        exe = work / "mutations"
        subprocess.run([os.environ.get("CC", "gcc"), "-std=c11", "-Wall", "-Wextra", "-Werror",
                        *flags, str(driver), "-o", str(exe)], check=True)
        result = subprocess.run([str(exe)], input=payload, capture_output=True, check=True)
        if result.stderr or len(result.stdout.splitlines()) != 2*len(tests):
            raise RuntimeError("native mutation driver failed")
        answers = result.stdout.splitlines()
        for i, test in enumerate(tests):
            expected = [b"1", b"0"] if test.accepts else [b"0", b"1"]
            if answers[2*i:2*i+2] != expected:
                raise RuntimeError("surviving native mutant " + test.name)


if __name__ == "__main__":
    if not sys.dont_write_bytecode:
        raise SystemExit("run with -B for fresh imports")
    suite = list(faults((ROOT / "data/catalog.txt").read_bytes()))
    n = len(suite)
    if n < 120 or len({t.python for t in suite}) != n or len({t.native for t in suite}) != n:
        raise RuntimeError("insufficient distinct source edits")
    for case in suite:
        if verdict(check, case.line) != case.accepts:
            raise RuntimeError("bad baseline " + case.name)
    if sys.argv[1:] not in ([], ["--python"], ["--native"]):
        raise SystemExit("choose --python or --native")
    with TemporaryDirectory() as directory:
        if "--native" not in sys.argv:
            python_mutations(Path(directory), suite)
            print(f"source Python={n}/{n}")
        if "--python" not in sys.argv:
            native_mutations(Path(directory), suite)
            print(f"source C={n}/{n} sanitized={n}/{n}")
