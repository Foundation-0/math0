"""Exercise paired implementation faults, independently of record mutations."""

from collections import defaultdict
from pathlib import Path
import os
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "tests")]
import abc_edits
import lattice_edits
import quadratic_edits
import torsion_edits
from diophantine import records
from diophantine.common import require


FAMILIES = {"abc": abc_edits.EDITS, "lattice": lattice_edits.EDITS,
            "quadratic": quadratic_edits.EDITS, "torsion": torsion_edits.EDITS}
BUILD = ROOT / "build"
SCHEMES = BUILD / "edits"


def instrument():
    """Generate test-only C with one independently selectable edit per fault.

    The original translation units never include the selector. Identical spans
    can have several alternative expressions. Distinct spans must be disjoint.
    """
    SCHEMES.mkdir(exist_ok=True, parents=True)
    selector = """
        const char *env = getenv("SOURCE_EDIT");
        source_edit = env ? atoi(env) : 0;
    """
    entry = (ROOT / "c/main.c").read_text()
    start = entry.index("{", entry.index("int main(")) + 1
    (SCHEMES / "main.c").write_text("int source_edit;\n" + entry[:start] + selector + entry[start:])
    base = 0
    for kind, edits in FAMILIES.items():
        require(len(edits) == len({row[0] for row in edits}) == 30)
        code = (ROOT / "c" / f"{kind}.c").read_text()
        sites = defaultdict(list)
        distinct = set()
        for i, (name, _, _, old, new) in enumerate(edits, base+1):
            require(code.count(old) == 1 and old != new, f"C target {name}")
            start = code.index(old)
            sites[start, start+len(old)].append((i, new))
            distinct.add(code.replace(old, new))
        require(len(distinct) == len(edits))
        end = len(code)
        for (lo, hi), alternatives in sorted(sites.items(), reverse=True):
            require(hi <= end, f"overlapping edits {code[lo:hi]}")
            expr = code[lo:hi]
            for i, new in alternatives:
                expr = f"(source_edit == {i} ? ({new}) : ({expr}))"
            code = code[:lo] + expr + code[hi:]
            end = lo
        (SCHEMES / f"{kind}.c").write_text("extern int source_edit;\n" + code)
        base += len(edits)


def python_kills(code, kind, label, rows):
    scope = {"__package__": "diophantine", "__name__": "diophantine." + kind}
    exec(compile(code, label, "exec"), scope)
    rejected = set()
    for name, row in rows.items():
        try:
            scope["verify"](records.decode(row)[1])
        except ValueError:
            rejected.add(name)
    return rejected


def c_kills(exe, index, rows):
    result = subprocess.run([BUILD / exe, "--batch"], input=b"".join(rows.values()),
                            capture_output=True, timeout=20,
                            env={**os.environ, "SOURCE_EDIT": str(index)})
    lines = result.stdout.splitlines()
    require(result.returncode == 0 and not result.stderr and len(lines) == len(rows),
            f"{exe} edit {index} diagnostics {result.stderr!r}")
    require(all(x in (b"verified", b"rejected") for x in lines), "invalid verdict")
    return {name for name, verdict in zip(rows, lines, strict=True) if verdict == b"rejected"}


def test():
    files = records.replay(ROOT / "certs")
    checkers = ("mutants", "mutants-san")
    for exe in checkers:
        require(not c_kills(exe, 0, files), f"{exe} baseline failure")
    index = 0
    for kind, edits in FAMILIES.items():
        source = (ROOT / "diophantine" / f"{kind}.py").read_text()
        rows = {name: row for name, row in files.items() if records.decode(row)[0] == kind}
        require(not python_kills(source, kind, "baseline", rows))
        distinct = set()
        for label, old, new, _, _ in edits:
            index += 1
            require(source.count(old) == 1 and old != new, f"Python target {label}")
            mutant = source.replace(old, new)
            distinct.add(mutant)
            py = python_kills(mutant, kind, label, rows)
            fast, san = (c_kills(exe, index, rows) for exe in checkers)
            require(fast == san and py & fast, f"survivor {label} {py} {fast} {san}")
            if "--details" in sys.argv:
                print(f"{index} {kind} {label} {min(py & fast)}")
        require(len(distinct) == len(edits))
        print(f"{kind} {len(edits)}/{len(edits)} paired source faults caught by common records")
    require(index >= 120)


if __name__ == "__main__":
    if sys.argv[1:] == ["--instrument"]:
        instrument()
    else:
        test()
